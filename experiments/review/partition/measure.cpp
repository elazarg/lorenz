// Instrument the record and the allocation boundary. The algorithm is
// std::stable_partition on random-access iterators in the installed library.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <new>
#include <string>
#include <type_traits>
#include <utility>

namespace {
struct Meter {
  std::size_t cap = 0, chosen = 0;
  std::array<std::size_t, 16> requests{};
  unsigned attempts = 0, moves = 0, setup = 0, predicates = 0;
};
Meter *active = nullptr;

struct Record {
  std::uint32_t id = UINT32_MAX;
  Record() = default;
  Record(Record&& r) noexcept : id(std::exchange(r.id, UINT32_MAX)) {
    ++active->moves;
  }
  Record& operator=(Record&& r) noexcept {
    id = std::exchange(r.id, UINT32_MAX);
    ++active->moves;
    // With scratch, construction ends by assigning the seed back.
    if (active->chosen && !active->setup) active->setup = active->moves;
    return *this;
  }
};
static_assert(!std::is_trivially_default_constructible_v<Record>);
static_assert(sizeof(Record) == 4);
}

void* operator new(std::size_t bytes, const std::nothrow_t&) noexcept {
  if (active) {
    if (active->attempts == active->requests.size() || active->chosen ||
        !bytes || bytes % sizeof(Record)) std::abort();
    const auto count = bytes / sizeof(Record);
    active->requests[active->attempts++] = count;
    if (count > active->cap) return nullptr;
    active->chosen = count;
  }
  try {
    return ::operator new(bytes);
  } catch (...) {
    if (active) std::abort();  // a failure outside the imposed cap
    return nullptr;
  }
}

int main() {
  std::array<Record, 4096> batch;
  std::string bits;
  while (std::getline(std::cin, bits)) {
    const auto n = bits.size();
    if (n > batch.size() || bits.find_first_not_of("01") != std::string::npos)
      return 2;
    for (std::size_t cap = 0; cap <= n + 1; ++cap) {
      for (std::size_t i = 0; i < n; ++i) batch[i].id = i;
      Meter m;
      m.cap = cap;
      active = &m;
      auto split = std::stable_partition(batch.begin(), batch.begin() + n,
          [&](const Record& item) {
            ++m.predicates;
            if (item.id >= n) std::abort();
            return bits[item.id] == '1';
          });
      active = nullptr;
      if (m.predicates != n) return 3;
      std::size_t j = 0;
      for (char group : {'1', '0'}) {
        for (std::size_t i = 0; i < n; ++i)
          if (bits[i] == group && batch[j++].id != i) return 4;
        if (group == '1' && split != batch.begin() + j) return 5;
      }
      std::cout << cap << ' ' << m.moves << ' ' << m.setup << ' ' << m.chosen;
      for (unsigned i = 0; i < m.attempts; ++i) std::cout << ' ' << m.requests[i];
      std::cout << '\n';
    }
  }
  return std::cin.eof() && std::cout ? 0 : 1;
}
