// Test runner for the pinned clang guests. WABT interprets the original bytes.
#include <wabt/binary-reader.h>
#include <wabt/interp/binary-reader-interp.h>

#include <iostream>
#include <map>
#include <stdexcept>

using namespace wabt::interp;
using wabt::Result;

static void check(bool ok) {
  if (!ok) throw std::runtime_error("unexpected guest or replay input");
}

template <class T>
T number() {
  T n;
  check(bool(std::cin >> n));
  return n;
}

int main() {
  // One whitespace-delimited request. Length-prefixed bytes, host replies,
  // two length-prefixed input arrays and the arguments of the run export.
  Buffer bytes(number<u32>());
  for (auto& byte : bytes) byte = number<u32>();
  wabt::Errors errors;
  ModuleDesc desc;
  check(ReadBinaryInterp("guest", bytes.data(), bytes.size(), {}, &errors, &desc) == Result::Ok);
  Store store;
  auto module = Module::New(store, std::move(desc));
  auto quota = number<u64>();
  auto reply = number<u32>();
  Memory::Ptr mem;
  RefVec imports;
  for (auto& port : module->import_types()) {
    bool query = port.name == "limits";
    check(port.module == "host" && (query || port.name == "publish"));
    check(port.type->kind == ExternKind::Func);
    auto callback = [&, query](Thread&, const Values& xs, Values& ys, Trap::Ptr* trap) {
      u32 first = xs.at(0).Get<u32>();
      if (query) {
        std::cout << "query " << first << '\n';
        ys.at(0) = Value::Make(quota);
      } else {
        u32 n = xs.at(1).Get<u32>();
        check(n <= 6400);
        std::cout << "publish " << first;
        for (u32 i = 0; i < n; ++i) {
          u32 word = 0;
          check(mem->Load(first, 4 * i, &word) == Result::Ok);
          std::cout << ' ' << word;
        }
        std::cout << '\n';
        ys.at(0) = Value::Make(reply);
      }
      // Test-only interruption signals in the runner input.
      if (query ? quota > (1ull << 32) : reply == 2) {
        *trap = Trap::New(store, "requested stop");
        return Result::Error;
      }
      return Result::Ok;
    };
    auto host = HostFunc::New(store, static_cast<FuncType&>(*port.type), callback);
    imports.push_back(host.ref());
  }
  Trap::Ptr trap;
  auto guest = Instance::Instantiate(store, module.ref(), imports, &trap);
  check(bool(guest));
  std::map<std::string, Ref> names;
  for (size_t i = 0; i < guest->exports().size(); ++i)
    names.emplace(module->export_types()[i].name, guest->exports()[i]);
  Func::Ptr input, run;
  check(store.Get(names.at("memory"), &mem) == Result::Ok);
  check(store.Get(names.at("input"), &input) == Result::Ok);
  check(store.Get(names.at("run"), &run) == Result::Ok);
  Values base;
  check(input->Call(store, {}, base, &trap) == Result::Ok);
  for (u32 start : {0, 9600}) {
    auto n = number<u32>();
    for (u32 i = 0; i < n; ++i)
      check(mem->Store(base.at(0).Get<u32>(), 4 * (start + i), number<u32>()) == Result::Ok);
  }
  Values params, result;
  for (size_t i = 0; i < run->type().params.size(); ++i)
    params.push_back(Value::Make(number<u32>()));
  std::cin >> std::ws;
  check(std::cin.eof());
  wabt::FileStream trace(stdout);
  if (run->Call(store, params, result, &trap, &trace) == Result::Ok) {
    std::cout << "result " << result.at(0).Get<u32>() << '\n';
  } else {
    check(trap && trap->message() == "requested stop");
    std::cout << "result null\n";
  }
}
