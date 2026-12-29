"""Seven small applications: a description, a Python model, an input generator and a reference."""

BRIEFS = {}


def brief(name, words, limit, ask, model, make, library):
    BRIEFS[name] = dict(name=name, words=words, limit=limit, ask=ask.strip(), model=model, make=make,
                        library=library.strip() + "\n")


def ascii_(s):
    return [ord(c) for c in s]


def mutate(rng, xs, alphabet):
    """Damage an input in one place about half of the time."""
    xs = list(xs)
    if rng.random() < .5:
        return xs
    i = rng.randrange(len(xs) + 1)
    kind = rng.randrange(4)
    if kind == 0 and xs:
        del xs[min(i, len(xs) - 1)]
    elif kind == 1:
        xs.insert(i, rng.choice(alphabet))
    elif kind == 2 and xs:
        xs[min(i, len(xs) - 1)] = rng.choice(alphabet)
    else:
        xs = xs[:i]
    return xs


# ---- numbers

def numbers(xs):
    import re
    if any(x > 255 for x in xs):
        return None
    s = "".join(map(chr, xs))
    m = re.fullmatch(r" *\[ *(?:(\d+(?: *, *\d+)*) *)?\] *", s, re.A)
    if not m:
        return None
    parts = [p.strip(" ") for p in m[1].split(",")] if m[1] else []
    if any(len(p) > 1 and p[0] == "0" for p in parts) or any(int(p) >= 2**32 for p in parts):
        return None
    return [int(p) for p in parts]


def make_numbers(rng):
    pad = lambda: " " * rng.choice((0, 0, 0, 1, 2))
    pick = lambda: rng.choice((0, rng.randrange(100), rng.randrange(2**32), 2**32 - 1, 2**32 - 2,
                               rng.choice((1, 1, 2**32, 2**32 + 7, 4294967300, 10**11))))
    items = [pad() + str(pick()) + pad() for _ in range(rng.choice((0, 1, 1, 2, 3, 6)))]
    return mutate(rng, ascii_(pad() + "[" + (",".join(items) or pad()) + "]" + pad()), ascii_("0129[], ,-.\n") + [304]), []


brief("numbers", 0, 1024, """
The input is ASCII text, one character per word: a list of decimal numbers in square brackets, such
as `[7, 0 ,4294967295]`. Publish the numbers, one word each. `[]` publishes an empty output.

Spaces (32) may appear before and after the brackets, numbers and commas, but not inside a number.
Reject anything else, including other characters, a missing or extra comma, signs, a
leading zero as in `07`, a number above 4294967295 and empty input.
""", numbers, make_numbers, """
export app;

stream app(mut array out, array input) returns word budget steps 47*n + 9 width n {
  let phase = 0; let value = 0;
  for c in input {
    if (c >= 48) & (c <= 57) {
      let d = c - 48;
      if (phase == 1) | (phase == 4) { set value = d; set phase = 2; }
      else {
        if (phase != 2) | (value == 0) | (value > 429496729) | ((value == 429496729) & (d > 5)) { set phase = 9; }
        else { set value = value * 10 + d; }
      }
    } else {
      if phase == 2 { emit out value; set phase = 3; }
      if c != 32 {
        if (c == 91) & (phase == 0) { set phase = 1; }
        else {
          if (c == 44) & (phase == 3) { set phase = 4; }
          else {
            if (c == 93) & ((phase == 1) | (phase == 3)) { set phase = 5; }
            else { set phase = 9; }
          }
        }
      }
    }
  }
  return phase == 5;
}
""")


# ---- utf8

def utf8(xs):
    try:
        return [ord(c) for c in bytes(xs).decode("utf-8")]
    except ValueError:
        return None


def make_utf8(rng):
    pool = (0, 65, 127, 128, 0x7ff, 0x800, 0xd7ff, 0xe000, 0xffff, 0x10000, 0x10ffff)
    cps = [rng.choice(pool) if rng.random() < .6 else rng.randrange(0xd800) for _ in range(rng.randrange(7))]
    xs = [b for c in cps for b in chr(c).encode()]
    if rng.random() < .3:
        bad = rng.choice(([0xc0, 0x80], [0xc1, 0xbf], [0xe0, 0x9f, 0xbf], [0xed, 0xa0, 0x80], [0xf0, 0x8f, 0xbf, 0xbf],
                          [0xf4, 0x90, 0x80, 0x80], [0xf5, 0x80, 0x80, 0x80], [0xff], [0x141], [0xc3, 0x1a9]))
        at = rng.randrange(len(xs) + 1)
        xs = xs[:at] + bad + xs[at:]
    return mutate(rng, xs, (0, 65, 0x80, 0xbf, 0xc2, 0xe2, 0xf0, 256)), []


brief("utf8", 0, 4096, """
The input is a UTF-8 text, one byte per word. Publish its Unicode code points, one word each. Empty
input publishes an empty output.

Reject every input that is not well-formed UTF-8: a word above 255, an unexpected or missing
continuation byte, an overlong encoding, a surrogate (U+D800 to U+DFFF) and a code point above
U+10FFFF.
""", utf8, make_utf8, """
export app;

stream app(mut array out, array input) returns word budget steps 43*n + 15 width n {
  let need = 0; let point = 0; let low = 0; let ok = 1;
  for b in input {
    if need == 0 {
      if b < 128 { emit out b; }
      else {
        if (b >= 194) & (b <= 223) { set need = 1; set point = b & 31; set low = 128; }
        else {
          if (b >= 224) & (b <= 239) { set need = 2; set point = b & 15; set low = 2048; }
          else {
            if (b >= 240) & (b <= 244) { set need = 3; set point = b & 7; set low = 65536; }
            else { set ok = 0; }
          }
        }
      }
    } else {
      if (b < 128) | (b > 191) { set ok = 0; }
      set point = point * 64 + (b & 63);
      set need = need - 1;
      if need == 0 {
        if (point < low) | (point > 1114111) | ((point >> 11) == 27) { set ok = 0; }
        emit out point;
      }
    }
  }
  return ok & (need == 0);
}
""")


# ---- redact

def redact(xs):
    import re
    if any(x > 255 for x in xs):
        return None
    return ascii_(re.sub(r"[0-9]{4,}", lambda m: "*" * len(m[0]), "".join(map(chr, xs))))


def make_redact(rng):
    parts = []
    for _ in range(rng.randrange(6)):
        parts.append("".join(rng.choice("0123456789") for _ in range(rng.choice((0, 1, 2, 3, 3, 4, 4, 5, 9)))))
        parts.append(rng.choice(("", " ", "a", "-", "id:", "*", "/", ":", "\xff")))
    xs = ascii_("".join(parts))
    if rng.random() < .1:
        xs.insert(rng.randrange(len(xs) + 1), rng.choice((256, 304, 2**32 - 1)))
    return xs, []


brief("redact", 0, 4096, """
The input is a text, one byte per word. Publish the same text with long numbers hidden. In every
maximal run of four or more consecutive digits (48 to 57), replace each digit with `*` (42). Shorter
runs and all other bytes stay as they are. For example `a123 id:0045` becomes `a123 id:****`.

Reject an input containing a word above 255. Empty input publishes an empty output.
""", redact, make_redact, """
export app;

stream app(mut array out, array input) returns word budget steps 57*n + 45 width 4*n + 3 {
  let run = 0; let held = 0; let ok = 1;
  for b in input {
    if b > 255 { set ok = 0; }
    if (b >= 48) & (b <= 57) {
      if run < 3 { set held = held * 10 + (b - 48); set run = run + 1; }
      else {
        if run == 3 { emit out 42; emit out 42; emit out 42; set run = 4; }
        emit out 42;
      }
    } else {
      if run < 4 {
        if run > 2 { emit out held / 100 + 48; }
        if run > 1 { emit out held / 10 % 10 + 48; }
        if run > 0 { emit out held % 10 + 48; }
      }
      set run = 0;
      set held = 0;
      emit out b;
    }
  }
  if run < 4 {
    if run > 2 { emit out held / 100 + 48; }
    if run > 1 { emit out held / 10 % 10 + 48; }
    if run > 0 { emit out held % 10 + 48; }
  }
  return ok;
}
""")


# ---- records

def records(xs):
    out, i = [], 0
    if any(x > 255 for x in xs):
        return None
    while i < len(xs):
        size = xs[i]
        body = xs[i + 1:i + 1 + size]
        if size == 0 or i + 1 + size >= len(xs) or xs[i + 1 + size] != (size + sum(body)) % 256:
            return None
        out += body + [256]
        i += size + 2
    return out


def make_records(rng):
    xs = []
    for _ in range(rng.randrange(5)):
        body = [rng.randrange(256) for _ in range(rng.choice((1, 1, 2, 3, 5)))]
        xs += [len(body), *body, (len(body) + sum(body)) % 256]
    if xs and rng.random() < .15:
        xs[rng.randrange(len(xs))] += 256
    return mutate(rng, xs, (0, 1, 2, 255, 256)), []


brief("records", 0, 4096, """
The input is a sequence of records, one byte per word. A record is a length L from 1 to 255, then L
payload bytes, then a check byte equal to the sum of the length and all payload bytes modulo 256.
Publish the payload of each record followed by the word 256 as a separator. Empty input
publishes an empty output.

Reject the whole input if any word is above 255, a length is 0, a check byte is wrong, or the
last record is incomplete.
""", records, make_records, """
export app;

stream app(mut array out, array input) returns word budget steps 21*n + 15 width n {
  let left = 0; let body = 0; let sum = 0; let ok = 1;
  for b in input {
    if b > 255 { set ok = 0; }
    if body == 0 {
      if b == 0 { set ok = 0; }
      set left = b; set body = 1; set sum = b;
    } else {
      if left == 0 {
        if b != (sum & 255) { set ok = 0; }
        emit out 256;
        set body = 0;
      } else {
        emit out b;
        set sum = sum + b;
        set left = left - 1;
      }
    }
  }
  return ok & (body == 0);
}
""")


# ---- distinct

def distinct(xs):
    return list(dict.fromkeys(xs))


def make_distinct(rng):
    pool = [rng.choice((0, 1, 2**32 - 1, rng.randrange(2**32))) for _ in range(rng.randrange(1, 9))]
    return [rng.choice(pool) for _ in range(rng.randrange(24))], []


brief("distinct", 0, 256, """
The input is a list of arbitrary words. Publish each different value once, in the order of its first
appearance. For example `5,9,5,0,9` publishes `5,9,0`. Every input is accepted. Empty input
publishes an empty output.
""", distinct, make_distinct, """
export app;

stream app(mut array out, array input) returns word budget steps 15*n*n + 13*n + 5 width n {
  let i = 0;
  for x in input {
    let seen = 0; let j = 0;
    for y in input {
      if (j < i) & (y == x) { set seen = 1; }
      set j = j + 1;
    }
    if seen == 0 { emit out x; }
    set i = i + 1;
  }
  return 1;
}
""")


# ---- alarm

def alarm(xs, high, hold):
    out, run = [], 0
    if hold == 0:
        return None
    for i, x in enumerate(xs):
        run = run + 1 if x > high else 0
        if run == hold:
            out.append(i + 1 - hold)
    return out or None


def make_alarm(rng):
    high = rng.choice((0, 10, 10, 10, 2**32 - 1))
    xs = [rng.choice((high, min(high + 1, 2**32 - 1), 0, 2**32 - 1, 2**32 - 1)) for _ in range(rng.randrange(25))]
    return xs, [high, rng.choice((0, 1, 2, 2, 3, 3, 4))]


brief("alarm", 2, 4096, """
The input is a list of sensor samples. The plugin takes two word arguments, `high` then `hold`. An
alarm is a maximal run of at least `hold` consecutive samples that are each greater than `high`.
Publish the zero-based position of the first sample of every alarm, in order.

Reject if there is no alarm or if `hold` is 0.
""", alarm, make_alarm, """
export app;

stream app(mut array out, array input, word high, word hold) returns word budget steps 23*n + 13 width n {
  let run = 0; let i = 0; let any = 0;
  for x in input {
    set i = i + 1;
    if x > high {
      set run = run + 1;
      if run == hold { emit out i - hold; set any = 1; }
    } else { set run = 0; }
  }
  return any & (hold != 0);
}
""")


# ---- unpack

def unpack(xs):
    if len(xs) % 2:
        return None
    out = []
    for count, value in zip(xs[::2], xs[1::2]):
        if not 1 <= count <= 8:
            return None
        out += [value] * count
    return out


def make_unpack(rng):
    xs = [w for _ in range(rng.randrange(7)) for w in (rng.choice((1, 2, 3, 7, 8)), rng.randrange(2**32))]
    return mutate(rng, xs, (0, 1, 8, 9, 2**32 - 1)), []


brief("unpack", 0, 1024, """
The input is a run-length code: pairs of a count and a value. Publish each value as many times as
its count says. For example `3,7,1,0` publishes `7,7,7,0`. Values are arbitrary words. Empty input
publishes an empty output.

Reject if the length is odd or a count is not from 1 to 8.
""", unpack, make_unpack, """
export app;

stream app(mut array out, array input) returns word budget steps 52*n + 13 width 8*n {
  let count = 0; let odd = 0; let ok = 1;
  for x in input {
    if odd == 0 {
      if (x == 0) | (x > 8) { set ok = 0; }
      set count = x; set odd = 1;
    } else {
      set odd = 0;
      if count > 0 { emit out x; }
      if count > 1 { emit out x; }
      if count > 2 { emit out x; }
      if count > 3 { emit out x; }
      if count > 4 { emit out x; }
      if count > 5 { emit out x; }
      if count > 6 { emit out x; }
      if count > 7 { emit out x; }
    }
  }
  return ok & (odd == 0);
}
""")
