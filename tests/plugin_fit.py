"""Check old gates against new checked bodies at every installation step."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from plugin_readers import node
from plugins import BASE, ENTRY, EX, FAST, NODE, ROOT, expect, invoke


def put(tmp, name, text):
    path = tmp / name
    path.write_text(text)
    return path


def copy(name, steps, width, expr="x", source="src"):
    return f"""export {name};
stream {name}(mut array d, array {source}) returns word budget steps {steps} width {width} {{
  for x in {source} {{ emit d {expr}; }}
  return 1;
}}
"""


def single(tmp):
    old = put(tmp, "old.lorlib", copy("echo", "12*n+7", "n"))
    costly = copy("echo", "80*n+20", "2*n+5", source="reader")
    new = put(tmp, "new.lorlib", costly)
    client = put(tmp, "client.lor", 'use "old.lorlib"; plugin echo upto 16 publish with quota(Calls);')
    change = ("--replace", old, new)
    fit = ("--fit", *change, "--same")
    public = invoke("interface", new)
    expect("80*n + 20", public)
    for args in (("check", new, "--against", old), ("relink", client, old, new),
                 ("check", client, *change)):
        expect("pass price unproved", invoke(*args, reject=True))
    expect("identical admission gates and offers", invoke("relink", client, old, new, "--same", "--fit"))
    assert invoke("check", client) == invoke("check", client, *fit)
    for n in (0, 1, 3, 16):
        assert invoke("price", client, n) == invoke("price", client, n, *fit)
    image = tmp / "fit.wasm"
    text = invoke("compile", client, image, *fit)
    assert text == invoke("certify", client, image, *fit)
    assert text == invoke("target", client, *fit)
    quote = json.loads(invoke("certify", client, image, *fit, "--lengths", 3, "--quote-json"))
    assert quote["source"] == dict(steps=47, cells=6, frames=1, calls=1)
    for args, status in [((47, 6, 1, 1), 4), ((46, 6, 1, 1), 0),
                         ((47, 5, 1, 1), 0), ((47, 6, 1, 0), 2)]:
        expected = f"status={status} sent=" + ("[8,5,2]" if status == 4 else "none")
        expect(expected, invoke("run", client, "8,5,2", *args, *fit))
        expect(expected, invoke("trace", client, "--wasm", image, "8,5,2", *args, *fit))
        if NODE:
            reply = node(image, "8,5,2", *args, "--certify", client, *fit)
            assert reply["status"] == status
            assert reply["sent"] == ([8, 5, 2] if status == 4 else None)
    assert new.read_text() == costly and invoke("interface", new) == public
    # Both directions matter. A cheaper supplier still has to keep the
    # original one-short denial when installed with --fit.
    cheap = put(tmp, "cheap.lorlib", copy("echo", "4*n+4", "n"))
    cheaper = ("--replace", old, cheap)
    expect("status=4", invoke("run", client, "8,5,2", 46, 6, 1, 1, *cheaper))
    expect("status=0", invoke("run", client, "8,5,2", 46, 6, 1, 1, *cheaper, "--same", "--fit"))

    # A changed body may fit the old resource limits. Strict installation
    # still needs an offer proof and replay still needs the right binary.
    different = put(tmp, "different.lorlib", costly.replace("emit d x;", "emit d x + 1;"))
    other = ("--replace", old, different, "--fit")
    altered = tmp / "altered.wasm"
    invoke("compile", client, altered, *other)
    expect("sent=[9,6,3]", invoke("trace", client, "--wasm", altered, "8,5,2", 47, 6, 1, 1, *other))
    invoke("certify", client, image, *other, reject=True)
    invoke("certify", client, altered, *fit, reject=True)
    invoke("check", client, *other, "--same", reject=True)
    invoke("relink", client, old, different, "--fit", "--same", reject=True)

    # Rebuilding from the raw graph must retain the prior installation.
    # Otherwise the second swap silently gets the first supplier's 80*n.
    again = (*fit, "--replace", new, cheap)
    assert invoke("price", client, 3, *again) == invoke("price", client, 3)
    slow = put(tmp, "slow.lorlib", costly.replace("emit d x;", "repeat 12 { set i = 0; } emit d x;")
               .replace("for x", "let i = 0; for x"))
    invoke("check", slow, "--against", new)
    expect("pass price unproved", invoke("check", client, *change, "--fit", "--replace", new, slow,
                                        reject=True))
    expect("not an import", invoke("check", client, *fit, "--replace", old, cheap, reject=True))
    invoke("check", client, *other, "--replace", different, old, "--same", reject=True)

    for name, body, error in [
        ("bad-header", costly.replace("80*n+20", "1"), "pass step estimate"),
        ("bad-width", costly.replace("2*n+5", "0"), "width estimate"),
        ("peak", costly.replace("emit d x;", "emit d x; emit d x; finish d 0;"), "width unproved"),
        ("shape", costly.replace("array reader)", "array reader, word p)"), "changed stream signature"),
    ]:
        broken = put(tmp, name + ".lorlib", body)
        rejected = tmp / (name + ".wasm")
        expect(error, invoke("compile", client, rejected, "--replace", old, broken, "--fit", reject=True))
        assert not rejected.exists()
    expect("--fit requires --replace", invoke("check", client, "--fit", reject=True))
    expect("duplicate --fit", invoke("check", client, *fit, "--fit", reject=True))
    expect("duplicate --fit", invoke("relink", client, old, new, "--fit", "--fit", reject=True))
    expect("expected --replace", invoke("check", client, "--replace", old, "--fit", reject=True))
    expect("--fit requires a plugin", invoke("target", client, "--owner", "echo", "--upto", 16,
                                            *fit, reject=True))
    expect("--fit requires a plugin", invoke("relink", ROOT / "examples/codec.lor", old, new, "--fit",
                                            reject=True))
    expect("exceeds target limits", invoke("target", client, *fit, "--ops", 1, reject=True))

    # Fitting an exported stream leaves all other export obligations intact.
    interface = "export echo, wordCost;\nfn wordCost(word x) returns word steps infer { return x; }"
    left = put(tmp, "api.lorlib", old.read_text().replace("export echo;", interface))
    right = put(tmp, "bad-api.lorlib", costly.replace("export echo;", interface.replace(" x;", " x+1;")))
    app = put(tmp, "api.lor", client.read_text().replace("old.lorlib", "api.lorlib"))
    expect("'wordCost' price", invoke("relink", app, left, right, "--fit", reject=True))


def positions(tmp):
    # A transposition preserves the diagonal n=n. The two readers have
    # different prices when only one is long.
    old = put(tmp, "left.lorlib", """export list;
stream list(mut array d, array a, array b) returns word
    budget steps 9*len(a) + 9*len(b) + 5 width len(a) {
  for x in a { emit d x; }
  return 1;
}
""")
    provider = """export list;
stream list(mut array out, array l, array r) returns word
    budget steps 50*n + 20 width 2*n {
  for x in l { emit out x; }
  return 1;
}
"""
    new = put(tmp, "renamed.lorlib", provider)
    wrong = put(tmp, "right.lorlib", provider.replace("in l", "in r"))
    client = put(tmp, "list.lor",
                 'use "left.lorlib"; plugin list(first,second) upto (12,9) publish with quota(Calls);')
    flags = ("--fit", "--replace", old, new, "--same")
    for lengths in ((0, 8), (9, 0), (4, 4)):
        assert invoke("price", client, *lengths, *flags) == invoke("price", client, *lengths)
    expect("width unproved", invoke("relink", client, old, wrong, "--fit", reject=True))
    # Reader positions can be renamed. Declared field order cannot.
    pairs = """export pairs;
stream pairs(mut array d, array a {key,value}) returns word budget infer {
  for row in a { emit d row.key; }
  return 1;
}
"""
    left = put(tmp, "pairs.lorlib", pairs)
    right = put(tmp, "swapped.lorlib", pairs.replace("key,value", "value,key"))
    path = put(tmp, "pairs.lor", 'use "pairs.lorlib"; plugin pairs upto 16 publish with quota(Calls);')
    expect("changed the record fields", invoke("relink", path, left, right, "--fit", reject=True))


def pipeline(tmp):
    a = put(tmp, "stage1.lorlib", copy("first", "9*n+5", "n"))
    b = put(tmp, "stage2.lorlib", copy("second", "12*n+7", "n"))
    x = put(tmp, "a.lorlib", copy("first", "100*n+80", "4*n"))
    y = put(tmp, "b.lorlib", copy("second", "90*n+70", "3*n"))
    # The graph carries the defining path through a re-export.
    put(tmp, "public.lorlib", 'use "stage1.lorlib"; export first;')
    wrapper = put(tmp, "expose.lorlib", 'use "a.lorlib"; export first;')
    client = put(tmp, "pipeline.lor", """use "public.lorlib";
use "stage2.lorlib";
plugin first upto 16 then second publish with quota(Calls);
""")
    first, second = ("--replace", a, wrapper), ("--replace", b, y)
    flags = ("--fit", "--same", *first, *second)
    path = tmp / "pipeline.wasm"
    assert invoke("compile", client, path, *flags) == invoke(
        "certify", client, path, *second, *first, "--same", "--fit")
    assert invoke("price", client, 3) == invoke("price", client, 3, *flags)
    expect("sent=[3,6,7]", invoke("trace", client, "--wasm", path, "3,6,7", 500, 9, 1, 1, *flags))
    invoke("check", client, *flags, "--replace", x, a)
    expect("identical admission gates and offers", invoke("relink", ENTRY, BASE, FAST, "--fit", "--same"))

    # Same spelling in two private modules. One canonical provider cannot
    # take on two different prices for that binding in a single graph.
    one = put(tmp, "one.lorlib", copy("hidden", "9*n+5", "n"))
    two = put(tmp, "two.lorlib", copy("hidden", "12*n+7", "n"))
    common = put(tmp, "common.lorlib", copy("hidden", "80*n+20", "3*n"))
    first_private = put(tmp, "first-private.lorlib", 'use "one.lorlib";\n' + a.read_text())
    second_private = put(tmp, "second-private.lorlib", 'use "two.lorlib";\n' + b.read_text())
    private = put(tmp, "private.lor", client.read_text().replace("public.lorlib", first_private.name)
                  .replace("stage2.lorlib", second_private.name))
    base = ("check", private, "--fit", "--same", "--replace", one, common)
    invoke(*base)
    expect("conflicting installation prices", invoke(*base, "--replace", two, common, reject=True))


def lookup(tmp):
    client = EX / "allowance-rows.lor"
    old = client.with_suffix(".lorlib")
    new = put(tmp, "lookup.lorlib", old.read_text().replace(
        "steps infer", "budget steps 100*n*n+100*n+100 width 4*n"))
    flags = ("--replace", old, new, "--same", "--fit")
    image = tmp / "lookup.wasm"
    assert invoke("compile", client, image, *flags) == invoke("certify", client, image, *flags)
    req = ("501,2500,733,1200,501,700", 577, 24, 1, 3, 4400, "--lookup", "501=3500,733=1200")
    expected = invoke("run", client, *req)
    expect("queries=[501:3500,733:1200]", expected)
    expect("sent=[501,3200,300,733,1200,0]", expected)
    expect(expected, invoke("trace", client, "--wasm", image, *req, *flags))


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        tmp = Path(folder)
        single(tmp)
        positions(tmp)
        pipeline(tmp)
        lookup(tmp)
    print("Checked fitted stream budgets, one-short grants, provider identity and ordered replacements")
