"""Translate numeric suggestions to a standalone Lean proof obligation.

The generator is outside the proof. Emit only integers, fixed syntax
and known operations, irrespective of names or metadata in the input.
"""
import re


def natural(x):
    if type(x) is not int or x < 0:
        raise ValueError('expected a natural number')
    return str(x)


def term(expr):
    if isinstance(expr, str) and re.fullmatch(r'x[0-9]+', expr):
        return f'(e {int(expr[1:])}).toNat'
    if isinstance(expr, list):
        op, a, b = expr
        symbol = {'add': '+', 'mul': '*', 'mod': '%', 'sub': '-', 'div': '/'}[op]
        return f'({term(a)} {symbol} {term(b)})'
    return natural(expr)


def condition(test):
    op, left, right = test
    if op == 'imp':
        return f'({condition(left)} → {condition(right)})'
    rel = {'lt': '<', 'le': '≤', 'eq': '='}[op]
    return f'{term(left)} {rel} {term(right)}'


def bill(expr):
    k, *items = expr
    positive, negative = [], []
    if type(k) is not int:
        raise ValueError('expected a signed constant')
    (negative if k < 0 else positive).append(str(abs(k)))
    for i, c in items:
        if type(c) is not int:
            raise ValueError('expected a signed coefficient')
        if c:
            (negative if c < 0 else positive).append(f'{abs(c)} * (e {natural(i)}).toNat')
    out = ' + '.join(positive) or '0'
    if negative:
        out += ' - (' + ' + '.join(negative) + ')'
    return out


def point(p):
    facts = ' ∧\n      '.join(map(condition, p['facts'])) or 'True'
    charge = bill(p['bill'])
    return f'⟨{natural(p["pc"])},\n    fun e => {facts},\n    fun e => {charge}⟩'


def proof(raw, limit, hint, name='Submitted'):
    if type(raw) is not bytes:
        raise ValueError('expected binary data')
    if not re.fullmatch('[A-Z][a-zA-Z0-9_]*', name):
        raise ValueError('expected a simple namespace')
    points = ',\n  '.join(map(point, hint['points']))
    rows = [','.join(map(str, raw[i:i+24])) for i in range(0, len(raw), 24)]
    literal = ',\n  '.join(rows)
    return f"""import Lorenz.Wasm.Ceiling.Proof

namespace Lorenz.Wasm.Ceiling.{name}
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def image : ByteArray := ⟨#[
  {literal}]⟩

private def body : Entry := wasm_entry image

private def points : Map := [
  {points}]

theorem checked : Certified image {natural(limit)} {natural(hint['budget'])} := by
  refine ⟨body, by decide +kernel, ?_⟩
  cover_paths points depth {natural(hint['depth'])}

end Lorenz.Wasm.Ceiling.{name}
"""
