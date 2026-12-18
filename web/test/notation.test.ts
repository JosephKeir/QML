import { describe, expect, it } from 'vitest';
import { parseAt } from '../src/notation/parse';
import { printText } from '../src/notation/print';

const show = (s: string, at = 0, abbrev = true) => printText(parseAt(s, at), at, abbrev);

describe('parse and print', () => {
  it('round-trips the connectives with the usual precedence', () => {
    expect(show('[]p & q -> r | ~s')).toBe('□p ∧ q → r ∨ ¬s');
    expect(show('p -> q -> r')).toBe('p → (q → r)');
    expect(show('(p -> q) -> r')).toBe('(p → q) → r');
  });
  it('expands □ and ◇ at the focus and recognises them again', () => {
    expect(show('[]p', 0, false)).toBe('ν_0 @▢0 p');
    expect(show('<>p', 3, false)).toBe('¬ν_3 @▢0 ¬p');
    expect(show('[]<>p')).toBe('□◇p');
    expect(show('@1 []p', 0)).toBe('@1 □p');
    expect(printText(parseAt('@1 []p', 0), 0, false)).toBe('@1 ν_1 @▢0 p');
  });
  it('reads □ inside @ at the new place', () => {
    // □ under @1 is ν_1: a box at the focus 0 would be ν_0.
    expect(parseAt('@1 []p', 0)).toEqual({ k: 'goto', t: { free: 1 },
      b: { k: 'nu', m: { free: 1 }, b: { k: 'goto', t: { bnd: 0 }, b: { k: 'atom', r: 'p', args: [] } } } });
  });
  it('reports errors', () => {
    expect(() => parseAt('p ->', 0)).toThrow('ends too soon');
    expect(() => parseAt('@#0 p', 0)).toThrow('▢0 has no ν binding it');
    expect(() => parseAt('(p', 0)).toThrow('expected )');
    expect(() => parseAt('p $ q', 0)).toThrow("unexpected '$'");
    expect(() => parseAt('  ', 0)).toThrow('type a formula');
  });
  it('accepts the Unicode forms', () => {
    expect(show('□(p → q) ∧ ◇⊤ ∨ ⊥')).toBe('□(p → q) ∧ ◇⊤ ∨ ⊥');
    expect(show('ν0 @▢0 p')).toBe('□p');
  });
});
