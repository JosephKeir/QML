import { describe, expect, it } from 'vitest';
import type { Env } from '../src/core/env';
import { closeAt, freeNodes, openAt, stageCheck, StageError } from '../src/core/syntax';
import { kSystem } from '../src/core/system';
import { arrows, leavesOf, pathTo, treeProblem } from '../src/core/tree';
import { wfProblem } from '../src/core/wf';
import { parseAt } from '../src/notation/parse';

const sig = { funcs: [], rels: ['p', 'q'].map((name) => ({ name, arity: 0 })) };
const reg = { 0: null, 1: 0, 2: 0, 3: 1 };
const env = (sys = {}): Env => ({ sig, sys: { ...kSystem(), ...sys }, reg, vars: {} });
const arr = (sys = {}) => [...arrows([0, 1, 2, 3], reg, { ...kSystem(), ...sys }).entries()]
  .map(([k, v]) => `${k} ${v}`).sort();

describe('trees', () => {
  it('paths, leaves and tree problems', () => {
    expect(pathTo(3, reg)).toEqual([0, 1, 3]);
    expect(leavesOf([0, 1, 2, 3], reg)).toEqual([2, 3]);
    expect(treeProblem([0, 3], reg)).toMatch('parent 1');
    expect(treeProblem([1], reg)).toMatch('root');
    expect(treeProblem([0, 9], reg)).toMatch('not registered');
  });
  it('arrows in K are the edges', () => {
    expect(arr()).toEqual(['0,1 edge', '0,2 edge', '1,3 edge']);
  });
  it('closes under each axiom', () => {
    expect(arr({ T: true }).filter((a) => a.includes('loop'))).toHaveLength(4);
    expect(arr({ B: true })).toContain('3,1 B: converse');
    expect(arr({ Four: true })).toContain('0,3 4: composite');
    expect(arr({ Five: true })).toContain('1,2 5: Euclidean');
    expect(arr({ Five: true })).toContain('1,1 5: Euclidean');
    expect(arr({ Five: true })).not.toContain('1,0 5: Euclidean');
    // S5: every pair.
    expect(arr({ T: true, B: true, Four: true })).toHaveLength(16);
  });
});

describe('formulas', () => {
  it('open and close are inverse', () => {
    const f = parseAt('@1 ([]p & nu1 @#0 q)', 0);
    expect(openAt(closeAt(f, 1), 1)).toEqual(f);
    expect(freeNodes(closeAt(f, 1)).has(1)).toBe(false);
  });
  it('rejects later formers at stage 3', () => {
    expect(() => stageCheck({ k: 'all', ty: { k: 'dia', a: { k: 'base' } }, b: { k: 'top' } })).toThrow(StageError);
    expect(() => stageCheck({ k: 'opn', y: { root: { free: 'y' }, steps: [] }, b: { k: 'top' } })).toThrow('stage 4');
    // Stage-3 terms pass the stage check; = still wants base terms.
    expect(() => stageCheck({ k: 'eq', a: { k: 'unit' }, b: { k: 'unit' } })).not.toThrow();
    expect(wfProblem(env(), { k: 'eq', a: { k: 'unit' }, b: { k: 'unit' } }, [0], 0, [])).toMatch('must be of type ι, not 𝟙');
  });
  it('well-formedness follows the arrows', () => {
    const t = [0, 1, 2, 3];
    expect(wfProblem(env(), parseAt('@1 @3 p', 0), t, 0, [])).toBe('');
    expect(wfProblem(env(), parseAt('@3 p', 0), t, 0, [])).toMatch('arrow 0 → 3');
    expect(wfProblem(env({ Four: true }), parseAt('@3 p', 0), t, 0, [])).toBe('');
    expect(wfProblem(env(), parseAt('@0 p', 1), t, 1, [])).toMatch('arrow 1 → 0');
    expect(wfProblem(env({ B: true }), parseAt('@0 p', 1), t, 1, [])).toBe('');
    expect(wfProblem(env(), parseAt('r', 0), t, 0, [])).toMatch('not a relation symbol of the signature');
    expect(wfProblem(env(), parseAt('[]p', 4), t, 4, [])).toMatch('not in the tree');
    expect(wfProblem(env(), parseAt('[][]p', 0), [0], 0, [])).toBe('');
  });
});
