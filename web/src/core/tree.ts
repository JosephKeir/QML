/**
 * Trees and arrows.  A derivation has one node registry (node -> parent, the root 0 having none);
 * a line's tree is a set of registered nodes containing the root and closed downwards, so any two
 * trees of a derivation join by union (plan §3).
 */
import type { ModalSys } from './system';

export type Registry = Record<number, number | null>;
/** A tree: its nodes, sorted. */
export type Tree = number[];

export const rootRegistry = (): Registry => ({ 0: null });
export const sortNodes = (xs: Iterable<number>): Tree => [...new Set(xs)].sort((a, b) => a - b);
export const sameTree = (a: Tree, b: Tree): boolean => {
  const x = sortNodes(a), y = sortNodes(b);
  return x.length === y.length && x.every((n, i) => n === y[i]);
};

/** The path from the root to `n`, as a tree. */
export function pathTo(n: number, reg: Registry): Tree {
  const p: number[] = [];
  for (let x: number | null | undefined = n; x !== null && x !== undefined; x = reg[x]) p.push(x);
  return sortNodes(p);
}

/** Why `nodes` is not a tree of the registry, or ''. */
export function treeProblem(nodes: Tree, reg: Registry): string {
  if (!nodes.includes(0)) return 'a tree contains the root 0';
  for (const n of nodes) {
    if (!(n in reg)) return `node ${n} is not registered`;
    const p = reg[n];
    if (p !== null && !nodes.includes(p)) return `node ${n} is in the tree but its parent ${p} is not`;
  }
  return '';
}

export const nextNode = (reg: Registry): number => Math.max(...Object.keys(reg).map(Number)) + 1;
export const registered = (reg: Registry): number[] => sortNodes(Object.keys(reg).map(Number));

/** The leaves of a tree other than the root. */
export const leavesOf = (nodes: Tree, reg: Registry): number[] =>
  nodes.filter((c) => c !== 0 && !nodes.some((x) => reg[x] === c));

/** How an arrow arises, for display. */
export type ArrowWhy = 'edge' | 'T: loop' | 'B: converse' | '4: composite' | '5: Euclidean';

/**
 * The tree's arrows (Lean `Tree.Arrow`): edges up the tree, closed under the system's weak axioms.
 * A *frozen* node (a term's own `ν`, stage 3) is moved into and not out of to older ones: B's
 * converse and 5's Euclidean step start no arrow at it (Lean asks the node to be `Free`).
 */
export function arrows(nodes: Tree, reg: Registry, sys: ModalSys,
  frozen: ReadonlySet<number> = new Set()): Map<string, ArrowWhy> {
  const A = new Map<string, ArrowWhy>();
  const key = (a: number, b: number) => `${a},${b}`;
  const set = new Set(nodes);
  for (const n of nodes) {
    const p = reg[n];
    if (p !== null && p !== undefined && set.has(p)) A.set(key(p, n), 'edge');
    if (sys.T) A.set(key(n, n), 'T: loop');
  }
  for (let changed = true; changed;) {
    changed = false;
    const list = [...A.keys()].map((s) => s.split(',').map(Number));
    const add = (a: number, b: number, why: ArrowWhy) => {
      if (!A.has(key(a, b))) { A.set(key(a, b), why); changed = true; }
    };
    for (const [a, b] of list) {
      if (sys.B && !frozen.has(b)) add(b, a, 'B: converse');
      for (const [c, d] of list) {
        if (sys.Four && b === c) add(a, d, '4: composite');
        if (sys.Five && a === c && !frozen.has(b)) add(b, d, '5: Euclidean');
      }
    }
  }
  return A;
}

export const arrowWhy = (nodes: Tree, reg: Registry, sys: ModalSys, a: number, b: number,
  frozen?: ReadonlySet<number>) => arrows(nodes, reg, sys, frozen).get(`${a},${b}`);
