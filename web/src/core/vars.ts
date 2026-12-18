/**
 * The variable registry (plan §9.2).  A derivation names each free variable once, with the node it is
 * declared at and its type (`base` until stage 3); the same name is the same variable throughout.  A
 * line's context lists, per node, a set of registered variables (Lean: the entries of each layer, in
 * an order the export chooses, §9.6).
 */
import type { Signature } from './signature';
import type { Ty } from './syntax';

export interface VarInfo { node: number; ty: Ty }
export type VarRegistry = Record<string, VarInfo>;

/** Names kept for bound variables, as printed: `x₁`, `x_1`, `x1`, and `x` itself, so that a
 *  variable's value at a node (`y_1`, printed with a subscript) never looks like a bound one. */
export const isBoundStyle = (name: string): boolean => /^x(_?[0-9]+|[₀-₉]+)?$/.test(name);

/** Why a new variable name is not allowed, or '' if it is. */
export function badVarName(sig: Signature, vars: VarRegistry, name: string, node: number): string {
  if (isBoundStyle(name)) return `${name} is kept for bound variables (x₁, x₂, …): y_1 would read as one`;
  if (!/^[a-z][A-Za-z0-9']*$/.test(name)) return 'a variable starts with a lower-case letter';
  if (/^nu[0-9]*$/.test(name) || name === 'base') return `“${name}” is reserved`;
  if ([...sig.funcs, ...sig.rels].some((s) => s.name === name)) return `${name} is a symbol of the signature`;
  const v = vars[name];
  if (v && v.node !== node) return `${name} is already a variable at node ${v.node}`;
  return '';
}

/** The variables of a context at a node. */
export const varsAt = (vars: VarRegistry, names: string[], node: number): string[] =>
  names.filter((x) => vars[x]?.node === node);

export const sortVars = (xs: Iterable<string>): string[] => [...new Set(xs)].sort();
export const sameVars = (a: string[], b: string[]): boolean => {
  const x = sortVars(a), y = sortVars(b);
  return x.length === y.length && x.every((n, i) => n === y[i]);
};
