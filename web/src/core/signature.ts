/** Non-logical symbols with their arities (Lean `Signature`). */
export interface Sym { name: string; arity: number }
export interface Signature { funcs: Sym[]; rels: Sym[] }

export const emptySignature = (): Signature => ({ funcs: [], rels: [] });

/** Why a new symbol name is not allowed, or '' if it is. */
export function badSymbolName(sig: Signature, name: string): string {
  if (!/^[a-z][A-Za-z0-9']*$/.test(name)) return 'a name starts with a lower-case letter';
  if (/^nu[0-9]*$/.test(name)) return '“nu” is reserved';
  if ([...sig.funcs, ...sig.rels].some((s) => s.name === name)) return 'already there';
  return '';
}

export const relArity = (sig: Signature, r: string): number | undefined =>
  sig.rels.find((s) => s.name === r)?.arity;
