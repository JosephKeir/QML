/** Non-logical symbols with their arities (Lean `Signature`). */
export interface Sym { name: string; arity: number }
export interface Signature { funcs: Sym[]; rels: Sym[] }

export const emptySignature = (): Signature => ({ funcs: [], rels: [] });

/** Why a new symbol name is not allowed, or '' if it is.  `T` and `F` are ⊤ and ⊥; `all`, `ex`
 *  and `nu` are notation; `x₁`-style names are kept for bound variables. */
export function badSymbolName(sig: Signature, name: string, varNames: string[] = []): string {
  if (!/^[A-Za-z][A-Za-z0-9']*$/.test(name)) return 'a name starts with a letter';
  if (/^nu[0-9]*$/.test(name) || ['T', 'F', 'all', 'ex', 'base'].includes(name)) return `“${name}” is reserved`;
  if (/^x(_?[0-9]+)?$/.test(name)) return `${name} is kept for bound variables (x₁, x₂, …)`;
  if ([...sig.funcs, ...sig.rels].some((s) => s.name === name)) return 'already there';
  if (varNames.includes(name)) return 'already a variable';
  return '';
}

export const relArity = (sig: Signature, r: string): number | undefined =>
  sig.rels.find((s) => s.name === r)?.arity;
export const funcArity = (sig: Signature, f: string): number | undefined =>
  sig.funcs.find((s) => s.name === f)?.arity;
