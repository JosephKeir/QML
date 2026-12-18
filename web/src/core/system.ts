/**
 * The system: Lean's `class ModalSys` (`QML_v14_Symbols`).  K is always on; the weak axioms close
 * the tree's arrows (`Tree.Arrow`); the strong rows (`onto`/`inj`, by half and kind) concern
 * objects only, so they are recorded but change nothing until stage 4.
 */

export type Axiom = 'T' | 'D' | 'B' | 'Four' | 'Five';
export const AXIOMS: Axiom[] = ['T', 'D', 'B', 'Four', 'Five'];

/** Lean's `Kind`: the arrow a strong law is about. */
export type Kind = 'edge' | 'loop' | 'conv' | 'ser' | 'comp' | 'eucl';
export type Half = 'box' | 'dia';
export type Law = 'onto' | 'inj';

export interface ModalSys {
  T: boolean; D: boolean; B: boolean; Four: boolean; Five: boolean;
  /** Strong rows, keyed `law.half.kind` (e.g. `onto.dia.edge`: naming). */
  strong: Record<string, boolean>;
}

export const kSystem = (): ModalSys => ({ T: false, D: false, B: false, Four: false, Five: false, strong: {} });

/** The six axioms as the system panel shows them. */
export interface AxiomInfo {
  id: 'K' | Axiom;
  name: string;
  kind: Kind;
  weak: string;
  /** What the strong rows act on (writeup §11). */
  rows: string;
}

export const AXIOM_INFO: AxiomInfo[] = [
  { id: 'K', name: 'K', kind: 'edge', weak: 'Edges: up a branch of the tree.', rows: 'value pairs' },
  { id: 'T', name: 'T', kind: 'loop', weak: 'Loops: every node sees itself.', rows: 'value pairs' },
  { id: 'D', name: 'D', kind: 'ser', weak: 'Every node has a successor: rule D removes an unused leaf.',
    rows: 'some successor' },
  { id: 'B', name: 'B', kind: 'conv', weak: 'Converses: back down an edge.', rows: 'value pairs' },
  { id: 'Four', name: '4', kind: 'comp', weak: 'Composites: arrows compose.', rows: 'lifts' },
  { id: 'Five', name: '5', kind: 'eucl',
    weak: 'Euclidean steps: two arrows from a node give one between their ends.', rows: 'lifts' },
];

/** The four strong rows of an axiom, with their keys and names (writeup §0 terminology). */
export function strongRows(a: AxiomInfo): { key: string; label: string }[] {
  const rows: [Law, Half, string][] = [
    ['onto', 'box', `strong surjective ${a.name}, necessary objects${a.id === 'K' ? ' (comprehension)' : ''}`],
    ['onto', 'dia', `strong surjective ${a.name}, possible objects${a.id === 'K' ? ' (naming)' : ''}`],
    ['inj', 'box', `strong injective ${a.name}, necessary objects`],
    ['inj', 'dia', `strong injective ${a.name}, possible objects`],
  ];
  return rows.map(([law, half, label]) => ({ key: `${law}.${half}.${a.kind}`, label }));
}
