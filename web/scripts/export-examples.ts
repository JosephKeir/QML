/**
 * Writes every worked example as Lean, into `QML/QML_v14_WebExamples.lean`, so that `lake build
 * QML.QML_v14_WebExamples` checks them all (plan §8 step 3), and the flat K examples into
 * `QML/QML_v14_FlatExamples.lean` (plan §13).  Run: `npm run export-examples`.
 */
import { writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { examplesLean } from '../src/export/examples';
import { buildFExample, FLAT_EXAMPLES } from '../src/flat/examples';
import { flatExamplesLean } from '../src/flat/export';

const write = (file: string, text: string) => {
  const out = fileURLToPath(new URL(`../../QML/${file}`, import.meta.url));
  writeFileSync(out, text);
  console.log(`wrote ${out} (${text.split('\n').length} lines)`);
};
write('QML_v14_WebExamples.lean', examplesLean());
write('QML_v14_FlatExamples.lean',
  flatExamplesLean(FLAT_EXAMPLES.map((ex) => ({ name: ex.name, d: buildFExample(ex) }))));
