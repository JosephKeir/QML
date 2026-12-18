/**
 * Writes every worked example as Lean, into `QML/QML_v14_WebExamples.lean`, so that `lake build
 * QML.QML_v14_WebExamples` checks them all (plan §8 step 3).  Run: `npm run export-examples`.
 */
import { writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { examplesLean } from '../src/export/examples';

const out = fileURLToPath(new URL('../../QML/QML_v14_WebExamples.lean', import.meta.url));
const text = examplesLean();
writeFileSync(out, text);
console.log(`wrote ${out} (${text.split('\n').length} lines)`);
