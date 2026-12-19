// Makes the built page one self-contained file, `dist/proof-tool.html`, to send to people
// directly: the script and the style sheet are written into the page, so it needs no server and
// opens from disk (browsers refuse a module script loaded from a `file://` address, but not one
// written into the page).  Run after `vite build` (`npm run build:single` does both).

import { readFileSync, writeFileSync } from 'node:fs';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';

const dist = join(dirname(fileURLToPath(import.meta.url)), '..', 'dist');
let html = readFileSync(join(dist, 'index.html'), 'utf8');
let scripts = 0;
let sheets = 0;

html = html.replace(
  /<script type="module" crossorigin src="\.\/(assets\/[^"]+\.js)"><\/script>/g,
  (_m, file: string) => {
    scripts++;
    // `</script` inside the code would end the element early.
    const js = readFileSync(join(dist, file), 'utf8').replace(/<\/script/gi, '<\\/script');
    return `<script type="module">\n${js}\n</script>`;
  },
);
html = html.replace(
  /<link rel="stylesheet" crossorigin href="\.\/(assets\/[^"]+\.css)">/g,
  (_m, file: string) => {
    sheets++;
    return `<style>\n${readFileSync(join(dist, file), 'utf8')}\n</style>`;
  },
);

if (scripts !== 1 || sheets !== 1 || /\.\/assets\//.test(html)) {
  throw new Error(`expected one script and one style sheet to inline (${scripts}, ${sheets})`);
}
writeFileSync(join(dist, 'proof-tool.html'), html);
console.log(`dist/proof-tool.html: ${Math.round(html.length / 1024)} KB`);
