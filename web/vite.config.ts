import { defineConfig } from 'vitest/config';

// Relative base, so the built page can be served from a subfolder.  (Opened from disk, browsers
// refuse its module script; `npm run build:single` makes a one-file page that opens from disk.)
export default defineConfig({
  base: './',
  test: { include: ['test/**/*.test.ts'] },
});
