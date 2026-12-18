import { defineConfig } from 'vitest/config';

// Relative base, so the built page also works when opened from disk or served from a subfolder.
export default defineConfig({
  base: './',
  test: { include: ['test/**/*.test.ts'] },
});
