/**
 * A line's tree as SVG, node 0 at the bottom, the focus filled.  The tree's edges are plain lines;
 * the move a rule made is drawn as an arrow over them: straight along an edge or wherever the
 * segment is clear of other nodes, curved otherwise, and a loop for T.  The picture's box is
 * computed from what is drawn, so nothing is cut off.  In the context builder the nodes can be
 * clicked (`pick`), the one chosen ringed (`ring`).  A term line's frozen nodes (a term's own
 * branch) are drawn dashed (`frozen`).
 */
import type { Registry, Tree } from '../core/tree';

export function treeSvg(nodes: Tree, par: Registry, focus: number, arrow?: [number, number],
  o: { pick?: boolean; ring?: number; frozen?: number[] } = {}): string {
  const kids: Record<number, number[]> = {};
  nodes.forEach((n) => { kids[n] = []; });
  nodes.forEach((n) => {
    const p = par[n];
    if (p !== null && p !== undefined && kids[p]) kids[p].push(n);
  });
  Object.values(kids).forEach((a) => a.sort((x, y) => x - y));
  const pos: Record<number, { x: number; d: number }> = {};
  let leaf = 0, maxD = 0;
  const place = (n: number, d: number) => {
    maxD = Math.max(maxD, d);
    if (!kids[n].length) { pos[n] = { x: leaf++, d }; return; }
    kids[n].forEach((c) => place(c, d + 1));
    const xs = kids[n].map((c) => pos[c].x);
    pos[n] = { x: (Math.min(...xs) + Math.max(...xs)) / 2, d };
  };
  place(0, 0);

  const dx = 36, dy = 40, r = 10;
  const X = (n: number) => pos[n].x * dx, Y = (n: number) => (maxD - pos[n].d) * dy;
  const box = { x0: Infinity, y0: Infinity, x1: -Infinity, y1: -Infinity };
  const fit = (x: number, y: number, m = 0) => {
    box.x0 = Math.min(box.x0, x - m); box.y0 = Math.min(box.y0, y - m);
    box.x1 = Math.max(box.x1, x + m); box.y1 = Math.max(box.y1, y + m);
  };
  nodes.forEach((n) => fit(X(n), Y(n), r + (o.ring === n ? 6 : 2)));

  let s = '';
  const [a, b] = arrow && pos[arrow[0]] && pos[arrow[1]] ? arrow : [null, null];
  const isMove = (p: number, n: number) => a !== null && a !== b && ((a === p && b === n) || (a === n && b === p));
  for (const n of nodes) {
    const p = par[n];
    if (p !== null && p !== undefined && pos[p] && !isMove(p, n))
      s += `<line class="edge" x1="${X(p)}" y1="${Y(p)}" x2="${X(n)}" y2="${Y(n)}"/>`;
  }
  if (a !== null && b !== null) {
    let path: string, hx: number, hy: number, ang: number;
    if (a === b) {
      const x = X(a), y = Y(a);
      const at = (deg: number): [number, number] =>
        [x + r * Math.cos((deg * Math.PI) / 180), y + r * Math.sin((deg * Math.PI) / 180)];
      const [sx, sy] = at(-115), [ex, ey] = at(-25);
      const c1: [number, number] = [x - 16, y - 40], c2: [number, number] = [x + 36, y - 24];
      path = `M ${sx} ${sy} C ${c1[0]} ${c1[1]}, ${c2[0]} ${c2[1]}, ${ex} ${ey}`;
      [hx, hy] = [ex, ey];
      ang = (Math.atan2(ey - c2[1], ex - c2[0]) * 180) / Math.PI;
      fit(...c1, 2); fit(...c2, 2);
    } else {
      const x1 = X(a), y1 = Y(a), x2 = X(b), y2 = Y(b), len = Math.hypot(x2 - x1, y2 - y1);
      const ux = (x2 - x1) / len, uy = (y2 - y1) / len;
      const clear = nodes.every((n) => {
        if (n === a || n === b) return true;
        const t = (X(n) - x1) * ux + (Y(n) - y1) * uy;
        if (t <= 0 || t >= len) return true;
        return Math.abs((X(n) - x1) * uy - (Y(n) - y1) * ux) > r + 4;
      });
      if (clear) {
        const sx = x1 + ux * (r + 1), sy = y1 + uy * (r + 1);
        hx = x2 - ux * (r + 1); hy = y2 - uy * (r + 1);
        path = `M ${sx} ${sy} L ${hx} ${hy}`;
        ang = (Math.atan2(uy, ux) * 180) / Math.PI;
      } else {
        const off = 16 + len * 0.12, cx = (x1 + x2) / 2 - uy * off, cy = (y1 + y2) / 2 + ux * off;
        const tx = x2 - cx, ty = y2 - cy, tl = Math.hypot(tx, ty);
        hx = x2 - (tx / tl) * (r + 1); hy = y2 - (ty / tl) * (r + 1);
        const cl = Math.hypot(cx - x1, cy - y1);
        const sx = x1 + ((cx - x1) / cl) * (r + 1), sy = y1 + ((cy - y1) / cl) * (r + 1);
        path = `M ${sx} ${sy} Q ${cx} ${cy} ${hx} ${hy}`;
        ang = (Math.atan2(ty, tx) * 180) / Math.PI;
        fit((x1 + x2) / 2 - (uy * off) / 2, (y1 + y2) / 2 + (ux * off) / 2, 4);
      }
    }
    s += `<path class="arc" d="${path}"/>`;
    s += `<polygon class="head" points="0,0 -8,-4 -8,4" transform="translate(${hx},${hy}) rotate(${ang})"/>`;
  }
  for (const n of nodes) {
    const f = (n === focus ? ' foc' : '') + (o.frozen?.includes(n) ? ' frz' : ''), g = o.pick ? ` data-atnode="${n}"` : '';
    if (o.ring === n) s += `<circle class="ring" cx="${X(n)}" cy="${Y(n)}" r="${r + 4}"/>`;
    s += `<circle class="node${f}${o.pick ? ' pick' : ''}" cx="${X(n)}" cy="${Y(n)}" r="${r}"${g}/>`;
    s += `<text class="${f}${o.pick ? ' pick' : ''}" x="${X(n)}" y="${Y(n)}"${g}>${n}</text>`;
  }
  const pad = 4, W = box.x1 - box.x0 + 2 * pad, H = box.y1 - box.y0 + 2 * pad;
  return `<svg width="${W}" height="${H}" viewBox="${box.x0 - pad} ${box.y0 - pad} ${W} ${H}">${s}</svg>`;
}
