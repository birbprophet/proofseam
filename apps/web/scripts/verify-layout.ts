export function assertCleanLayout(doc: Document) {
  const page = doc.documentElement;
  if (page.scrollWidth > page.clientWidth) throw new Error("overflow");
  const controls = doc.querySelectorAll(
    "nav button, nav a, #choices button, #chapters button, #walk button"
  );
  if (controls.length === 0) throw new Error("Missing controls");
  for (const a of controls) {
    const r = a.getBoundingClientRect();
    if (r.width < 24 || r.height < 24)
      throw new Error("tap-size " + a.textContent);
    for (const b of controls) {
      if (a === b) continue;
      const s = b.getBoundingClientRect();
      if (
        Math.min(r.right, s.right) > Math.max(r.left, s.left) &&
        Math.min(r.bottom, s.bottom) > Math.max(r.top, s.top)
      )
        throw new Error("collide " + a.textContent);
    }
  }
}
