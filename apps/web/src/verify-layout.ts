import * as Arr from "effect/Array";

const HIT = 44;
const OFFSETS = [-HIT / 2 + 0.5, 0, HIT / 2 - 0.5];

export function assertCleanLayout(doc: Document) {
  const page = doc.documentElement;
  if (page.scrollWidth > page.clientWidth) throw new Error("overflow");
  const controls = Arr.filter(
    doc.querySelectorAll("a, button:not([data-base]), summary"),
    (el) => el.checkVisibility() && !el.matches(":disabled")
  );
  if (controls.length === 0) throw new Error("Missing controls");
  for (const el of controls) {
    el.scrollIntoView({ block: "center", behavior: "instant" });
    const r = el.getBoundingClientRect();
    const x = r.left + r.width / 2;
    const y = r.top + r.height / 2;
    for (const dx of OFFSETS)
      for (const dy of OFFSETS)
        if (!el.contains(doc.elementFromPoint(x + dx, y + dy)))
          throw new Error(`tap-size ${el.textContent} at ${dx},${dy}`);
  }
  page.scrollTo({ top: 0, behavior: "instant" });
}
