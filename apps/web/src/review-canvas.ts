import { assertCleanLayout } from "../scripts/verify-layout.ts";
export function review() {
  const deck = document.createElement("section");
  document.body.replaceChildren(deck);
  for (const width of [320, 390, 1280, 1440]) {
    const frame = document.createElement("iframe");
    frame.width = String(width);
    frame.height = "1200";
    frame.title = width + "px";
    const label = document.createElement("h2");
    label.textContent = frame.title;
    frame.onload = () => {
      const doc = frame.contentDocument;
      if (doc === null) return;
      assertCleanLayout(doc);
      label.textContent = frame.title + " passed";
    };
    frame.src = "/";
    deck.append(label, frame);
  }
}
