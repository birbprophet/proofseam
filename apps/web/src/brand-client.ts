import { bindArrowKeys, bindCopy } from "./controls.ts";

const required = <T extends Element>(selector: string): T => {
  const el = document.querySelector<T>(selector);
  if (el === null) throw new Error(`Missing ${selector}`);
  return el;
};

for (const group of document.querySelectorAll<HTMLElement>("[data-select]")) {
  const items = group.querySelectorAll("button");
  group.addEventListener("click", ({ target }) => {
    const picked = target instanceof Element ? target.closest("button") : null;
    if (picked === null) return;
    for (const item of items)
      item.setAttribute("aria-pressed", String(item === picked));
  });
}
bindArrowKeys(required("#tabs"));

bindCopy({
  button: required("#copy"),
  status: required("#copy-status"),
  text: required("#copy-dialog textarea").textContent,
  dialog: required("#copy-dialog"),
});
