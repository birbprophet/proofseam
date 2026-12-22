import { bindArrowKeys, bindCopy } from "./controls.ts";

const required = <T extends Element>(selector: string): T => {
  const el = document.querySelector<T>(selector);
  if (el === null) throw new Error(`Missing ${selector}`);
  return el;
};

const dialog = required<HTMLDialogElement>("#copy-dialog");
const command = required<HTMLTextAreaElement>("#copy-dialog textarea");

for (const group of document.querySelectorAll<HTMLElement>("[data-select]")) {
  const items = group.querySelectorAll("button");
  group.addEventListener("click", ({ target }) => {
    const picked = target instanceof Element ? target.closest("button") : null;
    if (picked === null) return;
    for (const item of items) {
      item.setAttribute("aria-pressed", String(item === picked));
      const panel = item.getAttribute("aria-controls");
      if (panel !== null)
        required(`#${panel}`).toggleAttribute("data-active", item === picked);
    }
  });
  bindArrowKeys(group);
}

bindCopy({
  button: required("#copy"),
  status: required("#copy-status"),
  text: () => command.defaultValue,
  dialog,
});

for (const { id } of document.querySelectorAll("[data-code]")) {
  const settle = bindCopy({
    button: required(`#${id}-copy`),
    status: required(`#${id}-copy-status`),
    text: () => required(`#${id} pre[data-active]`).textContent,
    dialog,
  });
  required(`#${id} [data-select]`).addEventListener("click", settle);
}
