const COPIED_MS = 1900;

export interface CopyOptions {
  readonly button: HTMLElement;
  readonly status: HTMLElement;
  readonly text: () => string;
  readonly dialog: HTMLDialogElement;
}

export const bindCopy = ({ button, status, text, dialog }: CopyOptions) => {
  const area = dialog.querySelector("textarea");
  if (area === null) throw new Error("Missing copy text");
  let hold: Animation | undefined;
  const reset = () => {
    delete button.dataset.copied;
    status.textContent = "";
  };
  const copy = async () => {
    try {
      await navigator.clipboard.writeText(text());
    } catch {
      area.value = text();
      dialog.addEventListener("close", () => (area.value = area.defaultValue), {
        once: true,
      });
      dialog.showModal();
      area.select();
      return;
    }
    hold?.cancel();
    button.dataset.copied = "";
    status.textContent = "Copied";
    hold = button.animate([], COPIED_MS);
    hold.onfinish = reset;
  };
  button.addEventListener("click", () => void copy());
  return () => hold?.finish();
};

export const bindArrowKeys = (root: HTMLElement) => {
  root.addEventListener("keydown", (event) => {
    if (event.key !== "ArrowLeft" && event.key !== "ArrowRight") return;
    const items = Array.from(root.querySelectorAll("button"));
    const at =
      event.target instanceof HTMLButtonElement
        ? items.indexOf(event.target)
        : -1;
    if (at === -1) return;
    event.preventDefault();
    const step = event.key === "ArrowRight" ? 1 : -1;
    const next = items[(at + step + items.length) % items.length];
    next.click();
    next.focus();
  });
};
