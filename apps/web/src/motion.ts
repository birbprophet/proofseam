const EASE_OUT = "cubic-bezier(0.22, 1, 0.36, 1)";

export interface NudgeOptions {
  readonly el: Element;
  readonly isDisabled: () => boolean;
  readonly y?: number;
  readonly duration?: number;
  readonly fromOpacity?: number;
}

export const nudge = ({
  el,
  isDisabled,
  y = 4,
  duration = 220,
  fromOpacity = 0.55,
}: NudgeOptions) => {
  if (isDisabled()) return;
  el.animate(
    [
      { opacity: fromOpacity, transform: `translateY(${y}px)` },
      { opacity: 1, transform: "translateY(0)" },
    ],
    { duration, easing: EASE_OUT }
  );
};

export interface DisclosureMotionOptions {
  readonly elements: readonly HTMLElement[];
  readonly isDisabled: () => boolean;
}

export const bindDisclosureMotion = ({
  elements,
  isDisabled,
}: DisclosureMotionOptions) => {
  for (const details of elements) {
    details.addEventListener("toggle", () => {
      if (!(details instanceof HTMLDetailsElement) || !details.open) return;
      for (const child of details.children) {
        if (child.tagName !== "SUMMARY")
          nudge({
            el: child,
            isDisabled,
            y: -5,
            duration: 220,
            fromOpacity: 0,
          });
      }
    });
  }
};

export interface RowFeedbackOptions {
  readonly root: HTMLElement;
  readonly getExplain: () => HTMLElement;
  readonly isDisabled: () => boolean;
}

export const bindRowFeedback = ({
  root,
  getExplain,
  isDisabled,
}: RowFeedbackOptions) => {
  root.addEventListener("click", (e) => {
    if (
      e.target instanceof Element &&
      e.target.closest("#rows button, #ticks button") !== null
    ) {
      requestAnimationFrame(() =>
        nudge({
          el: getExplain(),
          isDisabled,
          y: 3,
          duration: 180,
          fromOpacity: 0.55,
        })
      );
    }
  });
};
