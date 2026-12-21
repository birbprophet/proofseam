export const focusRing =
  "focus-visible:outline-2 focus-visible:outline-offset-4 focus-visible:outline-focus focus-visible:ring-4 focus-visible:ring-surface";
export const field = `cursor-pointer touch-manipulation ${focusRing}`;
export const press = `${field} transition-compositor active:scale-97 disabled:cursor-default disabled:opacity-32`;
export const link = `${field} transition-compositor hover:text-original`;
export const button = `${press} hover:text-original`;
export const navLink = `${link} min-h-6`;
export const copyText = "text-ink-muted text-pretty";
export const heading =
  "font-semibold leading-[1.06] tracking-heading text-balance";
export const rail = "w-full max-w-rail mx-auto";
export const centerX = "left-1/2 -translate-x-1/2";
export const overlay = "absolute inset-0 size-full [image-rendering:pixelated]";
export const disclosure = "border-y border-line group";
export const summary = `${focusRing} relative py-5 pr-8 cursor-pointer list-none tracking-label hover:text-original [&::-webkit-details-marker]:hidden before:absolute before:right-0.5 before:top-1/2 before:w-3 before:h-stroke before:bg-original before:-translate-y-1/2 before:transition-compositor before:duration-state after:absolute after:right-0.5 after:top-1/2 after:w-3 after:h-stroke after:bg-original after:-translate-y-1/2 after:rotate-90 after:transition-compositor after:duration-state group-open:after:rotate-0 group-open:after:opacity-0`;
export const mono = "font-plex leading-[normal]";
export const terminal =
  "font-plex leading-[1.6] whitespace-pre-wrap wrap-anywhere overflow-auto bg-surface-sunken text-ink";
export const toolbar =
  "flex items-center justify-between bg-surface-raised text-ink-muted py-2.25 px-4.5 max-phone:px-3";
