export const focusRing =
  "focus-visible:outline-2 focus-visible:outline-offset-4 focus-visible:outline-sun";
export const field = `cursor-pointer touch-manipulation ${focusRing}`;
export const press = `${field} transition active:scale-97 disabled:cursor-default disabled:opacity-32`;
export const link = `${field} transition hover:text-ice`;
export const button = `${press} hover:text-ice`;
export const navLink = `${link} min-h-6`;
export const copyText = "text-dim text-pretty";
export const heading =
  "font-semibold leading-[1.06] tracking-heading text-balance";
export const rail = "w-full max-w-rail mx-auto";
export const centerX = "left-1/2 -translate-x-1/2";
export const overlay = "absolute inset-0 size-full [image-rendering:pixelated]";
export const disclosure = "border-y border-line group";
export const summary = `${focusRing} relative py-5 pr-8 cursor-pointer list-none tracking-label transition-colors hover:text-ice [&::-webkit-details-marker]:hidden before:absolute before:right-0.5 before:top-1/2 before:w-3 before:h-stroke before:bg-ice before:-translate-y-1/2 before:transition before:duration-210 after:absolute after:right-0.5 after:top-1/2 after:w-3 after:h-stroke after:bg-ice after:-translate-y-1/2 after:rotate-90 after:transition after:duration-210 group-open:after:rotate-0 group-open:after:opacity-0`;
export const mono = "font-plex leading-[normal]";
export const terminal =
  "font-plex text-13 leading-[1.6] whitespace-pre-wrap wrap-anywhere overflow-auto bg-ink text-pale";
export const toolbar =
  "flex items-center justify-between bg-deck text-haze py-2.25 px-4.5 max-phone:px-3";
