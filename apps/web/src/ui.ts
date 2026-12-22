export const focusRing =
  "focus-visible:z-1 focus-visible:outline-2 focus-visible:outline-offset-4 focus-visible:outline-focus focus-visible:ring-4 focus-visible:ring-surface";
export const insetRing =
  "focus-visible:outline-2 focus-visible:-outline-offset-2 focus-visible:outline-focus";
export const focusProxy =
  "has-focus-visible:outline-2 has-focus-visible:outline-offset-4 has-focus-visible:outline-focus has-focus-visible:ring-4 has-focus-visible:ring-surface";
const hit =
  "hit after:absolute after:top-1/2 after:left-1/2 after:size-target after:-translate-1/2 active:after:scale-104";
export const field = `cursor-pointer touch-manipulation ${focusRing}`;
export const tap = `${field} transition-compositor active:scale-97 disabled:cursor-default disabled:opacity-32`;
export const press = `relative ${hit} ${tap}`;
export const placedLink = `${hit} ${field} transition-compositor hover:text-original`;
export const link = `relative ${placedLink}`;
export const button = `${press} hover:text-original`;
export const primary = `${press} inline-flex items-center justify-center rounded-control bg-surface-inverse font-semibold text-ink-inverse`;
export const secondary = `${press} inline-flex items-center justify-center rounded-control border border-line-control hover:bg-surface-raised`;
export const tab = `${press} group flex items-center gap-2.5 text-body min-h-15.5 text-ink-muted aria-pressed:text-ink before:absolute before:inset-x-0 before:-bottom-px before:h-0.5 before:bg-revised before:opacity-0 before:scale-x-35 before:origin-center before:transition-compositor before:duration-state aria-pressed:before:opacity-100 aria-pressed:before:scale-x-100 max-phone:flex-col max-phone:gap-1.5 max-phone:py-2.5 max-phone:px-1.25 max-phone:text-label`;
export const fileTab = `${press} text-ink-muted hover:text-ink aria-pressed:text-ink before:absolute before:inset-x-0 before:-bottom-1 before:h-0.5 before:origin-center before:scale-x-35 before:opacity-0 before:transition-compositor before:duration-state aria-pressed:before:scale-x-100 aria-pressed:before:opacity-100`;
export const transcript = {
  command: "text-ink mt-3.5 first:mt-0",
  blocked: "text-revised",
  allowed: "text-pass",
  note: "text-ink-muted",
} as const;
export const choice = `${press} min-h-11.5 border border-line-control rounded-control font-plex leading-[normal] text-ui hover:text-original hover:bg-surface-raised aria-pressed:border-revised aria-pressed:bg-revised-wash aria-pressed:text-revised max-phone:text-note max-mini:px-0.5`;
export const navLink = `${link} inline-flex min-h-6 items-center`;
export const entry = `${focusRing} min-h-hit min-w-0 text-body caret-pass placeholder:text-ink-muted`;
export const swap = "grid justify-items-start *:col-start-1 *:row-start-1";
export const copyIdle =
  "transition-compositor duration-state group-data-copied:opacity-0";
export const copyDone =
  "opacity-0 transition-compositor duration-state group-data-copied:opacity-100";
export const badge =
  "inline-flex items-center rounded-control bg-surface-active px-2 py-0.5 font-plex text-note";
export const copyText = "text-ink-muted text-pretty";
export const heading =
  "font-semibold leading-[1.06] tracking-heading text-balance";
export const rail = "w-full max-w-rail mx-auto";
export const centerX = "left-1/2 -translate-x-1/2";
export const overlay = "absolute inset-0 size-full [image-rendering:pixelated]";
export const disclosure = "border-y border-line group";
export const summary = `${focusRing} relative min-h-hit py-5 pr-8 cursor-pointer touch-manipulation list-none tracking-label hover:text-original [&::-webkit-details-marker]:hidden before:absolute before:right-0.5 before:top-1/2 before:w-3 before:h-stroke before:bg-original before:-translate-y-1/2 before:transition-compositor before:duration-state after:absolute after:right-0.5 after:top-1/2 after:w-3 after:h-stroke after:bg-original after:-translate-y-1/2 after:rotate-90 after:transition-compositor after:duration-state group-open:after:rotate-0 group-open:after:opacity-0`;
export const mono = "font-plex leading-[normal]";
export const terminal = `${focusRing} rounded-panel font-plex leading-[1.6] whitespace-pre-wrap wrap-anywhere overflow-auto bg-surface-sunken text-ink`;
export const toolbar =
  "flex items-center justify-between bg-surface-raised text-ink-muted py-2.25 px-4.5 max-phone:px-3 min-h-hit";
export const dialog =
  "m-auto w-dialog rounded-frame border border-line-control bg-surface-raised p-nest text-ink shadow-raised motion-safe:open:animate-surface-in backdrop:bg-surface-scrim";
export const dialogBar = "flex items-center justify-between py-2 px-3";
export const dialogText = `${focusRing} block h-57.5 w-full resize-none rounded-panel bg-surface-sunken p-3 ${mono} text-label text-ink`;
