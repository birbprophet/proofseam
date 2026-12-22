import * as Arr from "effect/Array";
import * as Str from "effect/String";
import type { Html } from "effect/ui/html";
import type * as View from "effect/ui/View";

import { FOOTER_LINKS, MARK_PATH, type SiteLink } from "./pages.ts";
import {
  button,
  copyDone,
  copyIdle,
  dialog,
  dialogBar,
  dialogText,
  link,
  navLink,
  rail,
  swap,
} from "./ui.ts";

const anchor = <M>(h: Html.H<M>, [href, label]: SiteLink) => {
  const item = h.a.class(navLink).attr("href", href);
  return Str.startsWith("https:")(href)
    ? item.attr("target", "_blank").attr("rel", "noopener").children(label)
    : item.children(label);
};

export interface HeaderOptions<M> {
  readonly h: Html.H<M>;
  readonly label: string;
  readonly home: string;
  readonly links: readonly SiteLink[];
  readonly action?: View.Input<M>;
}

export const siteHeader = <M>({
  h,
  label,
  home,
  links,
  action,
}: HeaderOptions<M>) =>
  h.nav
    .class(
      `${rail} flex items-center justify-between px-gutter py-6 text-ui max-phone:py-3.5`
    )
    .attr("aria-label", label)
    .children(
      h.a
        .class(
          `${link} flex min-h-6 items-center gap-2.25 text-subhead font-semibold tracking-brand max-phone:gap-1.5`
        )
        .attr("href", home)
        .children(
          h.svg
            .class("w-8 max-phone:w-6.5")
            .attr("viewBox", "0 0 32 30")
            .attr("fill", "currentColor")
            .attr("aria-hidden", "true")
            .children(h.path.attr("d", MARK_PATH)),
          "Proofseam"
        ),
      h.div
        .class(
          "flex items-center gap-6.75 max-phone:gap-3 max-phone:text-label max-tiny:text-note"
        )
        .children(...Arr.map(links, (item) => anchor(h, item)), action)
    );

export interface FooterOptions<M> {
  readonly h: Html.H<M>;
  readonly label: string;
  readonly back: SiteLink;
}

export const siteFooter = <M>({ h, label, back }: FooterOptions<M>) =>
  h.footer
    .class(
      `${rail} flex flex-wrap items-center justify-between gap-5.5 px-gutter py-6 text-label text-ink-muted max-phone:text-note`
    )
    .children(
      anchor(h, back),
      h.nav
        .class(
          "flex flex-wrap items-center justify-between gap-x-4.5 gap-y-5.5"
        )
        .attr("aria-label", label)
        .children(...Arr.map(FOOTER_LINKS, (item) => anchor(h, item)))
    );

export interface CopyButtonOptions<M> {
  readonly h: Html.H<M>;
  readonly id: string;
  readonly idle: string;
  readonly done: string;
  readonly className: string;
  readonly icon?: View.Input<M>;
}

export const copyButton = <M>({
  h,
  id,
  idle,
  done,
  className,
  icon,
}: CopyButtonOptions<M>) =>
  [
    h.button
      .attr("id", id)
      .attr("type", "button")
      .class(`${className} group`)
      .children(
        icon,
        h.span
          .class(swap)
          .children(
            h.span.class(copyIdle).children(idle),
            h.span.class(copyDone).attr("aria-hidden", "true").children(done)
          )
      ),
    h.p.attr("id", `${id}-status`).class("sr-only").attr("role", "status"),
  ] as const;

export interface CopyDialogOptions<M> {
  readonly h: Html.H<M>;
  readonly title: string;
  readonly text: string;
}

export const copyDialog = <M>({ h, title, text }: CopyDialogOptions<M>) =>
  h.dialog
    .attr("id", "copy-dialog")
    .class(dialog)
    .attr("aria-labelledby", "dialog-title")
    .attr("closedby", "any")
    .children(
      h.form
        .attr("method", "dialog")
        .class(dialogBar)
        .children(
          h.h2.attr("id", "dialog-title").children(title),
          h.button.class(button).children("Close")
        ),
      h.textarea
        .class(dialogText)
        .attr("aria-labelledby", "dialog-title")
        .attr("readonly", "")
        .value(text)
    );
