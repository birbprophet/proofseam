import { Schema } from "effect";
import { Html } from "effect/ui/html";
const Site = Html.component({
  name: "Proofseam",
  model: Schema.Null,
  message: Schema.Never,
}).make({
  init: () => null,
  update: () => null,
  view: (h) =>
    h.div.id("page").children(
      h.header.attr("id", "top").children(
        h.canvas.attr("aria-hidden", "true"),
        h.nav.children(
          h.a
            .class("brand")
            .attr("href", "#top")
            .children(
              h.svg
                .attr("viewBox", "0 0 32 30")
                .attr("fill", "currentColor")
                .attr("aria-hidden", "true")
                .children(
                  h.path.attr(
                    "d",
                    "M0 13h5V8h5V3h5v5h-3v5H7v5H0zm32 0h-5V8h-5V3h-5v5h3v5h5v5h7zM6 22h9v4H6zm11 0h9v4h-9z"
                  )
                ),
              "Proofseam"
            ),
          h.div
            .class("links")
            .children(
              h.a.attr("href", "#agent").children("Agent prompt"),
              h.button.attr("id", "pause").attr("aria-label", "Pause motion")
            )
        ),
        h.div
          .class("hero")
          .children(
            h.h1.children("What changed in the theorem?"),
            h.p.children(
              "Lean accepts both proofs. Proofseam checks whether the revised theorem still implies the original."
            )
          ),
        h.div
          .class("swipe")
          .children(
            h.div
              .class("beam")
              .children(
                h.span.children(
                  h.svg
                    .attr("width", "26")
                    .attr("height", "20")
                    .attr("fill", "none")
                    .attr("stroke", "currentColor")
                    .attr("stroke-width", "1.7")
                    .attr("aria-hidden", "true")
                    .children(h.path.attr("d", "M9 4l-6 6 6 6m8-12 6 6-6 6"))
                )
              ),
            h.input
              .attr("id", "reveal")
              .attr("type", "range")
              .attr("min", "0")
              .attr("max", "100")
              .value("55")
              .attr("aria-label", "Slide between base and head statements")
          ),
        h.div.attr("id", "inspection").attr("aria-live", "polite"),
        h.div
          .class("compare")
          .children(
            h.button
              .attr("id", "base")
              .children(h.small.children("base.lean"), h.b.children("P ↔ Q")),
            h.button
              .attr("id", "head")
              .children(
                h.small.children("head.lean"),
                h.b.attr("id", "after").children("P → Q")
              )
          ),
        h.a
          .attr("href", "#case")
          .class("hintDrag")
          .children("Test a statement ↓")
      ),
      h.main.attr("id", "case").children(
        h.div.id("lab-root"),
        h.details
          .attr("id", "lean")
          .open(true)
          .children(
            h.summary.children("Lean source"),
            h.p
              .class("note")
              .children(
                "The table treats P and Q independently. Here P means ",
                h.code.children("both a b = true"),
                " and Q means ",
                h.code.children("a = true ∧ b = true"),
                ". The implementation makes them equivalent, so all three statements are provable."
              ),
            h.pre
              .attr("id", "code")
              .children(
                "def both (a b : Bool) := a && b\n\ntheorem rule (a b : Bool) :\n    both a b = true → (a = true ∧ b = true) := by\n  cases a <;> cases b <;> decide\n"
              )
          )
      ),
      h.canvas.class("tide").attr("id", "river").attr("aria-hidden", "true"),
      h.section.class("check").children(
        h.h2.attr("id", "decision").children("The gate blocks this change."),
        h.p
          .class("lead")
          .attr("id", "reason")
          .children("The revision drops Q → P."),
        h.div.class("shell").children(
          h.div
            .class("bar")
            .children(
              h.div.children(
                h.svg
                  .attr("width", "18")
                  .attr("height", "16")
                  .attr("viewBox", "0 0 18 16")
                  .attr("fill", "none")
                  .attr("stroke", "currentColor")
                  .children(
                    h.rect
                      .attr("x", "1")
                      .attr("y", "1")
                      .attr("rx", "2")
                      .attr("width", "16")
                      .attr("height", "14"),
                    h.path.attr("d", "m4 5 3 3-3 3m5 0h4")
                  ),
                "~/proofseam"
              ),
              h.button.attr("id", "clear").children("clear")
            ),
          h.div
            .attr("id", "screen")
            .attr("role", "region")
            .attr("aria-label", "Replay terminal")
            .attr("tabindex", "0")
            .children(
              h.div.attr("id", "history").attr("role", "log"),
              h.form
                .class("prompt")
                .children(
                  h.label.attr("for", "line").children("❯"),
                  h.input
                    .attr("id", "line")
                    .attr("aria-label", "Replay command")
                    .attr("placeholder", "help")
                    .attr("autocomplete", "off")
                    .attr("autocorrect", "off")
                    .attr("autocapitalize", "off")
                    .attr("spellcheck", "false")
                    .attr("maxlength", "220"),
                  h.button.attr("aria-label", "Run command").children("↵")
                )
            ),
          h.div
            .class("hint")
            .children(
              h.span.attr("id", "status").children("Implication · replay"),
              h.span.children("↑ history   Tab complete")
            )
        ),
        h.div
          .class("suggest")
          .children(
            h.button.children("run"),
            h.button.children("cat head.lean"),
            h.button.children("json"),
            h.button.children("help")
          ),
        h.p
          .class("note")
          .children(
            "Recorded with Lean 4.36.0. Type ",
            h.code.children("help"),
            " for replay commands."
          ),
        h.details
          .class("receipt")
          .children(
            h.summary.children("Raw CLI output"),
            h.p
              .class("note")
              .children(
                "Proofseam CLI 1.0.0. The recording includes both Lean files, the exit code and the original JSON."
              ),
            h.pre.attr("id", "raw"),
            h.div
              .class("actions")
              .children(
                h.button.attr("id", "download").children("Download recording")
              )
          )
      ),
      h.section
        .attr("id", "agent")
        .class("endcap")
        .children(
          h.canvas.attr("id", "echo").attr("aria-hidden", "true"),
          h.h2.children("Review your Lean diff."),
          h.p.children(
            "Ask your agent to run Proofseam and report what changed. Setup requires your approval."
          ),
          h.button
            .class("copy")
            .children(
              h.svg
                .attr("width", "18")
                .attr("height", "18")
                .attr("fill", "none")
                .attr("stroke", "currentColor")
                .attr("stroke-width", "1.5")
                .attr("aria-hidden", "true")
                .children(
                  h.rect
                    .attr("x", "6")
                    .attr("y", "6")
                    .attr("width", "10")
                    .attr("height", "10")
                    .attr("rx", "1.5"),
                  h.path.attr("d", "M12 4V2H2v10h2")
                ),
              h.span.attr("aria-live", "polite").children("Copy agent prompt")
            )
        ),
      h.footer
        .class("foot")
        .children(
          h.a.attr("href", "#top").children("Back to the lake ↑"),
          h.nav
            .class("foot-links")
            .attr("aria-label", "Site")
            .children(
              h.a.attr("href", "/docs").children("Docs"),
              h.a.attr("href", "/about").children("About"),
              h.a.attr("href", "/pricing").children("Pricing"),
              h.a.attr("href", "/privacy").children("Privacy"),
              h.a.attr("href", "/contact").children("Contact"),
              h.a.attr("href", "/llms.txt").children("llms.txt"),
              h.a.attr("href", "/openapi.json").children("OpenAPI"),
              h.a
                .attr("href", "https://github.com/birbprophet/proofseam")
                .attr("target", "_blank")
                .attr("rel", "noopener")
                .children("GitHub ↗")
            )
        ),
      h.dialog.children(
        h.form
          .attr("method", "dialog")
          .class("rulehead")
          .children(
            h.span.children("Select and copy the prompt"),
            h.button.children("Close")
          ),
        h.textarea.attr("readonly", "")
      )
    ),
});

export const SiteView = { component: Site };
