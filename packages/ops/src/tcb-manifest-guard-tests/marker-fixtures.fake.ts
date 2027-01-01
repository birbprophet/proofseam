import type { TcbLanguage, TcbMarker } from "../tcb-manifest-guard/schema.ts";

export const extForLanguage = (language: TcbLanguage): string => {
  if (language === "lean") {
    return ".lean";
  }
  if (language === "rust") {
    return ".rs";
  }
  return ".ts";
};

const markerExecutableSnippet = (
  marker: TcbMarker,
  language: TcbLanguage,
  suffix = ""
): { readonly src: string; readonly embeddedLanguage?: "lean" } => {
  if (marker === "@[extern]") {
    if (language === "lean") {
      return { src: `@[extern "c_fn"] def f${suffix} : Nat := 0\n` };
    }
    if (language === "ts") {
      return {
        src: `export const probe${suffix} = \`@[extern "c_fn"] def f${suffix} : Nat := 0\\n\`;\n`,
        embeddedLanguage: "lean",
      };
    }
    return { src: "@[extern]\n" };
  }
  if (marker === "@[implemented_by]") {
    if (language === "lean") {
      return { src: `@[implemented_by f] def g${suffix} : Nat := 0\n` };
    }
    if (language === "ts") {
      return {
        src: `export const probe${suffix} = \`@[implemented_by f] def g${suffix} : Nat := 0\\n\`;\n`,
        embeddedLanguage: "lean",
      };
    }
    return { src: "@[implemented_by]\n" };
  }
  if (language === "lean") {
    return { src: `def probe${suffix} := ${marker}\n` };
  }
  if (language === "rust") {
    return { src: `pub fn probe${suffix}() { let _ = ${marker}; }\n` };
  }
  return { src: `export const probe${suffix} = ${marker};\n` };
};

const markerCommentDecoy = (
  marker: TcbMarker,
  language: TcbLanguage
): string => {
  if (language === "lean") {
    return `-- ${marker}\n/- outer /- ${marker} -/ still comment ${marker} -/\ndef clean : Nat := 0\n`;
  }
  if (language === "rust") {
    return `// ${marker}\n/* outer /* ${marker} */ still comment ${marker} */\npub fn clean() -> u32 { 0 }\n`;
  }
  return `// ${marker}\n/* ${marker} */\nexport const clean = 0;\n`;
};

const markerStringDecoy = (
  marker: TcbMarker,
  language: TcbLanguage
): string => {
  if (language === "lean") {
    return `def s1 : String := "${marker}"\ndef s2 : String := r#"${marker}"#\n`;
  }
  if (language === "rust") {
    return `pub const S1: &str = "${marker}";\npub const S2: &str = r#"${marker}"#;\npub const S3: &[u8] = br#"${marker}"#;\npub const S4: &core::ffi::CStr = cr#"${marker}"#;\n`;
  }
  return `export const s1 = "${marker}";\nexport const s2 = '${marker}';\nexport const s3 = \`${marker}\`;\nexport const r1 = /${marker}/u;\n`;
};

export const EMBEDDED_BYPASS_CASES: ReadonlyArray<{
  readonly src: string;
  readonly marker: TcbMarker;
  readonly expected: number;
}> = [
  {
    src: "export const a = `s\\u006frry`;\n",
    marker: "sorry",
    expected: 1,
  },
  {
    src: "export const a = `a\\x78iom`;\n",
    marker: "axiom",
    expected: 1,
  },
  {
    src: "export const a = `un\\x73afe`;\n",
    marker: "unsafe",
    expected: 1,
  },
  {
    src: 'export const a = `@[ex\\x74ern "foo"]`;\n',
    marker: "@[extern]",
    expected: 1,
  },
  {
    src: "export const a = `enableInitializersExecu\\x74ion`;\n",
    marker: "enableInitializersExecution",
    expected: 1,
  },
  {
    src: 'export const a = `def x : Nat := ${"sorry"}`;\n',
    marker: "sorry",
    expected: 1,
  },
  {
    src: 'export const a = `def x : Nat := ` + "sorry";\n',
    marker: "sorry",
    expected: 1,
  },
  {
    src: 'export const a = `def a := "${\'x"\\ndef b := sorry --\'}"`\n',
    marker: "sorry",
    expected: 1,
  },
  {
    src: 'export const a = `def a := ${flag ? "sorry" : "ok"}`;\n',
    marker: "sorry",
    expected: 1,
  },
  {
    src: "export const a = String.raw`def x := sorry`;\n",
    marker: "sorry",
    expected: 1,
  },
  {
    src: "export const a = String.raw`s\\u006frry`;\n",
    marker: "sorry",
    expected: 0,
  },
];

export const DYNAMIC_CONSTRUCTION_CASES: ReadonlyArray<string> = [
  "export const a = String.fromCharCode(115, 111, 114, 114, 121);\n",
  "export const a = String.fromCodePoint(115, 111, 114, 114, 121);\n",
  'export const a = Buffer.from("c29ycnk=", "base64");\n',
  'export const a = `def x : Nat := ${["sor", "ry"].join(sep)}`;\n',
  'export const a = `def x : Nat := ${parts.join("")}`;\n',
  'import * as Arr from "effect/Array";\nexport const a = `def x : Nat := ${Arr.join(["sor", "ry"], sep)}`;\n',
  'export const a = `def x : Nat := ${"so".concat(tail)}`;\n',
  'export const a = `def x : Nat := ${"sorx".replace("x", "ry")}`;\n',
  'export const a = `def x : Nat := ${"sorx".replaceAll("x", "ry")}`;\n',
  'export const a = `def x : Nat := ${"xsorry".slice(1)}`;\n',
  'export const a = `def x : Nat := ${"xsorry".substring(1)}`;\n',
  'export const a = `def x : Nat := ${"xsorry".substr(1)}`;\n',
  'export const a = `def x : Nat := ${"sorry".repeat(1)}`;\n',
  'export const a = `def x : Nat := ${"s,o".split(",")}`;\n',
  'export const a = `def x : Nat := ${Array.from("sorry")}`;\n',
  "export const a = `def x : Nat := ${new TextDecoder().decode(bytes)}`;\n",
  'export const a = `def x : Nat := ${atob("c29ycnk=")}`;\n',
  'export const a = `def x : Nat := ${globalThis.atob("c29ycnk=")}`;\n',
  'export const a = `def x : Nat := ${Array.prototype.join.call(["sor", "ry"], "")}`;\n',
];

export const markerFixtureOps = {
  markerCommentDecoy,
  markerExecutableSnippet,
  markerStringDecoy,
};
