use std::io::{self, Read};

pub const FIXTURES: [&str; 16] = [
    include_str!("../../vectors/annotations.ndjson"),
    include_str!("../../vectors/families.ndjson"),
    include_str!("../../vectors/levels.ndjson"),
    include_str!("../../vectors/level-types.ndjson"),
    include_str!("../../vectors/level-projections.ndjson"),
    include_str!("../../vectors/level-recursors.ndjson"),
    include_str!("../../vectors/shift-right.ndjson"),
    include_str!("../../vectors/flags320.ndjson"),
    include_str!("../../vectors/nested320.ndjson"),
    include_str!("../../vectors/nested-elim320.ndjson"),
    include_str!("../../vectors/choices320.ndjson"),
    include_str!("../../vectors/impredicative320.ndjson"),
    include_str!("../../vectors/parameter-only320.ndjson"),
    include_str!("../../vectors/prop-eta320.ndjson"),
    include_str!("../../vectors/nested-eta320.ndjson"),
    SCALING,
];
pub const FORGED: [&str; 12] = [
    include_str!("../../vectors/forged.ndjson"),
    include_str!("../../vectors/forged-levels.ndjson"),
    include_str!("../../vectors/forged-level-names.ndjson"),
    include_str!("../../vectors/forged-level-types.ndjson"),
    include_str!("../../vectors/forged-level-projections.ndjson"),
    include_str!("../../vectors/forged-nested320.ndjson"),
    include_str!("../../vectors/forged-erased-nested320.ndjson"),
    include_str!("../../vectors/forged-nested-elim320.ndjson"),
    include_str!("../../vectors/forged-nested-impredicative320.ndjson"),
    include_str!("../../vectors/forged-impredicative320.ndjson"),
    include_str!("../../vectors/forged-choices320.ndjson"),
    include_str!("../../vectors/forged-nested-eta320.ndjson"),
];
pub const STREAMS: [&str; 4] = [
    include_str!("../../vectors/annotations.ndjson"),
    include_str!("../../vectors/nested-eta320.ndjson"),
    include_str!("../../vectors/families.ndjson"),
    include_str!("../../vectors/prop-eta320.ndjson"),
];
pub const CONCURRENT: [&str; 6] = [
    include_str!("../../vectors/families.ndjson"),
    include_str!("../../vectors/flags320.ndjson"),
    include_str!("../../vectors/nested320.ndjson"),
    include_str!("../../vectors/scaling.ndjson"),
    include_str!("../../vectors/forged-choices320.ndjson"),
    include_str!("../../vectors/forged-levels.ndjson"),
];
pub const BYTES: [&str; 4] = [
    include_str!("../../vectors/bytes320.ndjson"),
    include_str!("../../vectors/forged-bytes-extra-field320.ndjson"),
    include_str!("../../vectors/forged-bytes-late320.ndjson"),
    include_str!("../../vectors/forged-bytes-collapsed320.ndjson"),
];
pub const SCALING: &str = include_str!("../../vectors/scaling.ndjson");
pub const BITWISE: &str = include_str!("../../vectors/bitwise320.ndjson");
pub const DIVISION: &str = include_str!("../../vectors/division310.ndjson");

pub struct Broken<'a> {
    pub text: &'a [u8],
    pub fails: bool,
}

impl Read for Broken<'_> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        match self.text.read(buf) {
            Ok(0) if self.fails => Err(io::Error::other("reader failed")),
            other => other,
        }
    }
}
