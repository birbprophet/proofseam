const ANNOTATIONS: &str = concat!(
    include_str!("../../vectors/annotations/part-01.ndjson"),
    include_str!("../../vectors/annotations/part-02.ndjson"),
);
const FAMILIES: &str = concat!(
    include_str!("../../vectors/families/part-01.ndjson"),
    include_str!("../../vectors/families/part-02.ndjson"),
);
const BYTES320: &str = concat!(
    include_str!("../../vectors/bytes320/part-01.ndjson"),
    include_str!("../../vectors/bytes320/part-02.ndjson"),
    include_str!("../../vectors/bytes320/part-03.ndjson"),
    include_str!("../../vectors/bytes320/part-04.ndjson"),
    include_str!("../../vectors/bytes320/part-05.ndjson"),
    include_str!("../../vectors/bytes320/part-06.ndjson"),
    include_str!("../../vectors/bytes320/part-07.ndjson"),
    include_str!("../../vectors/bytes320/part-08.ndjson"),
    include_str!("../../vectors/bytes320/part-09.ndjson"),
    include_str!("../../vectors/bytes320/part-10.ndjson"),
    include_str!("../../vectors/bytes320/part-11.ndjson"),
);

pub const FIXTURES: [&str; 16] = [
    ANNOTATIONS,
    FAMILIES,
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
pub const RARE: [&str; 5] = [
    include_str!("../../vectors/rare-projections320.ndjson"),
    include_str!("../../vectors/rare-opaque320.ndjson"),
    include_str!("../../vectors/rare-quot-lift320.ndjson"),
    include_str!("../../vectors/rare-quot-ind320.ndjson"),
    include_str!("../../vectors/rare-text320.ndjson"),
];
pub const PROOF_MAJOR: &str = include_str!("../../vectors/proof-major310.ndjson");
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
    ANNOTATIONS,
    include_str!("../../vectors/nested-eta320.ndjson"),
    FAMILIES,
    include_str!("../../vectors/prop-eta320.ndjson"),
];
pub const CONCURRENT: [&str; 6] = [
    FAMILIES,
    include_str!("../../vectors/flags320.ndjson"),
    include_str!("../../vectors/nested320.ndjson"),
    include_str!("../../vectors/scaling.ndjson"),
    include_str!("../../vectors/forged-choices320.ndjson"),
    include_str!("../../vectors/forged-levels.ndjson"),
];
pub const BYTES: [&str; 4] = [
    BYTES320,
    include_str!("../../vectors/forged-bytes-extra-field320.ndjson"),
    include_str!("../../vectors/forged-bytes-late320.ndjson"),
    include_str!("../../vectors/forged-bytes-collapsed320.ndjson"),
];
pub const SCALING: &str = include_str!("../../vectors/scaling.ndjson");
pub const BITWISE: &str = concat!(
    include_str!("../../vectors/bitwise320/part-01.ndjson"),
    include_str!("../../vectors/bitwise320/part-02.ndjson"),
    include_str!("../../vectors/bitwise320/part-03.ndjson"),
    include_str!("../../vectors/bitwise320/part-04.ndjson"),
    include_str!("../../vectors/bitwise320/part-05.ndjson"),
    include_str!("../../vectors/bitwise320/part-06.ndjson"),
    include_str!("../../vectors/bitwise320/part-07.ndjson"),
    include_str!("../../vectors/bitwise320/part-08.ndjson"),
    include_str!("../../vectors/bitwise320/part-09.ndjson"),
    include_str!("../../vectors/bitwise320/part-10.ndjson"),
    include_str!("../../vectors/bitwise320/part-11.ndjson"),
    include_str!("../../vectors/bitwise320/part-12.ndjson"),
    include_str!("../../vectors/bitwise320/part-13.ndjson"),
    include_str!("../../vectors/bitwise320/part-14.ndjson"),
    include_str!("../../vectors/bitwise320/part-15.ndjson"),
    include_str!("../../vectors/bitwise320/part-16.ndjson"),
    include_str!("../../vectors/bitwise320/part-17.ndjson"),
    include_str!("../../vectors/bitwise320/part-18.ndjson"),
);
pub const DIVISION: &str = concat!(
    include_str!("../../vectors/division310/part-01.ndjson"),
    include_str!("../../vectors/division310/part-02.ndjson"),
    include_str!("../../vectors/division310/part-03.ndjson"),
    include_str!("../../vectors/division310/part-04.ndjson"),
    include_str!("../../vectors/division310/part-05.ndjson"),
    include_str!("../../vectors/division310/part-06.ndjson"),
    include_str!("../../vectors/division310/part-07.ndjson"),
    include_str!("../../vectors/division310/part-08.ndjson"),
    include_str!("../../vectors/division310/part-09.ndjson"),
    include_str!("../../vectors/division310/part-10.ndjson"),
    include_str!("../../vectors/division310/part-11.ndjson"),
    include_str!("../../vectors/division310/part-12.ndjson"),
    include_str!("../../vectors/division310/part-13.ndjson"),
    include_str!("../../vectors/division310/part-14.ndjson"),
    include_str!("../../vectors/division310/part-15.ndjson"),
    include_str!("../../vectors/division310/part-16.ndjson"),
    include_str!("../../vectors/division310/part-17.ndjson"),
    include_str!("../../vectors/division310/part-18.ndjson"),
);
