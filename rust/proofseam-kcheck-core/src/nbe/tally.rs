#[cfg(feature = "attribution")]
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

macro_rules! events {
    ($($name:ident = $text:literal),* $(,)?) => {
        #[derive(Clone, Copy, Debug)]
        pub enum Event { $($name),* }

        #[cfg(feature = "attribution")]
        const ALL: &[(Event, &str)] = &[$((Event::$name, $text)),*];

        #[cfg(feature = "attribution")]
        fn count(event: Event) -> &'static AtomicU64 {
            match event {
                $(Event::$name => {
                    static COUNT: AtomicU64 = AtomicU64::new(0);
                    &COUNT
                })*
            }
        }
    };
}

events! {
    EvalApp = "eval app",
    EvalLam = "eval lambda",
    EvalPi = "eval pi",
    EvalLet = "eval let",
    EvalProj = "eval projection",
    EvalLeaf = "eval constant, sort or literal",
    EvalShared = "eval shared lookup",
    EvalSharedHit = "eval shared hit",
    AppProbe = "app probe",
    AppNew = "app new",
    ConvCall = "conv call",
    ConvCached = "conv cached",
    ConvCompare = "conv compare",
    ConvDecided = "conv decided at once",
    ConvAligned = "conv aligned",
    ConvAlignedFailed = "conv aligned failed",
    ConvProof = "conv proof irrelevance",
    ConvCheap = "conv after cheap reduction",
    ConvDelta = "conv by unfolding",
    ConvCongruent = "conv congruent",
    ConvLate = "conv late rules",
    SameHead = "same head tried",
    SameHeadFailed = "same head failed",
    Telescope = "telescope traversals",
    TelescopeBinder = "telescope binders",
    Expect = "expect",
    ExpectFits = "expect fits",
    ExpectEvaluated = "expect equal once evaluated",
    ExpectCompared = "expect compared",
    CheckStep = "check step",
    CheckKnown = "check known",
    Infer = "infer step",
    WhnfMiss = "whnf miss",
    Passed = "state noted",
    PassedKnown = "state known",
    ReadDirect = "read direct",
    ReadGeneric = "read generic",
    ReadRun = "read in a run",
}

#[cfg(feature = "attribution")]
pub fn hit(event: Event) {
    count(event).fetch_add(1, Relaxed);
}

#[cfg(feature = "attribution")]
pub fn hit_many(event: Event, times: usize) {
    count(event).fetch_add(u64::try_from(times).unwrap_or(0), Relaxed);
}

#[cfg(not(feature = "attribution"))]
#[inline]
pub const fn hit_many(_: Event, _: usize) {}

#[cfg(feature = "attribution")]
pub fn totals() -> impl Iterator<Item = (&'static str, u64)> {
    ALL.iter()
        .map(|&(event, name)| (name, count(event).load(Relaxed)))
}

#[cfg(not(feature = "attribution"))]
#[inline]
pub const fn hit(_: Event) {}
