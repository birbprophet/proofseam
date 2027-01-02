use super::{Code, Core, Event, HEAVY, HEAVY_STEPS, Res, Val, failed_key, hit, key};

impl Core<'_> {
    pub(super) fn known_pair(&self, a: Val, b: Val) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        hit(Event::ConvCall);
        let known = self.caches.conv.find(key(a, b))?;
        hit(Event::ConvCached);
        Some(known != 0)
    }

    pub(super) fn finish_pair(&mut self, a: Val, b: Val, start: u64, result: Res<bool>) {
        match result {
            Ok(equal) => self.caches.conv.keep(key(a, b), u32::from(equal)),
            Err(Code::BUDGET) if self.steps.saturating_sub(start) >= HEAVY_STEPS => {
                let probed = failed_key(a, b);
                if self.caches.conv.find(probed).is_none() {
                    self.caches.conv.keep(probed, HEAVY);
                }
            }
            Err(_) => {}
        }
    }
}
