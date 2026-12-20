//! Independent scalar services. Scripted providers consume one sample per call.
use crate::inputs::Access;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const WALL: &str = "memobits:wall";
pub const MONOTONIC: &str = "memobits:monotonic";
pub const RANDOM: &str = "memobits:random";

#[derive(Clone)]
pub struct Source<T>(Arc<dyn Fn() -> Result<T, &'static str> + Send + Sync>);

impl<T: Send + 'static> Source<T> {
    pub fn script(samples: Vec<T>) -> Self {
        let values = Mutex::new(samples.into_iter());
        Self(Arc::new(move || {
            values
                .lock()
                .map_err(|_| "sample source unavailable")?
                .next()
                .ok_or("sample script exhausted")
        }))
    }
}
impl<T> Access<Source<T>> {
    pub fn sample(&self) -> Result<T, &'static str> {
        let Access::Granted(source) = self else {
            return Err("sample permission denied");
        };
        source.0()
    }
}

#[derive(Clone, Default)]
pub struct Samples {
    pub wall: Access<Source<i64>>,
    pub monotonic: Access<Source<i64>>,
    pub random: Access<Source<u32>>,
}

fn millis_before_epoch(distance: Duration) -> i128 {
    -(distance.as_nanos().div_ceil(1_000_000) as i128)
}

fn unix_millis(now: SystemTime) -> Result<i64, &'static str> {
    let millis = match now.duration_since(UNIX_EPOCH) {
        Ok(elapsed) => elapsed.as_millis() as i128,
        Err(before) => millis_before_epoch(before.duration()),
    };
    i64::try_from(millis).map_err(|_| "wall clock out of range")
}

impl Samples {
    pub fn native(wall: Option<bool>, monotonic: Option<bool>, random: Option<bool>) -> Self {
        fn bind<T>(
            grant: Option<bool>,
            read: impl Fn() -> Result<T, &'static str> + Send + Sync + 'static,
        ) -> Access<Source<T>> {
            match grant {
                Some(true) => Access::Granted(Source(Arc::new(read))),
                Some(false) => Access::Denied,
                None => Access::Absent,
            }
        }
        let origin = (monotonic == Some(true)).then(Instant::now);
        Self {
            wall: bind(wall, || unix_millis(SystemTime::now())),
            monotonic: bind(monotonic, move || {
                i64::try_from(
                    origin
                        .ok_or("monotonic clock unavailable")?
                        .elapsed()
                        .as_nanos(),
                )
                .map_err(|_| "monotonic clock out of range")
            }),
            random: bind(random, || {
                getrandom::u32().map_err(|_| "system random source unavailable")
            }),
        }
    }
    pub fn decision(&self, module: &str) -> Option<bool> {
        match module {
            WALL => self.wall.decision(),
            MONOTONIC => self.monotonic.decision(),
            RANDOM => self.random.decision(),
            _ => None,
        }
    }
    pub fn result_is_i64(&self, module: &str, operation: &str) -> Option<bool> {
        self.decision(module)?;
        match (module, operation) {
            (_, "granted") | (RANDOM, "next_u32") => Some(false),
            (WALL, "unix_ms") | (MONOTONIC, "elapsed_ns") => Some(true),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn wall_rounds_down_on_both_sides_of_epoch() {
        // Windows SystemTime represents 100 ns ticks. Keep these offsets
        // representable and test finer rounding directly on Duration below.
        assert_eq!(unix_millis(UNIX_EPOCH), Ok(0));
        assert_eq!(unix_millis(UNIX_EPOCH - Duration::from_micros(1)), Ok(-1));
        assert_eq!(unix_millis(UNIX_EPOCH - Duration::from_millis(1)), Ok(-1));
        assert_eq!(
            unix_millis(UNIX_EPOCH - Duration::from_micros(1001)),
            Ok(-2)
        );
        assert_eq!(unix_millis(UNIX_EPOCH + Duration::from_micros(1999)), Ok(1));
    }
    #[test]
    fn negative_submillisecond_rounding_is_independent_of_clock_precision() {
        for (ns, expected) in [(1, -1), (999_999, -1), (1_000_000, -1), (1_000_001, -2)] {
            assert_eq!(millis_before_epoch(Duration::from_nanos(ns)), expected);
        }
    }

    #[test]
    fn scripts_are_shared_by_clones_and_never_fall_back_to_native_sources() {
        let random = Access::Granted(Source::script(vec![0, u32::MAX]));
        assert_eq!(random.sample(), Ok(0));
        assert_eq!(random.clone().sample(), Ok(u32::MAX));
        assert_eq!(random.sample(), Err("sample script exhausted"));
        let disabled = Samples::native(None, Some(false), None);
        assert!(disabled.monotonic.sample().is_err());
        assert!(disabled.random.sample().is_err());
    }
}
