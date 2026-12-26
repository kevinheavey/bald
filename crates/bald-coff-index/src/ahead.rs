//! What a later phase of the link worked out of an object ahead of its turn.

use std::any::Any;

/// Kept with the object until that phase takes it; not in a copy.
#[derive(Default)]
pub struct Ahead(bald_par::Mutex<Option<Box<dyn Any + Send>>>);

impl Ahead {
    pub fn is_empty(&self) -> bool {
        self.0.with(|kept| kept.is_none())
    }
    pub fn keep(&self, facts: impl Any + Send) {
        self.0.with(|kept| *kept = Some(Box::new(facts)));
    }
    /// What was kept, if it is a `T`.
    pub fn take<T: Any + Send>(&self) -> Option<T> {
        let kept = self.0.with(Option::take)?;
        kept.downcast().ok().map(|facts| *facts)
    }
}

impl Clone for Ahead {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl std::fmt::Debug for Ahead {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Ahead({})", !self.is_empty())
    }
}

#[cfg(test)]
mod tests {
    use super::Ahead;

    #[test]
    fn facts_are_taken_once_and_not_copied() {
        let ahead = Ahead::default();
        ahead.keep(7u32);
        assert!(!ahead.is_empty() && ahead.clone().is_empty());
        assert_eq!((ahead.take::<u32>(), ahead.take::<u32>()), (Some(7), None));
    }
}
