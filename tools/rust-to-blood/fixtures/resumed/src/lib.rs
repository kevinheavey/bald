//! A caught panic that can only go on.
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

/// Both jobs run even if the first panics.
fn in_order<T: ?Sized, X, Y>(
    state: &mut T,
    first: impl FnOnce(&mut T) -> X,
    second: impl FnOnce(&mut T) -> Y,
) -> (X, Y) {
    match catch_unwind(AssertUnwindSafe(|| first(state))) {
        Ok(value) => (value, second(state)),
        Err(error) => {
            let _ = catch_unwind(AssertUnwindSafe(|| second(state)));
            resume_unwind(error)
        }
    }
}

fn turned<X, Y>(later: bool, first: impl FnOnce() -> X, second: impl FnOnce() -> Y) -> (X, Y) {
    match later {
        false => (first(), second()),
        true => {
            let second = catch_unwind(AssertUnwindSafe(second));
            let first = catch_unwind(AssertUnwindSafe(|| first()));
            match (first, second) {
                (Err(error), _) | (Ok(_), Err(error)) => resume_unwind(error),
                (Ok(first), Ok(second)) => (first, second),
            }
        }
    }
}

fn halves(xs: &mut [u32]) -> u32 {
    let sum = match catch_unwind(AssertUnwindSafe(|| {
        xs[0] /= 2;
        xs[1] /= 2;
        xs[0] + xs[1]
    })) {
        Ok(sum) => sum,
        Err(panic) => resume_unwind(panic),
    };
    sum + 1
}

/// Here a panic would be seen, so this is refused.
fn or_zero(x: u32) -> u32 {
    match catch_unwind(|| 10 / x) {
        Ok(value) => value,
        Err(_) => 0,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ordered() {
        let mut names = vec!["a".to_owned()];
        let found = in_order(
            &mut names,
            |names| {
                names.push("b".into());
                names.len()
            },
            |names| names.join("-"),
        );
        assert_eq!(found, (2, "a-b".to_owned()));
        let mut bytes = [0, 0];
        let found = in_order(
            &mut bytes[..],
            |out| {
                out[0] = 7;
                out[1]
            },
            |out| {
                out[1] = out[0] + 1;
                out[1]
            },
        );
        assert_eq!((found, bytes), ((0, 8), [7, 8]));
    }

    #[test]
    fn places() {
        for later in [false, true] {
            let made = turned(later, || "first".to_owned(), || vec![1, 2]);
            assert_eq!(made, ("first".to_owned(), vec![1, 2]));
        }
        assert_eq!(turned(true, || Err::<(), _>("one"), || Ok::<u8, &str>(2)), (Err("one"), Ok(2)));
    }

    #[test]
    fn sums() {
        let mut xs = [8, 5];
        assert_eq!(halves(&mut xs), 7);
        assert_eq!(xs, [4, 2]);
    }

    #[test]
    #[should_panic(expected = "index out of bounds: the len is 1 but the index is 1")]
    fn goes_on() {
        halves(&mut [8]);
    }

    #[test]
    fn seen() {
        assert_eq!(or_zero(0), 0);
    }
}
