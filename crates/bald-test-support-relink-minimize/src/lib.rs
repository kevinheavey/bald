//! Shrink a failing relink fuzzing session to the edits it needs: a
//! sequence that fails as the whole did, from which no edit or run of
//! edits can be dropped and still fail so. It becomes a scenario test.

/// The shortest sequence `fails` still holds for that removing runs of
/// `items`, halving their length down to one, finds. `fails(items)` must
/// hold. Each trial replays from the start, so this is for short lists.
pub fn minimize<T: Clone>(items: &[T], fails: impl Fn(&[T]) -> bool) -> Vec<T> {
    let mut kept = items.to_vec();
    let mut run = kept.len().div_ceil(2).max(1);
    loop {
        let mut at = 0;
        while at < kept.len() {
            let end = (at + run).min(kept.len());
            let trial: Vec<T> = kept[..at].iter().chain(&kept[end..]).cloned().collect();
            if fails(&trial) {
                kept = trial;
            } else {
                at = end;
            }
        }
        if run == 1 {
            return kept;
        }
        run = run.div_ceil(2);
    }
}

#[cfg(test)]
mod tests {
    use super::minimize;

    #[test]
    fn keeps_only_what_the_failure_needs() {
        let items: Vec<u32> = (0..40).collect();
        let fails = |trial: &[u32]| trial.contains(&7) && trial.contains(&31) && trial.ends_with(&[39]);
        assert_eq!(minimize(&items, fails), [7, 31, 39]);
    }

    #[test]
    fn an_order_the_failure_needs_stays() {
        let items = [3, 1, 4, 1, 5, 9, 2, 6];
        let fails = |trial: &[i32]| trial.windows(2).any(|w| w == [5, 9]);
        assert_eq!(minimize(&items, fails), [5, 9]);
    }
}
