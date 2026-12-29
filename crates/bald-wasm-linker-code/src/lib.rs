//! Functions that the linker writes itself.
#![forbid(unsafe_code)]

use bald_wasm_binary::binary::uint;

/// A file and a symbol of it.
pub type Row = (usize, usize);

/// The constructors in the order that they run: by priority, then file by file as
/// listed. `runs` gives the function that a listed symbol stands for, if any.
#[inline]
pub fn constructors<'files, E>(
    files: impl Iterator<Item = (usize, &'files [(u32, usize)])>,
    runs: impl Fn(Row) -> Result<Option<Row>, E>,
) -> Result<Vec<(u32, Row)>, E> {
    let mut found = Vec::new();
    for (file, listed) in files {
        for &(priority, symbol) in listed {
            if let Some(function) = runs((file, symbol))? {
                found.push((priority, function));
            }
        }
    }
    found.sort_by_key(|&(priority, _)| priority);
    Ok(found)
}

/// The body of `__wasm_call_ctors`. It calls each function in turn and, like
/// wasm-ld, drops its results, of which `calls` has the number.
pub fn call_constructors(calls: &[(u32, usize)]) -> Vec<u8> {
    let mut body = vec![0];
    for &(function, results) in calls {
        call_and_drop(&mut body, function, results);
    }
    body.push(0x0b);
    body
}

fn call_and_drop(body: &mut Vec<u8>, function: u32, results: usize) {
    body.push(0x10);
    uint(body, function);
    for _ in 0..results {
        body.push(0x1a);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn constructors_run_by_priority_then_in_input_order() {
        let files: [&[_]; 3] = [&[(9, 0), (5, 1), (9, 2)], &[], &[(5, 3), (1, 4)]];
        let listed = files.into_iter().enumerate();
        let found = constructors(listed.clone(), |r| Ok::<_, ()>((r != (0, 2)).then_some((r.0 + 10, r.1))));
        assert_eq!(found, Ok(vec![(1, (12, 4)), (5, (10, 1)), (5, (12, 3)), (9, (10, 0))]));
        assert_eq!(constructors(listed, |r| if r.1 == 3 { Err("no") } else { Ok(Some(r)) }), Err("no"));
    }

    #[test]
    fn constructors_run_in_turn_and_leave_nothing() {
        assert_eq!(call_constructors(&[]), [0, 0x0b]);
        assert_eq!(call_constructors(&[(200, 0), (3, 2)]), [0, 0x10, 200, 1, 0x10, 3, 0x1a, 0x1a, 0x0b]);
    }
}
