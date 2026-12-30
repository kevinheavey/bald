//! Functions that the linker writes itself.
#![forbid(unsafe_code)]

use bald_wasm_binary::binary::{blob, uint};
use hashbrown::HashMap;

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

/// What `call_constructors` needs of each constructor. `call` gives the number of its function and that of its results.
pub fn calls<E>(
    constructors: &[(u32, Row)],
    call: impl Fn(Row) -> Result<(u32, usize), E>,
) -> Result<Vec<(u32, usize)>, E> {
    let mut found = Vec::with_capacity(constructors.len());
    for &(_, function) in constructors {
        found.push(call(function)?);
    }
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

/// The types and bodies of functions, and the numbers of those that wrap commands.
pub type Wrappers = (Vec<(u32, Vec<u8>)>, HashMap<Row, u32>);

/// One function around each command, numbered from `first` on. More than one name can export a command.
/// `wrap` gives the type and body.
pub fn wrappers<E>(
    commands: &[Row],
    first: u32,
    wrap: impl Fn(Row) -> Result<(u32, Vec<u8>), E>,
) -> Result<Wrappers, E> {
    let mut functions = Vec::new();
    let mut numbers = HashMap::new();
    for &command in commands {
        if !numbers.contains_key(&command) {
            numbers.insert(command, first + functions.len() as u32);
            functions.push(wrap(command)?);
        }
    }
    Ok((functions, numbers))
}

/// The body of an exported command. As in wasm-ld, it calls `constructors`, which is
/// `__wasm_call_ctors` if the module has it, then `target` with its own parameters, then `destructors`.
pub fn command(constructors: Option<u32>, parameters: u32, target: u32, destructors: Option<u32>) -> Vec<u8> {
    let mut code = vec![0];
    if let Some(function) = constructors {
        call(&mut code, function);
    }
    for parameter in 0..parameters {
        code.push(0x20);
        uint(&mut code, parameter);
    }
    call(&mut code, target);
    if let Some(function) = destructors {
        call(&mut code, function);
    }
    code.push(0x0b);
    code
}

fn call(body: &mut Vec<u8>, function: u32) {
    body.push(0x10);
    uint(body, function);
}

fn call_and_drop(body: &mut Vec<u8>, function: u32, results: usize) {
    call(body, function);
    for _ in 0..results {
        body.push(0x1a);
    }
}

/// The body of a function that stands for one that no file defines. It takes no locals and traps.
pub const TRAP: [u8; 3] = [0, 0, 0x0b];

/// The bodies that the linker writes itself, apart from those that wrap commands.
#[derive(Default)]
pub struct Bodies {
    pub constructors: Option<Vec<u8>>,
    pub init_tls: Option<Vec<u8>>,
    /// How many functions stand for missing ones.
    pub missing: usize,
    pub data_relocs: Option<Vec<u8>>,
    pub init_memory: Option<Vec<u8>>,
    pub global_relocs: Option<Vec<u8>>,
    pub start: Option<Vec<u8>>,
}

impl Bodies {
    /// Their parts of the code section: before the functions that adapt signatures, and between
    /// those and all other functions of the inputs. `FinalFunctions::number` numbers them in this order.
    pub fn parts(&self) -> (Vec<u8>, Vec<u8>) {
        let mut before = Vec::new();
        optional(&mut before, &self.constructors);
        optional(&mut before, &self.init_tls);
        let mut after = Vec::new();
        for _ in 0..self.missing {
            blob(&mut after, &TRAP);
        }
        optional(&mut after, &self.data_relocs);
        optional(&mut after, &self.init_memory);
        optional(&mut after, &self.global_relocs);
        optional(&mut after, &self.start);
        (before, after)
    }
}

fn optional(out: &mut Vec<u8>, body: &Option<Vec<u8>>) {
    if let Some(body) = body {
        blob(out, body);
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
    fn each_constructor_is_called_as_its_function_asks() {
        let found = [(1, (12, 4)), (5, (10, 1))];
        assert_eq!(calls(&found, |(file, symbol)| Ok::<_, ()>((file as u32, symbol))), Ok(vec![(12, 4), (10, 1)]));
        assert_eq!(calls(&found, |r| if r.1 == 1 { Err("no") } else { Ok((0, 0)) }), Err("no"));
    }

    #[test]
    fn constructors_run_in_turn_and_leave_nothing() {
        assert_eq!(call_constructors(&[]), [0, 0x0b]);
        assert_eq!(call_constructors(&[(200, 0), (3, 2)]), [0, 0x10, 200, 1, 0x10, 3, 0x1a, 0x1a, 0x0b]);
    }

    #[test]
    fn bodies_are_in_the_order_of_their_numbers() {
        assert_eq!(Bodies::default().parts(), (vec![], vec![]));
        let body = |n| Some(vec![n]);
        let all = Bodies {
            constructors: body(1),
            init_tls: body(2),
            missing: 2,
            data_relocs: body(3),
            init_memory: body(4),
            global_relocs: body(5),
            start: body(6),
        };
        assert_eq!(all.parts(), (vec![1, 1, 1, 2], vec![3, 0, 0, 11, 3, 0, 0, 11, 1, 3, 1, 4, 1, 5, 1, 6]));
    }

    #[test]
    fn wrapper_calls_constructors_only_when_emitted() {
        assert_eq!(command(Some(3), 1, 9, Some(4)), [0, 0x10, 3, 0x20, 0, 0x10, 9, 0x10, 4, 0x0b]);
        // Without __wasm_call_ctors there is nothing to call, and the index
        // it would have had belongs to another function.
        assert_eq!(command(None, 0, 9, None), [0, 0x10, 9, 0x0b]);
    }

    #[test]
    fn a_command_has_one_wrapper_whatever_its_names() {
        let wrap = |r: Row| if r.0 == 9 { Err("no") } else { Ok((r.1 as u32, vec![r.0 as u8])) };
        let (functions, numbers) = wrappers(&[(1, 2), (3, 4), (1, 2), (5, 6)], 7, wrap).unwrap();
        assert_eq!(functions, [(2, vec![1]), (4, vec![3]), (6, vec![5])]);
        assert_eq!([(1, 2), (3, 4), (5, 6)].map(|r| numbers[&r]), [7, 8, 9]);
        assert_eq!(numbers.len(), 3);
        assert_eq!(wrappers(&[(1, 2), (9, 0)], 7, wrap), Err("no"));
    }

    #[test]
    fn command_forwards_multibyte_locals_and_function_indices() {
        use bald_wasm_binary::binary::Reader;

        for (before, after) in [(None, None), (Some(128), None), (None, Some(255)), (Some(u32::MAX), Some(1 << 28))] {
            for arity in [0, 1, 2, 3, 129, 16385] {
                let body = command(before, arity, u32::MAX, after);
                let mut r = Reader::new(&body);
                assert_eq!(r.byte().unwrap(), 0);
                if let Some(n) = before {
                    assert_eq!(r.byte().unwrap(), 0x10);
                    assert_eq!(r.u32().unwrap(), n);
                }
                for local in 0..arity {
                    assert_eq!(r.byte().unwrap(), 0x20);
                    assert_eq!(r.u32().unwrap(), local);
                }
                assert_eq!(r.byte().unwrap(), 0x10);
                assert_eq!(r.u32().unwrap(), u32::MAX);
                if let Some(n) = after {
                    assert_eq!(r.byte().unwrap(), 0x10);
                    assert_eq!(r.u32().unwrap(), n);
                }
                assert_eq!(r.byte().unwrap(), 0x0b);
                r.finish().unwrap();
            }
        }
    }
}
