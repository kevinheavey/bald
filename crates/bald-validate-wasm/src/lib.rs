//! Check a static WebAssembly function link against the original relocatable objects.
#![forbid(unsafe_code)]
mod data;
mod object;
use object::Target;
mod output;
mod reserved;
use std::collections::{BTreeMap, BTreeSet};
use wasmparser::{FuncType, FunctionBody, ValType, Validator};

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Unsupported(String),
    Contradiction(String),
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
            Self::Contradiction(s) => write!(f, "contradiction: {s}"),
        }
    }
}

impl std::error::Error for Error {}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Runtime {
    Bald,
    BaldIncremental,
    Lld,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Coverage {
    pub functions: usize,
    /// Relocation operands in live bodies, including data addresses.
    pub fields: usize,
    /// Live input body bytes and initialized array bytes.
    pub bytes: usize,
    pub discarded: usize,
}

#[derive(Default)]
struct Module<'a> {
    types: Vec<FuncType>,
    funcs: Vec<u32>,
    code: Vec<FunctionBody<'a>>,
}

impl Module<'_> {
    fn signature(&self, index: usize) -> Result<&FuncType, String> {
        let id = self.funcs.get(index).ok_or("missing function")?;
        self.types.get(*id as usize).ok_or_else(|| "missing function type".into())
    }
    fn types(&mut self, reader: wasmparser::TypeSectionReader<'_>) -> Result<(), String> {
        for ty in reader.into_iter_err_on_gc_types() {
            let ty = ty.map_err(parse_error)?;
            if ty.params().iter().chain(ty.results()).any(|&v| !matches!(v, ValType::I32 | ValType::I64)) {
                return Err("unsupported function parameter or result".into());
            }
            self.types.push(ty);
        }
        Ok(())
    }
}

fn parse_error(e: wasmparser::BinaryReaderError) -> String {
    e.to_string()
}

fn valid(bytes: &[u8]) -> Result<(), String> {
    Validator::new().validate_all(bytes).map_err(parse_error)?;
    Ok(())
}

/// Validate all application functions for wasm32. No production linker data structures
/// or object-to-output ordering assumptions are used.
pub fn validate(objects: &[&[u8]], image: &[u8], export: &str, gc: bool, runtime: Runtime) -> Result<Coverage, Error> {
    validate_width(objects, image, export, gc, runtime, false)
}

/// Check a memory64 link. The request, every object and the output
/// must agree on address width. Function indices are still u32.
pub fn validate64(
    objects: &[&[u8]],
    image: &[u8],
    export: &str,
    gc: bool,
    runtime: Runtime,
) -> Result<Coverage, Error> {
    validate_width(objects, image, export, gc, runtime, true)
}

fn validate_width(
    objects: &[&[u8]],
    image: &[u8],
    export: &str,
    gc: bool,
    runtime: Runtime,
    memory64: bool,
) -> Result<Coverage, Error> {
    if export.is_empty() || matches!(export, "__wasm_call_ctors" | "memory") {
        return Err(Error::Unsupported("invalid root name".into()));
    }
    let files = objects
        .iter()
        .enumerate()
        .map(|(i, data)| object::read(data, memory64).map_err(|why| Error::Unsupported(format!("object {i}: {why}"))))
        .collect::<Result<Vec<_>, _>>()?;
    let mut definitions = BTreeMap::new();
    let mut signatures = BTreeMap::new();
    for file in &files {
        for (i, &name) in file.names.iter().enumerate() {
            let ty = file.module.signature(i).map_err(Error::Unsupported)?;
            if signatures.insert(name, ty).is_some_and(|prior| prior != ty) {
                return Err(Error::Unsupported(format!("inconsistent function type {name:?}")));
            }
            if i >= file.imports && definitions.insert(name, (file, i - file.imports)).is_some() {
                return Err(Error::Unsupported(format!("duplicate strong definition {name:?}")));
            }
        }
    }
    if definitions.len() != signatures.len() || !definitions.contains_key(export) {
        return Err(Error::Unsupported("missing definition or export".into()));
    }
    let mut pending = if gc { vec![export] } else { definitions.keys().copied().collect() };
    let mut live = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if live.insert(name) {
            let (file, row) = definitions[name];
            for field in file.fields[row].values() {
                if let Target::Call(target) = field {
                    pending.push(target);
                }
            }
        }
    }
    let array = data::resolve(&files, &live)?;
    let initialized = array.map_or(0, <[u8]>::len);
    let out = output::read(image, export, gc, runtime, memory64, array).map_err(Error::Contradiction)?;
    if runtime == Runtime::BaldIncremental {
        reserved::check(image, gc, initialized)?;
    }
    if out.functions.len() != live.len() + usize::from(!gc) {
        return Err(Error::Contradiction("wrong live function count".into()));
    }
    let mut coverage =
        Coverage { functions: live.len(), discarded: definitions.len() - live.len(), ..Coverage::default() };
    coverage.bytes = initialized;
    for name in live {
        let (file, row) = definitions[name];
        let &index =
            out.functions.get(name).ok_or_else(|| Error::Contradiction(format!("missing live function {name:?}")))?;
        if out.module.signature(index).map_err(Error::Contradiction)? != signatures[name] {
            return Err(Error::Contradiction(format!("wrong function type {name:?}")));
        }
        let src = file.module.code[row].as_bytes();
        let dst = out.module.code[index].as_bytes();
        body(src, dst, &file.fields[row], &out.functions, runtime)
            .map_err(|why| Error::Contradiction(format!("{name}: {why}")))?;
        coverage.bytes += src.len();
        coverage.fields += file.fields[row].len();
    }
    Ok(coverage)
}

fn body(
    src: &[u8],
    dst: &[u8],
    fields: &BTreeMap<usize, Target<'_>>,
    index: &BTreeMap<&str, usize>,
    runtime: Runtime,
) -> Result<(), String> {
    let size = if runtime == Runtime::BaldIncremental { slot(src.len()).ok_or("body too large")? } else { src.len() };
    if size != dst.len() {
        return Err("wrong body length".into());
    }
    let mut cursor = 0;
    for (&at, &target) in fields {
        if src[cursor..at] != dst[cursor..at] {
            return Err(format!("changed ordinary bytes before field at {at:#x}"));
        }
        // Both modules have already passed structural Wasm validation.
        // A relocation must occupy one complete five-byte LEB, never
        // four immediate bytes followed by a plausible opcode.
        let mut reader = wasmparser::BinaryReader::new(&dst[at..at + 5], at as u64);
        match target {
            Target::Call(target) => {
                let got = reader.read_var_u32().map_err(parse_error)?;
                if !reader.eof() || index.get(target) != Some(&(got as usize)) {
                    return Err(format!("wrong call at {at:#x}, expected {target:?}, found index {got}"));
                }
            }
            Target::Address(name) => {
                if reader.read_var_i32().map_err(parse_error)? != data::base(runtime) || !reader.eof() {
                    return Err(format!("wrong address for {name:?} at {at:#x}"));
                }
            }
        }
        cursor = at + 5;
    }
    // The final end is part of the application. No-op reservation
    // bytes are legal only immediately before that opcode.
    let end = src.len() - 1;
    if src[cursor..end] != dst[cursor..end] || src.last() != dst.last() {
        return Err("changed ordinary function bytes".into());
    }
    if dst[end..size - 1].iter().any(|&b| b != 1) {
        return Err("wrong reserved body padding".into());
    }
    Ok(())
}

// Select the first permitted slot from 32, 48, 64, 96, ... which
// accommodates the function and the profile's edit allowance.
fn slot(len: usize) -> Option<usize> {
    let need = len.checked_add(len / 2)?.checked_add(24)?;
    let mut bound = 32usize;
    loop {
        if need <= bound {
            return Some(bound);
        }
        let mid = bound.checked_add(bound / 2)?;
        if need <= mid {
            return Some(mid);
        }
        bound = bound.checked_mul(2)?;
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn exact_slot_transitions() {
        for (size, small, big) in
            [(6, 32, 48), (17, 48, 64), (28, 64, 96), (49, 96, 128), (70, 128, 192), (113, 192, 256), (156, 256, 384)]
        {
            assert_eq!(super::slot(size - 1), Some(small));
            assert_eq!(super::slot(size), Some(big));
        }
        assert_eq!(super::slot(usize::MAX), None);
    }
}
