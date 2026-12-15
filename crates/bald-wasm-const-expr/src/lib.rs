//! Shared global/element instruction decoding and element operand rewriting.
//! This checks encodings and references needed by linking, not operand stacks.
#![forbid(unsafe_code)]
mod decode;
pub mod global;
mod instruction;
use anyhow::{Context, Result, ensure};
use bald_wasm_binary::binary::{Reader, uint};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Operand {
    Function,
    Global,
    TypeIndex,
    SignedHeapType,
}
impl Operand {
    fn code(self) -> u8 {
        match self {
            Self::Function => 0,
            Self::Global => 2,
            Self::TypeIndex | Self::SignedHeapType => 6,
        }
    }
}
#[derive(Debug)]
struct Reference {
    start: usize,
    end: usize,
    kind: Operand,
    index: u32,
}

#[derive(Debug, Default)]
struct Decoded {
    // Binding changes recorded indices; emission copies the immutable literals.
    bytes: Vec<u8>,
    references: Vec<Reference>,
}

#[derive(Debug)]
enum Body {
    Function(u32),
    Decoded(Box<Decoded>),
}

/// Input indices, before linking-symbol lookup.
#[derive(Debug)]
pub struct Expression {
    body: Body,
    pub symbols: Vec<(u8, u32)>,
}

impl Expression {
    pub fn function(index: u32) -> Self {
        Self { body: Body::Function(index), symbols: Vec::new() }
    }

    pub fn read(reader: &mut Reader<'_>, passive: bool) -> Result<Self> {
        if reader.bytes.get(reader.pos) == Some(&0xd2) {
            let mut probe = Reader { bytes: reader.bytes, pos: reader.pos + 1 };
            let index = probe.u32()?;
            if probe.bytes.get(probe.pos) == Some(&0x0b) {
                reader.pos = probe.pos + 1;
                return Ok(Self::function(index));
            }
        }
        Ok(Self { body: Body::Decoded(Box::new(decode::read(reader, passive)?)), symbols: Vec::new() })
    }

    pub fn validate_indices(&self, types: usize, functions: usize, globals: usize) -> Result<()> {
        let decoded = match &self.body {
            Body::Function(index) => {
                ensure!((*index as usize) < functions, "invalid element function index");
                return Ok(());
            }
            Body::Decoded(decoded) => decoded,
        };
        for reference in &decoded.references {
            let index = reference.index as usize;
            match reference.kind.code() {
                6 => ensure!(index < types, "invalid element type index"),
                kind => ensure!(
                    index < if kind == 0 { functions } else { globals },
                    "invalid element {} index",
                    if kind == 0 { "function" } else { "global" }
                ),
            }
        }
        Ok(())
    }

    /// A failed lookup returns the intact expression for retry. A successful
    /// lookup transfers both allocations to a value which cannot be rebound.
    pub fn bind(
        mut self,
        symbols: &hashbrown::HashMap<(u8, u32), u32>,
        type_count: usize,
    ) -> Result<BoundExpression, (Self, anyhow::Error)> {
        match self.bind_with(|key| symbols.get(&key).copied(), type_count) {
            Ok(()) => Ok(BoundExpression { body: self.body, symbols: self.symbols }),
            Err(message) => Err((self, anyhow::Error::msg(message))),
        }
    }

    #[inline(always)]
    fn bind_with(&mut self, lookup: impl Fn((u8, u32)) -> Option<u32>, type_count: usize) -> Result<(), &'static str> {
        let decoded = match &mut self.body {
            Body::Function(index) => {
                let bound = lookup((0, *index)).ok_or("passive element reference has no linking symbol")?;
                *index = bound;
                self.symbols = vec![(0, bound)];
                return Ok(());
            }
            Body::Decoded(decoded) => decoded,
        };
        // Resolve everything before mutating, preserving the expression on error.
        let mut bound = Vec::new();
        for reference in &decoded.references {
            if reference.kind.code() == 6 {
                if reference.index as usize >= type_count {
                    return Err("invalid element type index");
                }
            } else {
                let index = lookup((reference.kind.code(), reference.index))
                    .ok_or("passive element reference has no linking symbol")?;
                bound.push((reference.kind.code(), index));
            }
        }
        let mut indices = bound.iter();
        for reference in &mut decoded.references {
            if reference.kind.code() != 6 {
                reference.index = indices.next().expect("resolved above").1;
            }
        }
        self.symbols = bound;
        Ok(())
    }
}

/// Only resolved expressions may be installed in an object or emitted.
#[derive(Debug)]
pub struct BoundExpression {
    body: Body,
    pub symbols: Vec<(u8, u32)>,
}
impl BoundExpression {
    fn function_symbol(&self) -> Option<u32> {
        match self.body {
            Body::Function(index) => Some(index),
            Body::Decoded(_) => None,
        }
    }

    fn write(&self, out: &mut Vec<u8>, types: &[u32], symbol: &mut impl FnMut(u32) -> Result<u32>) -> Result<()> {
        let decoded = match &self.body {
            Body::Function(index) => {
                out.push(0xd2);
                uint(out, symbol(*index)?);
                out.push(0x0b);
                return Ok(());
            }
            Body::Decoded(decoded) => decoded,
        };
        let mut copied = 0;
        for reference in &decoded.references {
            out.extend_from_slice(&decoded.bytes[copied..reference.start]);
            match reference.kind {
                Operand::Function | Operand::Global => uint(out, symbol(reference.index)?),
                Operand::TypeIndex | Operand::SignedHeapType => {
                    let index = *types.get(reference.index as usize).context("invalid element type index")?;
                    if reference.kind == Operand::SignedHeapType {
                        bald_binary_write::write_sleb128(out, i64::from(index));
                    } else {
                        uint(out, index);
                    }
                }
            }
            copied = reference.end;
        }
        out.extend_from_slice(&decoded.bytes[copied..]);
        Ok(())
    }
}

pub struct Element<T = BoundExpression> {
    pub ty: u32,
    pub values: Vec<T>,
}

impl Element<Expression> {
    pub fn bind(self, symbols: &hashbrown::HashMap<(u8, u32), u32>, type_count: usize) -> Result<Element> {
        bald_wasm_value_types::validate_value(self.ty, type_count)?;
        let values = self
            .values
            .into_iter()
            .map(|value| value.bind(symbols, type_count).map_err(|(_, error)| error))
            .collect::<Result<Vec<_>>>()?;
        Ok(Element { ty: self.ty, values })
    }
}

impl Element {
    pub fn write(&self, out: &mut Vec<u8>, types: &[u32], mut symbol: impl FnMut(u32) -> Result<u32>) -> Result<()> {
        // Keep the compact LLVM-readable function-index encoding. Inspect the
        // recorded operands instead of reparsing each expression or allocating
        // an intermediate vector of all function indices.
        if self.ty == 0x70 && self.values.iter().all(|value| value.function_symbol().is_some()) {
            out.extend([1, 0]);
            uint(out, self.values.len().try_into()?);
            for value in &self.values {
                uint(out, symbol(value.function_symbol().expect("checked above"))?);
            }
            return Ok(());
        }
        out.push(5);
        bald_wasm_value_types::write_value(out, bald_wasm_value_types::remap_value(self.ty, types)?);
        uint(out, self.values.len().try_into()?);
        for value in &self.values {
            value.write(out, types, &mut symbol)?;
        }
        Ok(())
    }
}

#[cfg(kani)]
mod proofs;
