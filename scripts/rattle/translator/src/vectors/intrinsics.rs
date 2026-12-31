//! A single set of register operations and memory contracts for both widths.
//! Compile the same signatures against core, including the pointer mutability,
//! return types and (unsafe) target-feature function pointer coercions.
use super::*;

pub(super) struct Intrinsics {
    pub signatures: BTreeMap<String, String>,
    pub limits: BTreeMap<String, u8>,
    registers: String,
    memory: String,
    proofs: String,
}

fn both(template: &str) -> String {
    [(128, "_mm", "Word"), (256, "_mm256", "Wide")]
        .into_iter()
        .map(|(bits, prefix, name)| {
            let dwords = bits / 32;
            // shuffle indexes the first whole vector then the second.
            // Skipping past a 16-byte boundary on the wide path must
            // also skip the other half of that operand.
            let slides = (0..bits / 8)
                .map(|i| {
                    if bits == 128 {
                        format!("skip + {i},")
                    } else {
                        format!("skip + {i} + ((skip + {}) & 16),", i % 16)
                    }
                })
                .collect::<Vec<_>>()
                .join("\n        ");
            let mask = (0..dwords)
                .map(|i| {
                    let offset = if i < 4 { "" } else { "4 + " };
                    let shift = 2 * (i % 4);
                    format!("{offset}((IMM8 as usize >> {shift}) & 3),")
                })
                .collect::<Vec<_>>()
                .join("\n        ");
            template
                .replace("@bits@", &bits.to_string())
                .replace("@bytes@", &(bits / 8).to_string())
                .replace("@lanes@", &(bits / 64).to_string())
                .replace("@words@", &(bits / 16).to_string())
                .replace("@log@", if bits == 128 { "4" } else { "5" })
                .replace("@lookup@", if bits == 128 { "swizzle_dyn" } else { "swizzle_dyn_within::<16>" })
                .replace("@slides@", &slides)
                .replace("@dwords@", &dwords.to_string())
                .replace("@mask@", &mask)
                .replace("@prefix@", prefix)
                .replace("@type@", name)
        })
        .collect::<Vec<_>>()
        .join("\n")
}

impl Intrinsics {
    pub fn new(types: &Types) -> Result<Self> {
        for (name, count) in [("__m128i", 2), ("__m256i", 4)] {
            let value = types.get(name).context("missing core register type")?;
            ensure!(value.lane == "i64" && value.count == count, "unexpected core register layout for {name}");
        }
        let registers = [
            both(include_str!("registers.rt.in")),
            both(include_str!("byte_ops.rt.in")),
            both(include_str!("words.rt.in")),
            include_str!("wide.rt.in").into(),
        ]
        .join("\n");
        let memory = both(include_str!("access.rt.in"));
        let proofs = format!("{}{}", include_str!("preamble.antt"), both(include_str!("access.antt.in")));
        // The fixed templates put the declaration on one line. The same
        // parameter names are legal in a Rust fn pointer type. Never derive
        // a signature by parsing text from a translated crate.
        let mut signatures = BTreeMap::new();
        let mut limits = BTreeMap::new();
        for line in registers.lines().chain(memory.lines()) {
            let Some(decl) = line.strip_prefix("pub unsafe fn ") else { continue };
            let (name, tail) = decl.trim_end_matches(" {").split_once('(').context("invalid SIMD declaration")?;
            let name = if let Some((base, bits)) = name.split_once("<const IMM") {
                let width = bits.strip_suffix(": i32>").context("invalid SIMD control")?.parse::<u8>()?;
                ensure!(matches!(width, 2 | 4 | 5 | 8), "unexpected SIMD control width");
                limits.insert(base.to_owned(), u8::MAX >> (8 - width));
                base
            } else {
                name
            };
            ensure!(syn::parse_str::<syn::Ident>(name).is_ok(), "unknown SIMD signature {name}");
            ensure!(signatures.insert(name.to_owned(), format!("unsafe fn({tail}")).is_none(), "duplicate operation");
        }
        ensure!(signatures.len() == 57 && limits.len() == 17, "incomplete SIMD facade");
        Ok(Self { signatures, limits, registers, memory, proofs })
    }

    pub fn facade(&self, source: &mut String) {
        for (name, ty) in &self.signatures {
            source.push_str(&format!("    pub use ::core::arch::x86_64::{name};\n"));
            if let Some(&last) = self.limits.get(name) {
                for value in [0, last] {
                    source.push_str(&format!("    const _: {ty} = {name}::<{value}i32>;\n"));
                }
            } else {
                source.push_str(&format!("    const _: {ty} = {name};\n"));
            }
        }
    }

    pub fn native(&self, source: &mut String) {
        source.push_str("    pub use super::access::*;\n");
        source.push_str(
            "    use core::simd::{ToBytes, i8x16, i8x32, u8x16, u8x32, u16x8, u16x16, i64x2, i64x4, u64x2, u64x4, u32x4, u32x8,\n        cmp::{SimdPartialEq, SimdPartialOrd}};\n\n",
        );
        for line in self.registers.lines() {
            if !line.is_empty() {
                source.push_str("    ");
                source.push_str(line);
            }
            source.push('\n');
        }
    }

    pub fn publish(&self, root: &Path, lib: &str) -> Result<String> {
        crate::support::publish_files(
            root,
            NAME,
            &[
                ("src/lib.rt", lib),
                ("src/access.rt", &self.memory),
                ("specs/Lib.antt", include_str!("specs.antt")),
                ("proofs/Lib.antt", &self.proofs),
            ],
        )
    }
}
