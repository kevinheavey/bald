use super::{CHILD, Calls, Gap, Names, Route};
use crate::reports::digest_bytes;
use anyhow::{Context, Result, ensure};
use serde_json::{Value, json};
use std::{fs, path::Path};
use syn::{Expr, spanned::Spanned};

// Preserve the two source sums, using the already measured slice length.
fn counted(code: &str, expr: &Expr) -> Result<String> {
    let Expr::Binary(b) = expr else { anyhow::bail!("missing byte offset") };
    let from = expr.span().byte_range();
    let count = b.right.span().byte_range();
    ensure!(from.start < count.start && from.end == count.end, "unexpected byte count span");
    Ok(format!("{}__bald_gap_count", &code[from.start..count.start]))
}

impl Calls<'_> {
    pub(super) fn kernel(&self, code: &str, n: &Names, verified: bool) -> Result<String> {
        let Names { index, src, length, ptr } = n;
        let Expr::MethodCall(dest) = &self.first.args[1] else { anyhow::bail!("missing destination cursor") };
        let tail = counted(code, &dest.args[0])?;
        let grown = counted(code, &self.resize.args[0])?;
        let literal = |expr: &Expr| &code[expr.span().byte_range()];
        let shift = format!(
            "{}(__bald_gap_begin, __bald_gap_tail, {});",
            literal(&self.first.func),
            literal(&self.first.args[2])
        );
        // copy_to_raw implements exactly one copy_nonoverlapping from
        // the whole borrowed slice. Its stock contract exposes the read
        // permission which as_ptr by itself would lose.
        let (dialect, contract, failure, base, add, fill) = if verified {
            (
                "#![dialect(Rattle)]\nuse ::rt_byte_operations::{addr,with_addr,heap_overflow};\n",
                format!(
                    "requires {{ {index} ≤ length __bald_gap_vec }}\n\
                      requires {{ __bald_gap_count ≡ length {src}.now }}\n\
                      ensures {{ result ≡ take {index} __bald_gap_vec ++ ({src}.now ++ drop {index} __bald_gap_vec) }}\n"
                ),
                "heap_overflow()",
                "addr(__bald_gap_raw)",
                "with_addr(__bald_gap_raw, ",
                format!("::rt_byte_operations::copy_to_raw({src}, __bald_gap_begin);"),
            )
        } else {
            (
                "",
                String::new(),
                "::std::process::abort()",
                "__bald_gap_raw.addr()",
                "__bald_gap_raw.with_addr(",
                format!(
                    "{}({}, __bald_gap_begin, {});",
                    literal(&self.second.func),
                    literal(&self.second.args[0]),
                    literal(&self.second.args[2])
                ),
            )
        };
        // Moving the vector into and out of its parts never frees it. The
        // check is unreachable after a successful reserve in Rust. Rattle's
        // abstract Vec model does not expose the capacity after reserve.
        Ok(format!(
            "{dialect}use ::std::vec::Vec;\nuse super::{ptr};\n\
             #[inline(always)]\n\
             pub unsafe fn grow(__bald_gap_vec: Vec<u8>, {index}: usize, {src}: &[u8], __bald_gap_count: usize) -> Vec<u8>\n\
             {contract}{{\n    unsafe {{\n        \
             let (__bald_gap_ptr, {length}, __bald_gap_capacity) = __bald_gap_vec.into_parts();\n        \
             if __bald_gap_capacity - {length} < __bald_gap_count {{ {failure}; }}\n        \
             let __bald_gap_raw = __bald_gap_ptr.as_ptr();\n        \
             let __bald_gap_base = {base};\n        \
             let __bald_gap_begin = {add}__bald_gap_base + {index});\n        \
             let __bald_gap_tail = {add}__bald_gap_base + ({tail}));\n        \
             {shift}\n        {fill}\n        \
             Vec::from_parts(__bald_gap_ptr, {grown}, __bald_gap_capacity)\n    }}\n}}\n"
        ))
    }
}

impl Gap {
    pub fn clause(&self) -> String {
        let i = &self.index;
        format!(
            "ensures {{ (added : List ℕ) × (rattle_bytes self.new ≡ take {i} (rattle_bytes self.old) ++ (added ++ drop {i} (rattle_bytes self.old))) }}"
        )
    }

    pub fn caller(&self, code: &str) -> Result<String> {
        ensure!(code.matches(&self.old).count() == 1, "missing or ambiguous insertion");
        let new = format!("{}\nmod {CHILD};\n", code.replacen(&self.old, &self.call, 1));
        syn::parse_file(&new)?;
        Ok(new)
    }

    pub fn stage(&self, src: &Path, route: &Route, contracts: bool) -> Result<Value> {
        let parent = src.join(&route.vector);
        let directory = parent.with_extension("");
        let module = directory.file_name().and_then(|n| n.to_str()).context("missing vector module")?;
        ensure!(
            !matches!(module, "lib" | "mod")
                && parent.extension().is_some_and(|s| s == "rs")
                && !parent.is_symlink()
                && parent.canonicalize()?.starts_with(src.canonicalize()?)
                && !directory.is_symlink(),
            "nonstandard vector module"
        );
        fs::create_dir_all(&directory)?;
        let child = directory.join(CHILD);
        ensure!(
            directory.canonicalize()?.starts_with(src.canonicalize()?)
                && !child.try_exists()?
                && !child.with_extension("rt").try_exists()?
                && !child.with_extension("rs").try_exists()?,
            "conflicting insertion module"
        );
        if contracts {
            fs::write(child.with_extension("rt"), &self.verified)?;
        } else {
            fs::write(child.with_extension("rs"), &self.rust)?;
        }
        Ok(json!({"method":self.method, "kernel":CHILD,
            "projected":digest_bytes(self.rust.as_bytes()),"annotated":digest_bytes(self.verified.as_bytes()),
            "verification":"One AsRef borrow before the guard and reserve. The kernel contract inserts exactly that slice. The generic trait contract preserves the prefix and suffix.",
            "limit":"The stock reserve postcondition hides capacity. Insufficient room after reserve is an explicit allocation failure. Partial correctness only. Check the proof verdict separately."}))
    }

    pub fn publish(&self, proofs: &Path, route: &Route, id: &str) -> Result<()> {
        let module = route.vectors.strip_suffix(&route.vec_trait).context("missing vector module")?;
        let member = format!("{}-{}", route.vectors, self.method);
        let helper = format!("{module}{CHILD}-grow");
        let answer = format!("pub from Rattle.core.specs.Lemmas.Auto use auto as {member}-default_tactic\n");
        let main = include_str!("ByteGap.antt").replace("@crate@", id).replace("@grow@", &helper);
        for (name, body) in [
            ("ByteGap", main),
            ("GapParts", include_str!("GapParts.antt").to_owned()),
            ("GapRuns", include_str!("GapRuns.antt").to_owned()),
            (
                "GapCall",
                format!(
                    "from RattleGenerated.Prelude use ThisTarget\nmod GapCall ⦃this_target : ThisTarget⦄ where\n{answer}"
                ),
            ),
        ] {
            let path = proofs.join(format!("{name}.antt"));
            ensure!(!path.try_exists()?, "insertion proof collision");
            fs::write(path, body)?;
        }
        Ok(())
    }
}
