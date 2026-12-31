//! Compare compiler-assigned allocation labels in qualified MIR. The
//! mapping must be one-to-one, including every known reference, without
//! changing contents, code, reference types, provenance or static names.
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn local(text: &str) -> bool {
    text.strip_prefix('_').is_some_and(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
}

// A reference in a TestDesc dump has an offset and eight adjacent
// bytes. The digits after "alloc" are the only permitted difference.
fn relocation(prefix: &str, suffix: &str) -> Option<()> {
    let (offset, cells) = match prefix.trim_start().strip_prefix("0x") {
        Some(row) => {
            let (at, cells) = row.split_once(" │ ")?;
            if at.is_empty() || !at.bytes().all(|b| b.is_ascii_hexdigit()) {
                return None;
            }
            (true, cells)
        }
        None => (false, prefix.trim_start()),
    };
    let (left, start) = cells.split_once('╾')?;
    let (end, right) = suffix.strip_prefix("<imm>").unwrap_or(suffix).split_once('╼')?;
    if !start.chars().chain(end.chars()).all(|c| c == '─') {
        return None;
    }
    let (right, display) = right.split_once(" │ ")?;
    let check =
        |s: &str| s.split_whitespace().all(|b| b == "__" || (b.len() == 2 && b.bytes().all(|c| c.is_ascii_hexdigit())));
    let n = left.split_whitespace().count();
    let m = right.split_whitespace().count();
    let count = if offset { 8 } else { 0 };
    if !check(left) || !check(right) || !matches!(n, 0 | 8) || n + m != count || display.chars().count() != count + 8 {
        return None;
    }
    display.chars().skip(n).take(8).eq("╾──────╼".chars()).then_some(())
}

fn allocation(line: &str) -> Option<(&str, &str, &str)> {
    // A slice literal (for example a C string) prints "alloc_id"
    // before its label. Do not skip arbitrary preceding occurrences
    // of "alloc" in strings, identifiers or instruction operands.
    let slice = line.split_once(" = const Slice { alloc_id: alloc").filter(|(lhs, _)| local(lhs.trim_start()));
    let (prefix, rest) = if let Some((_, rest)) = slice {
        (&line[..line.len() - rest.len() - "alloc".len()], rest)
    } else {
        line.split_once("alloc")?
    };
    let label = &rest[..rest.bytes().take_while(u8::is_ascii_digit).count()];
    if label.is_empty() {
        return None;
    }
    let suffix = &rest[label.len()..];
    if slice.is_some() {
        let (length, ty) = suffix.strip_prefix(", meta: ")?.split_once(" }: &")?;
        let ty = ty.strip_suffix(';')?;
        return (!length.is_empty()
            && length.bytes().all(|b| b.is_ascii_digit())
            && !ty.is_empty()
            && !ty.contains(['"', ';']))
        .then_some((prefix, label, suffix));
    }
    let header = prefix.is_empty() && [" (size: ", " (static: ", " (fn: "].iter().any(|s| suffix.starts_with(s));
    let reference = prefix.trim_start().strip_suffix(" = const {").is_some_and(local) && suffix.starts_with(": ");
    (header || reference || relocation(prefix, suffix).is_some()).then_some((prefix, label, suffix))
}

// A new MIR syntax could mention an allocation on a line that otherwise
// compares byte for byte. Pin unknown references to the same identity.
fn labels(text: &str) -> impl Iterator<Item = &str> {
    text.match_indices("alloc").filter_map(|(at, _)| {
        let rest = &text[at + "alloc".len()..];
        let n = rest.bytes().take_while(u8::is_ascii_digit).count();
        (n > 0).then_some(&rest[..n])
    })
}

#[derive(Default)]
pub(crate) struct Labels<'a> {
    forward: BTreeMap<&'a str, &'a str>,
    reverse: BTreeMap<&'a str, &'a str>,
    defined: BTreeSet<&'a str>,
    pinned: BTreeSet<&'a str>,
}

impl<'a> Labels<'a> {
    /// Returns true when this is a complete checked allocation row.
    /// The caller must compare every other line, including non-data MIR.
    pub(crate) fn row(&mut self, index: usize, prior: &'a str, next: &'a str) -> Result<bool> {
        if let Some((prefix, a, suffix)) = allocation(prior) {
            let (head, b, tail) = allocation(next).context("lost MIR allocation")?;
            self.pinned.extend(labels(suffix));
            ensure!(
                prefix == head
                    && suffix == tail
                    && *self.forward.entry(a).or_insert(b) == b
                    && *self.reverse.entry(b).or_insert(a) == a,
                "changed allocation, reference or relocation at line {}",
                index + 1
            );
            if prefix.is_empty() {
                self.defined.insert(a);
            }
            return Ok(true);
        }
        self.pinned.extend(labels(prior));
        self.pinned.extend(labels(next));
        Ok(false)
    }

    pub(crate) fn finish(self) -> Result<usize> {
        ensure!(self.forward.keys().all(|k| self.defined.contains(k)), "dangling MIR allocation");
        ensure!(
            self.forward.iter().all(|(a, b)| a == b || (!self.pinned.contains(a) && !self.pinned.contains(b))),
            "unrecognized use of a renumbered MIR allocation"
        );
        Ok(self.forward.iter().filter(|(a, b)| a != b).count())
    }
}

pub(crate) fn compare(before: &str, after: &str) -> Result<usize> {
    if before == after {
        return Ok(0);
    }
    ensure!(before.ends_with('\n') == after.ends_with('\n'), "truncated MIR");
    let mut labels = Labels::default();
    let mut rows = after.split_terminator('\n');
    for (i, old) in before.split_terminator('\n').enumerate() {
        let new = rows.next().context("missing MIR line")?;
        ensure!(labels.row(i, old, new)? || old == new, "changed MIR at line {}", i + 1);
    }
    ensure!(rows.next().is_none(), "extra MIR line");
    labels.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slice_metadata_and_targets_are_observable() -> Result<()> {
        let original = "        _7 = const Slice { alloc_id: alloc41, meta: 2 }: &core::ffi::c_str::CStr;\n\
            alloc41 (size: 2, align: 1) {\n    43 00\n}\n\
            alloc44 (size: 2, align: 1) {\n    58 00\n}\n";
        let renamed = original.replace("alloc41", "alloc37").replace("alloc44", "alloc40");
        assert_eq!(compare(original, &renamed)?, 2);
        for changed in [
            renamed.replace("meta: 2", "meta: 1"),
            renamed.replace("alloc37,", "alloc40,"),
            renamed.replace("43 00", "43 01"),
            renamed.replace("CStr", "str"),
            renamed.replace("_7", "_8"),
            renamed.replace("alloc_id", "alloc"),
        ] {
            assert!(compare(original, &changed).is_err(), "{changed}");
        }
        for wrong in [
            original.replace("_7 =", "_7 = const \"_7 ="),
            original.replace("meta: 2", "meta: foo"),
            original.replace("alloc_id:", "other:"),
            original.replace("const Slice", "const Foo"),
        ] {
            assert!(compare(&wrong, &wrong.replace("alloc41", "alloc37")).is_err());
        }
        Ok(())
    }

    #[test]
    fn labels_cannot_hide_a_change_in_binding_inputs() -> Result<()> {
        let line = "    _3 = const {alloc26: &u8};\n\
            alloc26 (static: READY, size: 1, align: 1) {\n    00\n}\n\
            alloc27 (size: 1, align: 1) {\n    07\n}\n";
        let moved = line.replace("alloc26", "alloc25").replace("alloc27", "alloc26");
        assert_eq!(compare(line, &moved)?, 2);
        assert_eq!(compare(line, line)?, 0);
        for wrong in [
            moved.replace("alloc25:", "alloc26:"),
            moved.replace("alloc26", "alloc25"),
            moved.replace("READY", "OTHER"),
            moved.replace("00", "01"),
            moved.replace("u8", "i8"),
            moved.replace("align: 1", "align: 2"),
            moved.replace("07\n", "07\r\n"),
            moved.trim_end().to_owned(),
        ] {
            assert!(compare(line, &wrong).is_err(), "{wrong}");
        }
        for extra in ["    _2 = const \"alloc25\";", "    _2 = const \"alloc26\";", "other(alloc27)"] {
            assert!(compare(&format!("{line}{extra}"), &format!("{moved}{extra}")).is_err());
        }
        assert!(compare("    _1 = const {alloc1: &u8};", "    _1 = const {alloc2: &u8};").is_err());
        assert!(
            compare("    _1 = move _2 as *mut () (FnPtrToPtr);", "    _1 = move _2 as *mut () (Transmute);").is_err()
        );
        Ok(())
    }
}
