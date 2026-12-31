//! Compare the two complete, qualified rustc MIR listings. Only the
//! resolved method names, their owning headers and the end of compiler-
//! identified operand storage may differ.
use super::*;

fn local(s: &str) -> bool {
    s.strip_prefix('_').is_some_and(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()))
}

fn call<'a>(s: &'a str, name: &str) -> Option<(&'a str, &'a str)> {
    let (dst, op) = s.strip_prefix("        ")?.split_once(" = ")?;
    let args = op.strip_prefix(name)?.strip_prefix('(')?;
    (local(dst) && args.contains(") -> ")).then_some((dst, args))
}

fn method(a: &str, b: &str, old: &Scan, new: &Scan) -> bool {
    old.callees
        .iter()
        .any(|(target, path)| call(a, path).is_some_and(|args| Some(args) == call(b, &new.callees[target])))
}

fn header(a: &str, b: &str, old: &Scan) -> bool {
    old.hashes.iter().any(|((_, op), id)| {
        let Some((prefix, tail)) = a.split_once(&format!(" {id}>::{op}(")) else { return false };
        prefix.starts_with("fn ")
            && prefix.contains("<impl at ")
            && !prefix.contains(['"', '(', '='])
            && b == format!("{prefix} {id}>::{PREFIX}{op}({tail}")
    })
}

// A method call can shorten the lifetime of a consumed temporary.
// Require the compiler to identify the same storage on both sides.
// Keep StorageLive and all actual operations, including cleanup.
type Listing<'a> = (Vec<(usize, &'a str)>, BTreeMap<Operand, usize>);
fn instructions<'a>(scan: &'a Scan, other: &Scan) -> Result<Listing<'a>> {
    let mut markers = BTreeMap::new();
    for (operand, &at) in &scan.dead {
        if other.dead.contains_key(operand) {
            ensure!(markers.insert(at, operand).is_none(), "ambiguous slice storage");
        }
    }
    let mut code = Vec::new();
    let mut positions = BTreeMap::new();
    let mut start = None;
    for (i, line) in scan.mir.lines().enumerate() {
        if line.starts_with("fn ") {
            start = Some(i)
        } else if line == "}" {
            start = None
        }
        if let Some(operand) = markers.remove(&i) {
            let (body, slot, _, _, _) = operand;
            ensure!(
                start == Some(*body) && local(slot) && line == format!("        StorageDead({slot});"),
                "slice operand does not identify dead storage"
            );
            positions.insert(operand.clone(), code.len());
        } else {
            code.push((i, line));
        }
    }
    ensure!(markers.is_empty(), "missing slice operand storage");
    Ok((code, positions))
}

pub(super) fn compare(old: &Scan, new: &Scan) -> Result<Value> {
    ensure!(
        old.elements.keys().eq(new.elements.keys())
            && old.elements.keys().all(|k| old.hashes.get(k) == new.hashes.get(k)),
        "changed slice element implementation identities"
    );
    ensure!(
        old.calls.values().eq(new.calls.values()) && old.callees.keys().eq(new.callees.keys()),
        "slice receiver or borrow mode changed"
    );
    let (a, left) = instructions(old, new)?;
    let (b, right) = instructions(new, old)?;
    let mut shifted = Vec::new();
    for (slot, from) in &left {
        let to = &right[slot];
        if from != to {
            shifted.push(json!({"body":slot.0,"local":slot.1,"owner":slot.2,"op":slot.3,
                "role":(["receiver","selector","reborrow"][slot.4 as usize]),
                "from_line":old.dead[slot]+1,"to_line":new.dead[slot]+1}));
        }
    }
    let (mut methods, mut headers) = (0, 0);
    let mut element_arg = None;
    let mut renamed = 0;
    for (&(i, x), &(_, y)) in a.iter().zip(&b) {
        if x != y {
            if header(x, y, old) || element::header(x, y, old, new) {
                if old.elements.keys().any(|k| x.contains(&old.hashes[k])) || element::header(x, y, old, new) {
                    element_arg = Some(i + 1);
                }
                headers += 1;
            } else if element_arg == Some(i) && x == "    debug self => _1;" && y == "    debug __bald_row_slice => _1;"
            {
                // This is the receiver's source name. The type, place,
                // argument order and all operations must still match.
                renamed += 1;
            } else if method(x, y, old, new) {
                methods += 1;
            } else {
                bail!("slice output changed Rust MIR at line {}: {:?} -> {:?}", i + 1, x, y);
            }
        }
    }
    ensure!(
        a.len() == b.len() && headers == old.hashes.len() && renamed == old.elements.len(),
        "incomplete slice output MIR comparison"
    );
    Ok(json!({"impls":headers,"uses":old.calls.len(),"mir_calls":methods,"dead_operands":shifted,
        "mir_lines":a.len()+left.len()}))
}
