//! Calls emitted by the linker have no input relocations to replay.
use bald_wasm_binary::binary::uint;
use bald_wasm_replace_check::indices::BodyIndex;
use bald_wasm_replace_image::{Image, append::padded, edit::Writes};
use bald_wasm_replace_state::State;
use bald_wasm_room::uleb;
use hashbrown::HashMap;

/// Rewrite the constructors and command wrappers that call a moved body.
/// A wrapper also takes the new function's type in the function section.
pub fn patch(
    image: &Image<'_>,
    bytes: &[u8],
    state: &State,
    moved: &HashMap<u32, u32>,
    writes: &mut Writes,
    signature: impl Fn(u32) -> Result<(u32, usize, usize), String>,
) -> Result<HashMap<usize, u32>, String> {
    let mut types = HashMap::new();
    if moved.is_empty() {
        return Ok(types);
    }
    // The constructor dispatcher, when present, is first after the imports.
    // Ordinary input functions, even exported ones, have their own relocations.
    let input: hashbrown::HashSet<_> = state.objects.iter().flat_map(|o| o.functions.iter().map(|f| f.body)).collect();
    let imports = image.import_count;
    for index in std::iter::once(imports).chain(image.exports.iter().copied().filter(|&i| i > imports)) {
        let body = index - imports;
        if input.contains(&body) {
            continue;
        }
        let Some((at, len)) = image.body(BodyIndex(body)) else { continue };
        let old = &bytes[at..at + len];
        if old.first() != Some(&0) {
            continue;
        }
        let mut out = vec![0];
        let mut p = 1;
        let mut changed = false;
        // A wrapper forwards its parameters with local.get. A dispatcher
        // drops each constructor result before calling the next one.
        while let Some(0x10 | 0x20) = old.get(p) {
            let start = p;
            while old.get(p) == Some(&0x20) {
                p += 1;
                uleb(old, &mut p).ok_or("invalid wrapper parameter")?;
            }
            if old.get(p) != Some(&0x10) {
                break;
            }
            p += 1;
            let callee =
                u32::try_from(uleb(old, &mut p).ok_or("invalid synthetic call")?).map_err(|_| "invalid callee")?;
            while old.get(p) == Some(&0x1a) {
                p += 1;
            }
            if let Some(&target) = moved.get(&callee) {
                let (ty, params, results) = signature(target)?;
                if body != 0 {
                    types.insert(body as usize, ty);
                    for param in 0..params {
                        out.push(0x20);
                        uint(&mut out, param as u32);
                    }
                } else if params != 0 {
                    return Err("a constructor takes arguments".into());
                }
                out.push(0x10);
                uint(&mut out, imports + target);
                if body == 0 {
                    out.extend(std::iter::repeat_n(0x1a, results));
                }
                changed = true;
            } else {
                out.extend_from_slice(&old[start..p]);
            }
        }
        if changed {
            while old.get(p) == Some(&1) {
                p += 1;
            }
            if old.get(p..) != Some(&[0x0b][..]) {
                return Err("unknown generated caller".into());
            }
            out.push(0x0b);
            writes.push((at as u64, padded(&out, len).ok_or("generated caller outgrew its slot")?));
        }
    }
    Ok(types)
}
