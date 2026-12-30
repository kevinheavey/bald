#![forbid(unsafe_code)]
mod bodies;

use anyhow::{Context, Result, ensure};
use bald_wasm_binary::Ref;
use bald_wasm_binary::binary::{blob, section, uint, uint_len};
use bald_wasm_compress::compress::locations::Locations;
use std::ops::Range;

use bodies::{Bodies, code_bodies};

pub struct Input<'ctx, 'a> {
    pub code_offset: u32,
    pub function_count: u32,
    pub functions: &'ctx [(usize, usize)],
    pub code_offsets: &'ctx Locations,
    pub passive_ids: &'ctx hashbrown::HashMap<(usize, usize), u32>,
    pub element_ids: &'ctx hashbrown::HashMap<(usize, usize), u32>,
    pub pool: Option<&'ctx rayon::ThreadPool>,
    pub passive_data: &'ctx Vec<(usize, usize)>,
    pub patcher: &'ctx bald_wasm_patch::Patcher<'ctx, 'a>,
    pub code_prefix: &'ctx [u8],
    pub code_middle: &'ctx [u8],
    pub signature_prefix: usize,
    pub code_tail: &'ctx [u8],
    /// Fields have the shortest numbers, so bodies were written before.
    pub compressed: bool,
    pub compressed_bodies: &'ctx [Vec<u8>],
    pub output_data_count: u32,
    pub output_segments: &'ctx [bald_wasm_segments::segments::Output<'ctx>],
}

/// The bodies of the inputs' functions.
struct Native<'ctx, 'a> {
    patcher: &'ctx bald_wasm_patch::Patcher<'ctx, 'a>,
    code_offsets: &'ctx Locations,
    passive_ids: &'ctx hashbrown::HashMap<(usize, usize), u32>,
    element_ids: &'ctx hashbrown::HashMap<(usize, usize), u32>,
    /// Objects whose functions get room to grow in later links. Padding is an
    /// object property. Scanning all its bodies for each emitted function
    /// makes large code-only objects quadratic.
    padded: Vec<bool>,
    /// Where the section's contents begin in the output.
    base: usize,
}
impl Bodies for Native<'_, '_> {
    fn range(&self, (oi, ci): Ref) -> Result<Range<usize>> {
        let location = self.code_offsets.get((oi, ci)).context("missing code layout")?;
        let size = self.patcher.code(oi, ci).size();
        let start = self.base + location.start as usize;
        let end = if self.padded.get(oi) == Some(&true) {
            start + usize::try_from(bald_wasm_incr_fingerprint::slot(size as u64))?
        } else {
            self.base + usize::try_from(location.address(size as i64)?)?
        };
        Ok(start..end)
    }
    fn write(&self, (oi, ci): Ref, output: &mut [u8]) -> Result<()> {
        if self.names_segments((oi, ci)) {
            return self.rewrite((oi, ci), output);
        }
        let source = self.patcher.code(oi, ci);
        let size = source.size();
        ensure!(output.len() >= size, "code size changed after layout");
        source.write(self.code_offsets, &mut output[..size])?;
        if output.len() > size {
            ensure!(output[..size].last() == Some(&0x0b), "function body does not end");
            bald_wasm_incr_fingerprint::fill_slot(output, size);
        }
        Ok(())
    }
}
impl Native<'_, '_> {
    /// Whether instructions of a body name data or element segments.
    fn names_segments(&self, (oi, ci): Ref) -> bool {
        let object = &self.patcher.inputs.objects()[oi];
        object.code_data_refs.get(ci).is_some_and(|refs| !refs.is_empty())
            || object.code_element_refs.get(ci).is_some_and(|refs| !refs.is_empty())
    }
    /// Rewriting segment or element indices may change their LEB widths, so
    /// these bodies cannot be patched in place.
    fn rewrite(&self, (oi, ci): Ref, output: &mut [u8]) -> Result<()> {
        let bytes = self.patcher.code(oi, ci).patch(self.code_offsets)?;
        let (bytes, _) = bald_wasm_segments::segments::rewrite_code::<false>(
            &self.patcher.inputs.objects()[oi],
            ci,
            &bytes,
            |di| self.passive_ids[&(oi, di)],
            |ei| self.element_ids[&(oi, ei)],
        )?;
        ensure!(output.len() == bytes.len(), "rewritten code size changed after layout");
        output.copy_from_slice(&bytes);
        Ok(())
    }
}

/// The bodies of `functions` with the shortest number in each field, and where they start in the section's contents, not counting the
/// linker's own bodies.
pub fn compress(
    patcher: &bald_wasm_patch::Patcher<'_, '_>,
    functions: &[Ref],
    function_count: u32,
    passive_ids: &hashbrown::HashMap<(usize, usize), u32>,
    element_ids: &hashbrown::HashMap<(usize, usize), u32>,
    code_offsets: &Locations,
) -> Result<(Vec<Vec<u8>>, Locations)> {
    let objects = patcher.inputs.objects();
    let mut bodies = Vec::new();
    let mut position = uint_len(function_count) as u32;
    let mut locations = Locations::new(objects.iter().map(|object| object.code.len()));
    for &(oi, ci) in functions {
        let source = patcher.code(oi, ci);
        let chunk = source.chunk();
        ensure!(
            !objects[oi].relocs(chunk).iter().any(|r| matches!(r.kind, 8 | 22)),
            "function-offset relocation in compressed code is unsupported"
        );
        let patched = source.patch(code_offsets)?;
        let (bytes, mut location) = bald_wasm_segments::segments::rewrite_code::<true>(
            &objects[oi],
            ci,
            &patched,
            |di| passive_ids[&(oi, di)],
            |ei| element_ids[&(oi, ei)],
        )?;
        let size = u32::try_from(bytes.len())?;
        position = position.checked_add(uint_len(size) as u32).context("code section overflow")?;
        location.start = position;
        locations.insert((oi, ci), location);
        position = position.checked_add(size).context("code section overflow")?;
        bodies.push(bytes.into_owned());
    }
    Ok((bodies, locations))
}

/// Append the code section. `p` is a buffer to build it in.
pub fn emit(par: &bald_par::Par, input: &Input<'_, '_>, output: &mut Vec<u8>, p: &mut Vec<u8>) -> Result<()> {
    p.clear();
    // As in wasm-ld, a module without functions has no code section.
    if input.function_count == 0 {
        return Ok(());
    }
    if let Some(size) = direct_size(input) {
        // Only a capacity hint: on failure, ordinary growth reports errors.
        if let Some(additional) = room(input, output.len(), output.capacity(), size) {
            let _ = output.try_reserve(additional);
        }
        output.push(10);
        uint(output, size);
        let base = output.len();
        contents(par, input, output, base)
    } else {
        contents(par, input, p, 0)?;
        section(output, 10, p);
        Ok(())
    }
}

/// The size of a large section, which is written in place.
fn direct_size(input: &Input<'_, '_>) -> Option<u32> {
    if input.compressed || input.code_offset < 128 * 1024 {
        return None;
    }
    let size = (input.code_offset as usize).checked_add(input.code_tail.len())?;
    u32::try_from(size).ok()
}

/// Data and names normally trigger Vec's next geometric growth after CODE.
/// Reserve that same capacity before filling the code bytes, so the later
/// append need not copy the complete native section again.
fn room(input: &Input<'_, '_>, len: usize, capacity: usize, size: u32) -> Option<usize> {
    let opts = input.patcher.opts;
    if (input.output_data_count == 0 && !opts.keep_metadata("name")) || (opts.pic() && !opts.shared_memory()) {
        return None;
    }
    let end = len.checked_add(1)?.checked_add(uint_len(size))?.checked_add(size as usize)?;
    if end <= capacity {
        return None;
    }
    let objects = input.patcher.inputs.objects();
    let data_bytes = (input.passive_data.iter())
        .map(|&(oi, di)| objects[oi].data[di].bytes.len())
        .chain(input.output_segments.iter().filter(|s| s.runtime.index.is_some()).map(|s| s.bytes.len()))
        .try_fold(0usize, |total, bytes| total.checked_add(bytes))?;
    let data_bound = data_bytes.checked_add((input.output_data_count as usize).checked_mul(24)?)?.checked_add(16)?;
    if data_bound > end {
        return None;
    }
    end.checked_mul(2)?.checked_sub(len)
}

/// Append the section's contents, which begin at `base`.
fn contents(par: &bald_par::Par, input: &Input<'_, '_>, output: &mut Vec<u8>, base: usize) -> Result<()> {
    uint(output, input.function_count);
    output.extend_from_slice(input.code_prefix);
    if input.compressed {
        let (signatures, rest) = input.compressed_bodies.split_at(input.signature_prefix);
        blobs(output, signatures);
        output.extend_from_slice(input.code_middle);
        blobs(output, rest);
    } else {
        native(par, input, output, base)?;
    }
    output.extend_from_slice(input.code_tail);
    Ok(())
}

fn blobs(output: &mut Vec<u8>, bodies: &[Vec<u8>]) {
    for bytes in bodies {
        blob(output, bytes);
    }
}

/// Append the bodies of the inputs, with the linker's traps between them.
fn native(par: &bald_par::Par, input: &Input<'_, '_>, output: &mut Vec<u8>, base: usize) -> Result<()> {
    let bodies = Native {
        patcher: input.patcher,
        code_offsets: input.code_offsets,
        passive_ids: input.passive_ids,
        element_ids: input.element_ids,
        padded: padding(input.patcher),
        base,
    };
    let (signatures, rest) = input.functions.split_at(input.signature_prefix);
    let end = match signatures.last() {
        Some(&last) => bodies.range(last)?.end,
        None => output.len(),
    };
    code_bodies(par, output, signatures, end, &bodies, input.pool)?;
    output.extend_from_slice(input.code_middle);
    code_bodies(par, output, rest, base + input.code_offset as usize, &bodies, input.pool)
}

/// For each object, whether its functions get room to grow. Without
/// incremental linking there are none.
fn padding(patcher: &bald_wasm_patch::Patcher<'_, '_>) -> Vec<bool> {
    if patcher.opts.incremental {
        patcher.inputs.objects().iter().map(|object| bald_wasm_incr_fingerprint::padded(object, true)).collect()
    } else {
        Vec::new()
    }
}
