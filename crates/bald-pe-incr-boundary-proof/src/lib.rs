use bald_binary_read::endian::{ByteOrder, Le};
use bald_coff::CoffObject;
use bald_coff_types::{IMAGE_SCN_CNT_CODE, IMAGE_SCN_CNT_UNINITIALIZED_DATA, align_of_characteristics};
use bald_pe_comdat::Comdat;

#[derive(Clone, Copy)]
pub struct OwnerId(pub u32);
#[derive(Clone, Copy)]
pub struct OutputId(pub u32);
#[derive(Clone, Copy)]
pub struct BoundaryKey(pub u128);
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoundaryShape(pub u128);

pub fn output_key(OutputId(output): OutputId) -> BoundaryKey {
    BoundaryKey(twox_hash::XxHash3_128::oneshot_with_seed(0x5045_424f_554e_4453, &output.to_le_bytes()))
}
pub fn owner_key(OwnerId(owner): OwnerId, OutputId(output): OutputId) -> BoundaryKey {
    let mut bytes = [0; 8];
    Le::put_at::<u32>(&mut bytes, 0, owner);
    bytes[4..].copy_from_slice(&output.to_le_bytes());
    BoundaryKey(twox_hash::XxHash3_128::oneshot_with_seed(0x5045_424f_574e_4552, &bytes))
}
/// The maximum output alignment is a power of two. Changing a contribution
/// length by a multiple of it preserves every later alignment residue. Prove
/// both native and slotted lengths, because cold and hot owners differ.
/// Exact identities and zero/nonzero transitions also preserve adjacency.
/// `lookup` maps canonical output names; adjacent input subsections share it.
pub fn shape(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<Comdat<'_>>],
    output: OutputId,
    alignment: u32,
    lookup: impl Fn(&[u8]) -> Option<u32>,
) -> BoundaryShape {
    shape_selected(par, object, roles, output, alignment, lookup, |_| true)
}
/// Full-link placement can exclude live, unfolded contributions whose canonical
/// output differs. Discarded and folded contributions still need their raw
/// names, including their effect on same-name section numbering.
pub fn shape_selected(
    par: &bald_par::Par,
    object: &CoffObject<'_>,
    roles: &[Option<Comdat<'_>>],
    output: OutputId,
    alignment: u32,
    lookup: impl Fn(&[u8]) -> Option<u32>,
    include: impl Fn(usize) -> bool,
) -> BoundaryShape {
    let OutputId(output) = output;
    assert!(alignment.is_power_of_two());
    let mut bytes = Vec::new();
    let mut previous = None;
    // Every section's key at once: one at a time, each associative section's
    // scanned the sections before it, which for each of a Rust or MSVC
    // Debug object's tens of thousands took 1.6 s of the record after
    // ruff's dev link, delaying its next patch.
    let keys = std::cell::OnceCell::new();
    for (si, header) in object.sections.iter().enumerate() {
        if !include(si) {
            continue;
        }
        let name = object.section_name_at(si);
        let base = bald_pe_write_plan::canonical(name);
        let mapped = match previous {
            Some((old, mapped)) if old == base => mapped,
            _ => {
                let mapped = lookup(base);
                previous = Some((base, mapped));
                mapped
            }
        };
        if mapped != Some(output) {
            continue;
        }
        // Unrelated output contributions need neither an identity nor storage;
        // keys number discarded sections with the same input name too.
        if object.is_droppable_section(si) {
            continue;
        }
        let key = &keys.get_or_init(|| bald_pe_incr_model::keys::section_keys(par, object, roles))[si];
        bald_cache_codec::write_blob(&mut bytes, name);
        bald_cache_codec::write_blob(&mut bytes, key);
        bytes.extend_from_slice(&align_of_characteristics(header.characteristics).to_le_bytes());
        let flags = header.characteristics & (IMAGE_SCN_CNT_CODE | IMAGE_SCN_CNT_UNINITIALIZED_DATA);
        bytes.extend_from_slice(&flags.to_le_bytes());
        let size = if flags & IMAGE_SCN_CNT_UNINITIALIZED_DATA != 0 {
            header.size_of_raw_data.max(header.virtual_size)
        } else {
            header.size_of_raw_data
        };
        bytes.push(u8::from(size == 0));
        bytes.extend_from_slice(&(size % alignment).to_le_bytes());
        bytes.extend_from_slice(
            &(bald_pe_write_plan::incremental_slot(object, si) % u64::from(alignment)).to_le_bytes(),
        );
        bytes.extend_from_slice(&object.hotpatch_padding.to_le_bytes());
    }
    BoundaryShape(if bytes.is_empty() { 0 } else { twox_hash::XxHash3_128::oneshot(&bytes) })
}
