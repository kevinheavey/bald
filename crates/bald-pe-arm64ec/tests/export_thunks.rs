use bald_coff::CoffObject;
use bald_coff_types::IMAGE_FILE_MACHINE_ARM64EC;
use bald_pe_arm64ec::ExportThunks;
use bald_pe_write_plan::Placement;

/// An ARM64EC object with one code section and external `symbols`, each in
/// that section or undefined.
fn object(symbols: impl Iterator<Item = (String, bool)>) -> Vec<u8> {
    let mut bytes = vec![0; 60];
    bytes[..2].copy_from_slice(&IMAGE_FILE_MACHINE_ARM64EC.to_le_bytes());
    bytes[2] = 1;
    bytes[8] = 60;
    bytes[20..25].copy_from_slice(b".text");
    bytes[56..60].copy_from_slice(&0x6050_0020u32.to_le_bytes());
    let mut strings = vec![0; 4];
    let mut count = 0u32;
    for (name, defined) in symbols {
        bytes.extend_from_slice(&[0; 4]);
        bytes.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        bytes.extend_from_slice(&[0, 0, 0, 0, u8::from(defined), 0, 0x20, 0, 2, 0]);
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
        count += 1;
    }
    bytes[12..16].copy_from_slice(&count.to_le_bytes());
    let size = strings.len() as u32;
    strings[..4].copy_from_slice(&size.to_le_bytes());
    bytes.extend_from_slice(&strings);
    bytes
}

#[test]
fn many_references_and_exports_share_their_thunks() {
    let count = 40_000;
    let functions = (0..count).flat_map(|at| [(format!("#f{at}"), true), (format!("#f{at}$hp_target"), true)]);
    // References to the first half, twice.
    let references = |_| (0..count / 2).map(|at| (format!("EXP+#f{at}"), false));
    let bytes = object(functions.chain((0..2).flat_map(references)));
    let objects = [CoffObject::parse("functions.obj", &bytes).unwrap()];
    let mut prepared = bald_test_support_pe_prepared::empty_prepared();
    prepared.placements = vec![vec![Placement::default()].into()];
    assert_eq!(ExportThunks::find(&objects, &prepared, b"").guarded(), count);
    // Every function's export: the first half's are the references' thunks.
    prepared.export_requests = (0..count)
        .map(|at| bald_pe_export_request::parse_export(format!("f{at}").as_bytes(), "test").unwrap().assign(1))
        .collect();
    assert_eq!(ExportThunks::find(&objects, &prepared, b"").guarded(), 2 * count);
}
