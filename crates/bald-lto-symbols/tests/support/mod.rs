use bald_dynamic::SharedObject;
use bald_input_storage::LinkStorage;
use bald_lto_abi::PluginSym;
use bald_lto_comdat::Place;
use bald_lto_resolution::ClaimedFile;

#[track_caller]
pub fn parse_library<'a>(storage: &'a LinkStorage, name: &str, image: &'a [u8], as_needed: bool) -> SharedObject<'a> {
    bald_test_support_par::par(|par| SharedObject::parse(par, storage, name.into(), name, image, as_needed)).unwrap()
}

pub fn claim_f(kind: u8, position: usize, size: u64) -> ClaimedFile<'static> {
    ClaimedFile {
        id: bald_lto_abi::PluginId(0).claim(bald_lto_abi::LocalHandle(0)),
        mode: bald_lto_resolution::ClaimMode::Loaded,
        name: "ir.o",
        position: Place::at(position),
        excluded: false,
        symbols: vec![PluginSym { name: b"f".to_vec(), kind, visibility: 0, size, has_comdat: false }],
    }
}
