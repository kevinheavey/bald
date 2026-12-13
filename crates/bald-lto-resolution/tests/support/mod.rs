//! Resolution fixtures shared by the integration tests.
use bald_lto_abi::PluginSym;
use bald_lto_comdat::Place;
use bald_lto_resolution::{ClaimedFile, ResolutionOptions};

pub fn claimed_file(handle: usize, name: &str, position: Place, symbols: Vec<PluginSym>) -> ClaimedFile<'_> {
    ClaimedFile {
        id: bald_lto_abi::PluginId(0).claim(bald_lto_abi::LocalHandle(handle)),
        name,
        position,
        symbols,
        mode: bald_lto_resolution::ClaimMode::Loaded,
        excluded: false,
    }
}

pub fn symbol(name: &str, kind: u8) -> PluginSym {
    PluginSym { name: name.as_bytes().to_vec(), kind, visibility: 0, size: 0, has_comdat: false }
}

/// GNU-mode options with every export and diagnostic policy off.
pub fn options() -> ResolutionOptions<'static> {
    ResolutionOptions {
        exports_all: false,
        preserve_all: false,
        allow_multiple_definitions: false,
        duplicate_warnings: None,
        lld: false,
        comdats: None,
        demangle: false,
        version_script: None,
        dynamic_list: None,
    }
}
