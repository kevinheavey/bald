#![cfg(unix)]

use bald_macho_dylib_search::find_reexport_fallback;
use bald_macho_types::{LC_RPATH, MH_MAGIC_64};
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

#[test]
fn reexports_search_binary_then_cli_paths_without_replacing_filename_bytes() {
    let binary_path = b"@loader_path/d\xfe";
    let size = (12 + binary_path.len() + 1).next_multiple_of(8);
    let mut image = vec![0u8; 32 + size];
    image[..4].copy_from_slice(&MH_MAGIC_64.to_le_bytes());
    image[16..20].copy_from_slice(&1u32.to_le_bytes());
    image[20..24].copy_from_slice(&(size as u32).to_le_bytes());
    image[32..36].copy_from_slice(&LC_RPATH.to_le_bytes());
    image[36..40].copy_from_slice(&(size as u32).to_le_bytes());
    image[40..44].copy_from_slice(&12u32.to_le_bytes());
    image[44..44 + binary_path.len()].copy_from_slice(binary_path);
    let binary = Path::new(OsStr::from_bytes(b"/loader/d\xfe/lib.tbd"));
    let cli = Path::new(OsStr::from_bytes(b"/exec/d\xff/lib.tbd"));
    for available in [binary, cli] {
        let mut probes = Vec::new();
        let found = find_reexport_fallback(
            &[],
            "@rpath/lib.dylib",
            (Path::new("/loader/parent.dylib"), &image, 0, None),
            Some(Path::new("/exec/program")),
            &[b"@executable_path/d\xff".to_vec()],
            None,
            |path| {
                probes.push(path.to_owned());
                path == available
            },
        );
        assert_eq!(found.as_deref(), Some(available));
        assert_eq!(probes.first().map(|p| p.as_path()), Some(binary));
    }
}
