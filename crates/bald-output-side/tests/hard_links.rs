#![cfg(unix)]

use bald_output_side::{output_proof, prove};

/// Cargo hard-links the outputs while the released link still records them.
#[test]
fn a_hard_link_made_during_the_proof_does_not_lose_it() {
    use std::os::unix::fs::MetadataExt as _;
    let dir = tempfile::tempdir().unwrap();
    let paths = ["app.pdb", "app.lib"].map(|name| dir.path().join(name));
    for path in &paths {
        std::fs::write(path, b"bytes").unwrap();
    }
    let written = paths.each_ref().map(|path| bald_input_cache_io::stat_path(path).map(|(_, identity)| identity));
    // The change time moves with the kernel's clock tick, not at once.
    let until_moved = |path: &std::path::Path, change: &dyn Fn()| {
        let time = || std::fs::metadata(path).map(|meta| (meta.ctime(), meta.ctime_nsec())).unwrap();
        let before = time();
        while time() == before {
            change();
        }
    };
    let link = |path: &std::path::Path, name: &str| {
        let uplift = path.with_extension(name);
        until_moved(path, &|| {
            let _ = std::fs::remove_file(&uplift);
            std::fs::hard_link(path, &uplift).unwrap();
        });
    };
    // One output is linked during each of the first two reads.
    let mut reads = 0;
    let (proof, last) = prove(&paths, &written, || {
        if let Some(path) = paths.get(reads) {
            link(path, "uplift");
        }
        reads += 1;
        reads
    })
    .unwrap();
    assert_eq!((last, Some(proof)), (3, output_proof(&paths)));

    // An edit that puts the modification time back makes no link.
    let edit = |path: &std::path::Path| {
        let modified = std::fs::metadata(path).unwrap().modified().unwrap();
        until_moved(path, &|| {
            std::fs::write(path, b"other").unwrap();
            std::fs::File::options().write(true).open(path).unwrap().set_modified(modified).unwrap();
        });
    };
    assert!(prove(&paths, &written, || edit(&paths[0])).is_none());
    // Nor does a link excuse new contents.
    let rewrite = || {
        link(&paths[1], "another");
        std::fs::write(&paths[1], b"longer than before").unwrap();
    };
    assert!(prove(&paths, &written, rewrite).is_none());
}
