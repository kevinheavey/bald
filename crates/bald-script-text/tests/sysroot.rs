//! Which scripts lie inside the sysroot.
#![cfg(unix)]
use bald_script_text::sysroot_input_path;
use std::cell::OnceCell;
use std::path::Path;

#[test]
fn lld_compares_directories_and_gnu_the_resolved_script() {
    let dir = tempfile::tempdir().unwrap();
    let at = |name: &str| dir.path().join(name);
    std::fs::create_dir_all(at("root/usr/lib")).unwrap();
    std::fs::write(at("root/usr/lib/libm.so"), "").unwrap();
    std::fs::write(at("outside.so"), "").unwrap();
    std::os::unix::fs::symlink(at("root"), at("link")).unwrap();
    std::os::unix::fs::symlink(at("outside.so"), at("root/usr/lib/staged.so")).unwrap();
    std::os::unix::fs::symlink(at("root/usr/lib/libm.so"), at("into.so")).unwrap();
    let input = Path::new("/lib/libm.so.6");
    let inside = |root: &str, script: &str, lld| {
        let root = at(root);
        let path = sysroot_input_path(Some(&root), None, &at(script), input, (lld, &OnceCell::new()));
        assert!(path == input || path == bald_script_text::below_sysroot(&root, input));
        path != input
    };
    for root in ["root", "link"] {
        for script in ["root/usr/lib/libm.so", "link/usr/lib/libm.so", "root/usr/../usr/lib/libm.so"] {
            assert!(inside(root, script, true) && inside(root, script, false), "{root} {script}");
        }
        assert!(inside(root, "root/usr/lib/staged.so", true));
        assert!(!inside(root, "root/usr/lib/staged.so", false));
        assert!(!inside(root, "into.so", true));
        assert!(inside(root, "into.so", false));
        assert!(!inside(root, "outside.so", true) && !inside(root, "outside.so", false));
    }
    assert!(!inside("missing", "root/usr/lib/libm.so", true));
}
