use std::path::PathBuf;
use std::process::Command;

/// Clang's LLVM gold plugin (`LLVMgold.so` next to Clang's resource
/// directory), or `None` (after saying why) when Clang or the plugin is
/// missing.
pub fn llvm_gold_plugin() -> Option<PathBuf> {
    let found = Command::new("clang").arg("-print-resource-dir").output().ok().and_then(|out| {
        let dir = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
        dir.join("../../LLVMgold.so").canonicalize().ok()
    });
    if found.is_none() {
        eprintln!("skipping: clang's LLVMgold.so is not available");
    }
    found
}
