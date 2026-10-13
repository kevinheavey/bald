from pathlib import Path
p=Path("crates/bald-input-name/src/lib.rs")
s=p.read_text()
old="fn nul_len(rest: &[u8]) -> usize {\n"
new=old+'    #[cfg(all(target_os = "linux", target_arch = "aarch64"))]\n    if rest.last() == Some(&0) {\n        // SAFETY: the last byte proves strlen reaches a NUL within rest.\n        return unsafe { libc::strlen(rest.as_ptr().cast()) };\n    }\n'
assert s.count(old)==1
p.write_text(s.replace(old,new))
