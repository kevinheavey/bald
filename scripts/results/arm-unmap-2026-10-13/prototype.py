from pathlib import Path
p=Path("crates/bald-output-unmap/src/lib.rs")
s=p.read_text()
s=s.replace('#[cfg(target_os = "linux")]', '#[cfg(all(target_os = "linux", not(target_arch = "aarch64")))]')
s=s.replace('#[cfg(not(target_os = "linux"))]', '#[cfg(not(all(target_os = "linux", not(target_arch = "aarch64"))))]')
p.write_text(s)
