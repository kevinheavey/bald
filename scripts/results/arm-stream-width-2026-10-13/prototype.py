from pathlib import Path
p=Path("crates/bald-output-policy/src/output.rs")
s=p.read_text();old="giant_stream_workers: 32,"
new='giant_stream_workers: if cfg!(all(target_os = "linux", target_arch = "aarch64")) { 16 } else { 32 },'
assert s.count(old)==1;s=s.replace(old,new)
s=s.replace("workers: 32,",'workers: if cfg!(all(target_os = "linux", target_arch = "aarch64")) { 16 } else { 32 },')
p.write_text(s)
