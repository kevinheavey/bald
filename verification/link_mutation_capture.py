"""Observe staging, the last mapped bytes, and the early patch publication.

Only the isolated failure histories create the record-commit marker. In
particular no observer holds another descriptor when checking the lease.
"""

STAGE = "bald_output_io::stage_for_patch(path, &file, output_transaction, mode)"
DROP = "        drop(map);"
STAMP = "        Ok(dirty)"
PLAN = "    let null = matches!(&plan.verdict, FastVerdict::Null(_));"
RESULT = "    let Some(result) = result else {"


def patch(insert):
    insert(STAGE, """
            .inspect_err(|_| {
                if std::path::Path::new("record-commit").is_file() {
                    eprintln!("BALD_MUTATION refused");
                }
            })""")
    insert(STAGE + "?;", """
        if std::path::Path::new("record-commit").is_file() {
            match std::fs::symlink_metadata(path) {
                Ok(_) => eprintln!("BALD_MUTATION direct"),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => eprintln!("BALD_MUTATION working"),
                Err(e) => panic!("cannot check working output: {e}"),
            }
        }""")
    insert(DROP, """
        if std::path::Path::new("record-commit").is_file() {
            std::fs::write("obs-patch-after", &map[..]).unwrap();
            let mut ranges = Vec::new();
            for range in &dirty {
                for n in [range.start, range.end] {
                    ranges.extend_from_slice(&(n as u64).to_le_bytes());
                }
            }
            std::fs::write("obs-patch-dirty", ranges).unwrap();
            eprintln!("BALD_MUTATION mapped");
        }
""", before=True)
    insert(STAMP, """
        if std::path::Path::new("record-commit").is_file() {
            eprintln!("BALD_MUTATION stamped");
        }
""", before=True)


def relink(insert):
    insert(PLAN, """
    let observe_patch = matches!(&plan.verdict, FastVerdict::Patch(_))
        && std::path::Path::new("record-commit").is_file();""")
    insert(RESULT, """
    if observe_patch && matches!(&result, Some(Ok(_))) {
        use std::os::unix::fs::MetadataExt as _;
        let metadata = output.metadata().unwrap();
        std::fs::write("obs-patch-installed", std::fs::read(output).unwrap()).unwrap();
        std::fs::write("obs-patch-cache", std::fs::read("cache").unwrap()).unwrap();
        eprintln!("BALD_MUTATION installed {} {}", metadata.dev(), metadata.ino());
    }
""", before=True)
