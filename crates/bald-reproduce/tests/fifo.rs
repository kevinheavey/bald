#![cfg(unix)]
//! What the link read from a FIFO cannot be read again for the tar.
use std::path::Path;

#[test]
fn a_fifo_is_stored_as_the_link_read_it_or_reported() {
    let dir = std::env::temp_dir().join(format!("bald-repro-fifo-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let [read, unread, tar] = ["read.fifo", "unread.fifo", "r.tar"].map(|name| dir.join(name));
    for fifo in [&read, &unread] {
        assert!(std::process::Command::new("mkfifo").arg(fifo).status().unwrap().success(), "mkfifo");
    }
    let transaction = bald_output_io::OutputTransaction::default();
    let mut warned = Vec::new();
    bald_test_support_par::par(|par| {
        bald_reproduce::write(
            par,
            &tar,
            Path::new("out"),
            &[read.clone(), unread.clone()],
            std::iter::empty(),
            &["read.fifo", "-o", "out"],
            "test",
            "bald @response.txt\n",
            &transaction,
            None,
            true,
            bald_reproduce::ResponseSyntax::Linker { driver: bald_driver_options::Driver::Native, coff_output: false },
            &[],
            &[(read.clone(), b"what the link read")],
            |file, _| warned.push(file.to_owned()),
        )
        .unwrap();
        transaction.commit(par).unwrap();
    });
    assert_eq!(warned, [unread]);
    let bytes = std::fs::read(&tar).unwrap();
    let (members, _) = bytes.as_chunks::<512>();
    let name = |member: &&[u8; 512]| {
        let member = member.iter().take_while(|byte| **byte != 0).copied().collect::<Vec<_>>();
        String::from_utf8_lossy(&member).ends_with("read.fifo")
    };
    let at = members.iter().position(|member| name(&member)).unwrap();
    assert!(members[at + 1].starts_with(b"what the link read\0"));
    assert!(!members[at + 1..].iter().any(|member| name(&member)));
    std::fs::remove_dir_all(&dir).unwrap();
}
