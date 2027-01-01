use super::*;
use crate::{emit, graph::Graph};

// A two-way worker can use the standard Unix pair directly. Keep the
// descriptor numbers, close the originals across exec and transfer one
// endpoint to stdin. A read timeout bounds the final EOF check.
#[test]
#[ignore = "runs the Linux socket and process comparison with Rattle and Bazel"]
fn use_a_bidirectional_file_as_child_stdin() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let src = tmp.path().join("src");
    fs::create_dir(&src)?;
    let code = r##"
use std::fs::File;
use std::io::{self,Read,Write};
use std::os::{fd::{AsRawFd,OwnedFd},unix::net::UnixStream};
use std::process::{Command,Stdio};
use std::time::Duration;

pub fn channel()->io::Result<()>{
    let (left,right)=UnixStream::pair()?;
    left.set_read_timeout(Some(Duration::from_secs(3)))?;
    let host_number=left.as_raw_fd();
    let child_number=right.as_raw_fd();
    let mut host=File::from(OwnedFd::from(left));
    let worker=File::from(OwnedFd::from(right));
    assert_eq!(host_number,host.as_raw_fd());
    assert_eq!(child_number,worker.as_raw_fd());
    assert_ne!(host_number,child_number);
    host.write_all(b"ping\n")?;
    let ok=Command::new("/bin/sh")
        .arg("-c")
        .arg(r#"
            test ! -e /proc/self/fd/"$1" || exit 40
            test ! -e /proc/self/fd/"$2" || exit 41
            IFS= read -r word || exit 42
            test "$word" = ping || exit 43
            printf pong >&0
        "#)
        .arg("worker")
        .arg(host_number.to_string())
        .arg(child_number.to_string())
        .stdin(Stdio::from(worker))
        .status()?;
    assert!(ok.success());
    let mut response=[0u8;4];
    host.read_exact(&mut response)?;
    assert_eq!(&response,b"pong");
    assert_eq!(host.read(&mut response)?,0);
    Ok(())
}
"##;
    fs::write(src.join("lib.rs"), code)?;
    let p = Package { src, edition: "2024".into(), ..Default::default() };
    let graph = Graph::from([("control".into(), p)]);
    let r = Resolver::new(&graph)?;
    let (root, _) = crate::staging::workspace()?;
    let (label, changes) = emit::generate(&root, "control", &graph["control"], &BTreeMap::new(), &r)?;
    let process = changes.iter().find(|e| e["rule"] == "process command builder").context("missing socket command")?;
    ensure!(
        process["sites"].as_array().unwrap().iter().any(|s| s["method"] == "from" && s["arguments"] == "File"),
        "worker file transfer was not checked"
    );
    let main = r#"fn main(){for _ in 0..3{control::channel().unwrap();}println!("complete");}"#;
    let expected = b"complete\n";
    crate::compare::fixture::rust_graph_client(&graph, &r, "control", main, expected)?;
    crate::compare::fixture::native_c_client(&root, &label, main, expected)
}
