//! A key function keeps the vtable in a different object from the moved
//! method. The original PIE dispatches through that table and catches a
//! typed exception thrown from the latest method body.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]

mod dso;
mod hosted;
use bald_validate::{Error, HostedHistory, validate_invocation};
use bald_validate_capture::{EDIT_SPACING, Replay, replay};
use dso::{damage, section, slot};
use std::fs;
use std::path::Path;
use std::process::Command;

const API: &str = r#"
struct Base { virtual int other(int); virtual int read(int); };
Base *get();
"#;
const KEY: &str = r#"
int Base::other(int x) { return x+1; }
Base* get() { static Base b; return &b; }
"#;
const BODY: &str = r#"
#include <stdio.h>
volatile int counter=11;
int Base::read(int n) { if(n<0) throw n; GROW return n+counter; }
__attribute__((constructor)) static void init(){puts("init");}
__attribute__((destructor)) static void fini(){puts("fini");}
"#;
const CLIENT: &str = r#"
#include <stdio.h>
#include <typeinfo>
int main() {
    Base* b=get();
    if(typeid(*b)!=typeid(Base)) return 2;
    printf("%d %d\n",b->read(1),b->other(4));
    try { b->read(-8); }
    catch(int e) { printf("%d\n",e); return 0; }
    return 1;
}
"#;

fn compile(dir: &Path, name: &str, source: &str) {
    fs::write(dir.join(name), format!("{API}{source}")).unwrap();
    assert!(
        Command::new("g++")
            .current_dir(dir)
            .args([
                "-O2",
                "-fPIC",
                "-ffunction-sections",
                "-fno-reorder-functions",
                "-fno-reorder-blocks-and-partition",
                "-c",
                name
            ])
            .status()
            .unwrap()
            .success()
    );
}

fn library(dir: &Path) -> impl FnMut(usize) -> Replay + '_ {
    compile(dir, "key.cc", KEY);
    let mut link = hosted::compiler(dir, "g++", "bfd");
    link.args([
        "-Bshim/",
        "-fuse-ld=bfd",
        "-fno-use-linker-plugin",
        "-shared",
        "-Wl,--incremental,--no-fork,--stats,--build-id=0x1234abcd,-soname,libdemo.so",
        "-o",
        "libdemo.so",
        "body.o",
        "key.o",
    ])
    .env(EDIT_SPACING, "0");
    move |n| {
        compile(dir, "body.cc", &BODY.replace("GROW", &"n+=counter;".repeat(n)));
        let result = link.output().unwrap();
        let log = String::from_utf8_lossy(&result.stderr);
        let route = if n == 0 { "startup:" } else { "replace-link:" };
        assert!(result.status.success() && log.contains(route), "{log}");
        let capture = dir.join(format!("provider-{n}"));
        fs::rename(dir.join("frozen"), &capture).unwrap();
        let pin = fs::read_to_string(dir.join("pin")).unwrap();
        let saved = replay(&capture, pin.trim()).unwrap();
        assert_eq!(saved.image, fs::read(dir.join("libdemo.so")).unwrap());
        saved
    }
}

fn corrupt(history: &mut HostedHistory, edit: &mut Replay) {
    // The vtable holds two adjacent virtuals of identical signature.
    // Redirect read to other, repairing both the dynamic row and the seed.
    let base = slot(&edit.image, b"_ZTV4Base").0;
    let data = section(&edit.image, b".data.rel.ro");
    let relas = section(&edit.image, b".rela.dyn");
    let row = |place: u64| {
        let i = relas.data.as_chunks::<24>().0.iter().position(|r| r[..8] == place.to_le_bytes()).unwrap();
        relas.offset as usize + 24 * i
    };
    let (other, read) = (row(base + 16), row(base + 24));
    let name = row(slot(&edit.image, b"_ZTI4Base").0 + 8);
    let rtti = row(base + 8);
    let at = (data.offset + base + 24 - data.addr) as usize;
    let mut bad = edit.image.clone();
    bad.copy_within(other + 12..other + 16, read + 12);
    bad.copy_within(at - 8..at, at);
    std::mem::swap(&mut edit.image, &mut bad);
    let err = history.validate(edit).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("wrong imported pointer relocation")), "{err}");
    edit.image = bad;
    let wrong = edit.image[at - 8..at].to_vec();
    damage(history, edit, at as u64, &wrong, "relocation type");
    // Direct the RTTI slot at the class name instead of its type descriptor.
    let wrong = edit.image[name + 12..name + 16].to_vec();
    damage(history, edit, (rtti + 12) as u64, &wrong, "wrong imported pointer relocation");
    let frames = section(&edit.image, b".eh_frame_hdr");
    let at = frames.offset + 16;
    let wrong = edit.image[at as usize] ^ 1;
    damage(history, edit, at, &[wrong], "search entry");
}

#[test]
#[ignore = "requires GNU C++, libstdc++, glibc, Bald and link_snapshot"]
fn moved_virtual_method_throws_across_the_library_boundary() {
    let lib = tempfile::tempdir().unwrap();
    let app = tempfile::tempdir().unwrap();
    let mut provider = library(lib.path());
    let cold = provider(0);
    let mut history = HostedHistory::start(&cold).unwrap();
    fs::write(app.path().join("libdemo.so"), &cold.image).unwrap();
    let client = hosted::capture(
        app.path(),
        "g++",
        "bfd",
        &format!("{API}{CLIENT}"),
        &["-fPIC", "-pie", "-Wl,--build-id=0x1234abcd", "./libdemo.so"],
    );
    let inputs = bald_validate_invocation::select_dynamic(&client.invocation).unwrap();
    assert!(inputs.dsos.iter().any(|d| d.bytes.as_ref() == cold.image));
    validate_invocation(&client.invocation, &client.image).unwrap();
    let lsda = section(&client.image, b".gcc_except_table");
    let mut bad = client.image.clone();
    bad[lsda.offset as usize + 7] ^= 1;
    assert!(matches!(validate_invocation(&client.invocation, &bad), Err(Error::Contradiction(_))));
    let run = |n: usize| {
        let result =
            Command::new(app.path().join("app")).env_clear().env("LD_LIBRARY_PATH", lib.path()).output().unwrap();
        assert!(result.status.success(), "{result:?}");
        assert_eq!(result.stdout, format!("init\n{} 5\n-8\nfini\n", 12 + n * 11).as_bytes());
    };
    run(0);
    let method = b"_ZN4Base4readEi";
    let mut previous = slot(&cold.image, method);
    for n in [5, 12] {
        let mut edit = provider(n);
        let next = slot(&edit.image, method);
        assert!(next.0 != previous.0 && next.1 > previous.1);
        corrupt(&mut history, &mut edit);
        history.validate(&edit).unwrap();
        run(n);
        previous = next;
    }
}
