//! Stripping removes private output names. The captured objects still
//! identify the contributions and relocation sites. Only published rows
//! and their uses can be identified by name in the release image alone.
#![cfg(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu", not(kani)))]
#![forbid(unsafe_code)]
mod hosted;
use bald_validate::{Error, validate_invocation};
use bald_validate_capture::Replay;
use bald_validate_elf::parse_pie;
use std::os::unix::fs::PermissionsExt;
use std::{fs, process::Command};

const API: &str = r#"
#include <stdio.h>
struct Base { virtual int read(int); virtual int backup(int); };
struct Meter : virtual Base { int read(int) override; int backup(int) override; };
Base *meter();
int sample(Base *, int);
int request(int);
template<int Scale> int scale(int value){return Scale*value;}
"#;
const METER: &str = r#"
int Base::read(int n){return n;}
int Base::backup(int n){return n+1;}
int Meter::read(int n){if(n<0)throw n;return scale<FACTOR>(n);}
int Meter::backup(int n){return n+2;}
static Meter instance;
Base *meter(){return &instance;}
__attribute__((constructor)) static void start(){puts("open");}
__attribute__((destructor)) static void stop(){puts("close");}
"#;
const SAMPLE: &str = r#"
struct Guard { ~Guard(){puts("release");} };
int sample(Base *b,int n){
    if(!dynamic_cast<Meter *>(b))return -1;
    Guard guard;
    return scale<FACTOR>(b->read(n))+b->backup(n);
}
"#;
const REQUEST: &str = r#"
int request(int n){
    try { return sample(meter(),n); }
    catch(int code){throw long(code-1);}
}
"#;
const APP: &str = r#"
int main(){
    printf("%d\n",request(4));
    try { request(-8); }
    catch(long code){printf("caught %ld\n",code);return 0;}
    return 1;
}
"#;

fn build(name: &str, source: &str, factor: i32, stripped: bool, providers: &[(&str, &Replay)]) -> Replay {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let mut flags =
        vec!["-fPIC", "-fno-reorder-functions", "-fno-reorder-blocks-and-partition", "-Wl,--build-id=0x1234abcd"];
    let soname = format!("-Wl,-soname,{name}");
    if name == "app" {
        flags.push("-pie");
    } else {
        flags.extend(["-shared", &soname]);
    }
    flags.extend(["-g", if stripped { "-s" } else { "-Wl,--strip-debug" }]);
    for &(file, provider) in providers {
        fs::write(dir.join(file), &provider.image).unwrap();
        flags.push(file);
    }
    let saved =
        hosted::capture(dir, "g++", "bfd", &format!("{API}{}", source.replace("FACTOR", &factor.to_string())), &flags);
    for &(_, provider) in providers {
        assert!(saved.invocation.inputs.iter().any(|p| p.bytes.as_ref() == provider.image));
    }
    let proof = validate_invocation(&saved.invocation, &saved.image)
        .unwrap_or_else(|e| panic!("{name} stripped={stripped}: {e}"));
    assert!(proof.fields > 0 && proof.dynamic_fields > 0 && proof.frames > 0);
    assert!(proof.excluded_debug.sections > 0);
    let mut wrong = saved.invocation.clone();
    wrong.stripped = !stripped;
    let err = validate_invocation(&wrong, &saved.image).unwrap_err();
    assert!(matches!(&err, Error::Contradiction(s) if s.contains("strip mode")), "{err}");
    let image = parse_pie(&saved.image).unwrap();
    assert_eq!(image.symbols.is_empty(), stripped);
    assert_eq!(image.sections.iter().any(|s| s.name == b".symtab"), !stripped);
    assert!(image.sections.iter().any(|s| s.name == b".dynsym"));
    assert!(!image.sections.iter().any(|s| s.name.starts_with(b".debug")));
    if name == "libmeter.so" {
        let export = bald_validate_provider::read(&saved.image).unwrap();
        assert!(export.lookup(b"_ZTV5Meter", None).is_some());
        assert!(export.lookup(b"_ZTI5Meter", None).is_some());
        assert!(export.lookup(b"_ZL8instance", None).is_none());
        assert_eq!(image.symbols.iter().any(|s| s.name == b"_ZL8instance"), !stripped);
    }
    saved
}

fn reject_release_mutations(meter: &Replay) {
    let image = parse_pie(&meter.image).unwrap();
    let section = |name: &[u8]| image.sections.iter().find(|s| s.name == name).unwrap();
    let provider = bald_validate_provider::read(&meter.image).unwrap();
    let dynamic = |name: &[u8]| provider.lookup(name, None).unwrap().row as u32;
    let mut bad = meter.image.clone();
    let names = section(b".shstrtab");
    let at = names.offset as usize + names.data.windows(9).position(|b| b == b".comment\0").unwrap();
    bad[at..at + 8].copy_from_slice(b".debug_x");
    let error = validate_invocation(&meter.invocation, &bad).unwrap_err();
    assert!(matches!(&error, Error::Contradiction(s) if s.contains("--strip-all")), "{error}");

    // With no .symtab, identify the vtable's relocation using only dynamic
    // rows. A different virtual of identical signature is still incorrect.
    let relas = section(b".rela.dyn");
    let symbol = dynamic(b"_ZN5Meter4readEi");
    let row = relas.data.as_chunks::<24>().0.iter().position(|r| r[12..16] == symbol.to_le_bytes()).unwrap();
    let at = relas.offset as usize + row * 24 + 12;
    let mut bad = meter.image.clone();
    bad[at..at + 4].copy_from_slice(&dynamic(b"_ZN5Meter6backupEi").to_le_bytes());
    let error = validate_invocation(&meter.invocation, &bad).unwrap_err();
    assert!(matches!(&error, Error::Contradiction(s) if s.contains("wrong imported pointer")), "{error}");
}

#[test]
#[ignore = "requires g++, GNU glibc, Bald and link_snapshot"]
fn release_cpp_graph_keeps_virtual_dispatch_and_exception_identity() {
    for stripped in [false, true] {
        let meter = build("libmeter.so", METER, 2, stripped, &[]);
        let sample = build("libsample.so", SAMPLE, 3, stripped, &[("libmeter.so", &meter)]);
        let request =
            build("librequest.so", REQUEST, 0, stripped, &[("libsample.so", &sample), ("libmeter.so", &meter)]);
        let app = build(
            "app",
            APP,
            0,
            stripped,
            &[("librequest.so", &request), ("libsample.so", &sample), ("libmeter.so", &meter)],
        );
        let runtime = tempfile::tempdir().unwrap();
        let dir = runtime.path();
        fs::write(dir.join("app"), &app.image).unwrap();
        fs::set_permissions(dir.join("app"), fs::Permissions::from_mode(0o755)).unwrap();
        fs::write(dir.join("librequest.so"), &request.image).unwrap();
        let run = |meter: &Replay, sample: &Replay, expected: i32| {
            fs::write(dir.join("libmeter.so"), &meter.image).unwrap();
            fs::write(dir.join("libsample.so"), &sample.image).unwrap();
            let result = Command::new(dir.join("app")).env_clear().env("LD_LIBRARY_PATH", dir).output().unwrap();
            assert!(result.status.success(), "{result:?}");
            assert_eq!(result.stdout, format!("open\nrelease\n{expected}\nrelease\ncaught -9\nclose\n").as_bytes());
        };
        run(&meter, &sample, 30);
        if stripped {
            reject_release_mutations(&meter);
            let meter2 = build("libmeter.so", METER, 5, true, &[]);
            let sample2 = build("libsample.so", SAMPLE, 7, true, &[("libmeter.so", &meter)]);
            for (old, changed) in [(&meter, &meter2), (&sample, &sample2)] {
                let error = validate_invocation(&changed.invocation, &old.image).unwrap_err();
                assert!(matches!(error, Error::Contradiction(_)), "{error}");
            }
            run(&meter2, &sample, 66);
            run(&meter, &sample2, 62);
            run(&meter2, &sample2, 146);
        }
    }
}
