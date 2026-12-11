use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use bald_binary_read::endian::{Be, ByteOrder, Le};
use serde_json::{Value, json};

use super::{Failure, Result, Tools, candidate, checked, enabled, executable, remove, run, scripts, tool, write_json};

const SOURCES: &[&str] = &[
    "all",
    "shared_a",
    "shared_b",
    "conflict_a",
    "conflict_b",
    "forward",
    "complete",
    "dead",
    "start",
    "enum_edges",
    "storage_edges",
];

fn source(name: &str) -> PathBuf {
    scripts().join("fixtures/native-ctf").join(format!("{name}.c"))
}

fn object(work: &Path, name: &str) -> PathBuf {
    work.join(format!("{name}.o"))
}

fn compile_sources(tools: &Tools, work: &Path) -> Result<()> {
    let probe = run(
        Command::new(&tools.gcc).args(["-gctf", "-c", "-x", "c", "/dev/null", "-o"]).arg(object(work, "probe")),
        super::LINK_TIMEOUT,
    )?;
    if !probe.status.success() {
        return Err(Failure::Unavailable(format!(
            "GCC -gctf is unavailable: {}",
            String::from_utf8_lossy(&probe.stderr)
        )));
    }
    for name in SOURCES {
        let input = work.join(format!("{name}.c"));
        fs::copy(source(name), &input)?;
        checked(
            Command::new(&tools.gcc)
                .args(["-gctf", "-O0", "-fPIC", "-fno-common", "-ffunction-sections", "-fdata-sections", "-c"])
                .arg(input)
                .arg("-o")
                .arg(object(work, name)),
        )?;
    }
    checked(
        Command::new(&tools.gcc)
            .args(["-gctf", "-fshort-enums", "-c"])
            .arg(work.join("enum_edges.c"))
            .arg("-o")
            .arg(object(work, "short_enums")),
    )?;
    Ok(())
}

fn check_oracle_mutations(tools: &Tools, work: &Path) -> Result<()> {
    let original = fs::read_to_string(source("all"))?;
    let expected = tools.oracle("facts", json!(object(work, "all")))?;
    let descriptions: Vec<Value> = expected["descriptions"]
        .as_array()
        .unwrap()
        .iter()
        .map(|shape| serde_json::from_str(shape.as_str().unwrap()).unwrap())
        .collect();
    let kinds: std::collections::BTreeSet<_> = descriptions.iter().map(|shape| shape[0].as_u64().unwrap()).collect();
    assert_eq!(kinds, [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13].into());
    for width in [3, 9, 18] {
        assert!(descriptions.iter().any(|shape| shape[0] == 1 && shape[5] == width));
    }
    assert!(
        descriptions.iter().any(|shape| shape[0] == 5 && shape.as_array().unwrap().last().unwrap() == &json!(1)),
        "missing variadic function fixture"
    );
    assert!(expected["bindings"].as_array().unwrap().iter().any(|binding| binding[1] == "packet"));
    for (name, edits) in [
        ("member-offset", &[("int value;", "long padding; int value;")][..]),
        ("enum-value", &[("GREEN = 3", "GREEN = 4")][..]),
        ("array-bound", &[("values[3]", "values[4]")][..]),
        ("bitfield-width", &[("unsigned a:3", "unsigned a:4")][..]),
        ("function-argument", &[("unsigned count", "unsigned long count"), ("unsigned,", "unsigned long,")][..]),
        ("qualifier", &[("const volatile unsigned long", "volatile unsigned long")][..]),
    ] {
        let input = work.join(format!("oracle-{name}.c"));
        let output = input.with_extension("o");
        let mut changed = original.clone();
        for (before, after) in edits {
            changed = changed.replace(before, after);
        }
        fs::write(&input, changed)?;
        checked(Command::new(&tools.gcc).args(["-gctf", "-O0", "-c"]).arg(input).arg("-o").arg(&output))?;
        let actual = tools.oracle("facts", json!(output))?;
        assert_ne!(actual, expected, "oracle missed intentional {name} mutation");
    }
    println!("PASS oracle detects 6 semantic mutations");
    Ok(())
}

fn variable_payload<E: ByteOrder>(mut data: Vec<u8>) -> Vec<u8> {
    assert_eq!(data[2], 4);
    assert_eq!(data[3] & 1, 0);
    let varoff = E::get_at::<u32>(&data, 36) as usize;
    let typeoff = E::get_at::<u32>(&data, 40) as usize;
    let stroff = E::get_at::<u32>(&data, 44) as usize;
    let strlen = E::get_at::<u32>(&data, 48);
    assert!(typeoff - varoff >= 8);
    assert_eq!(data.len(), 52 + stroff + strlen as usize);
    let name = b"ctf_only_variable\0";
    E::put_at(&mut data, 52 + varoff, strlen);
    E::put_at(&mut data, 48, strlen + name.len() as u32);
    data.extend_from_slice(name);
    data
}

fn prepare_special_inputs(tools: &Tools, work: &Path) -> Result<()> {
    let uncompressed = work.join("uncompressed.ctf");
    let all = object(work, "all");
    tools.ctf_section("--dump-section", &uncompressed, &all, None)?;
    tools.oracle("compress", json!(uncompressed))?;
    tools.ctf_section("--update-section", &uncompressed, &all, Some(&object(work, "compressed")))?;

    let raw = work.join("variable-only.ctf");
    tools.ctf_section("--dump-section", &raw, &all, None)?;
    let data = fs::read(&raw)?;
    let adjusted =
        if data.starts_with(b"\xf2\xdf") { variable_payload::<Le>(data) } else { variable_payload::<Be>(data) };
    fs::write(&raw, adjusted)?;
    let output = object(work, "variable_only");
    tools.ctf_section("--update-section", &raw, &all, Some(&output))?;
    let receipt = tools.oracle("facts", json!(output))?;
    let bindings: Vec<_> = receipt["bindings"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|entry| entry[1] == "ctf_only_variable")
        .map(|entry| &entry[0])
        .collect();
    assert!(!bindings.is_empty() && bindings.iter().all(|kind| **kind == "variables"));
    Ok(())
}

struct Suite<'a> {
    tools: Tools,
    work: &'a Path,
    reference: PathBuf,
    bald: PathBuf,
    shim: Option<PathBuf>,
    commands: Vec<Vec<String>>,
    passed: Vec<String>,
    failed: Vec<Value>,
}

impl<'a> Suite<'a> {
    fn new(work: &'a Path) -> Result<Self> {
        let tools = Tools::new()?;
        let reference = tool("BALD_REFERENCE_GNU_LD", "ld.bfd").or_else(|error| {
            if env::var_os("BALD_REFERENCE_GNU_LD").is_none() {
                tool("BALD_REFERENCE_GNU_LD", "ld")
            } else {
                Err(error)
            }
        })?;
        let readelf = tool("BALD_TEST_CTF_READELF", "readelf")?;
        let self_test = enabled("BALD_TEST_CTF_ORACLE_SELF_TEST");
        let bald = if self_test { reference.clone() } else { candidate() };
        tools.oracle("library", Value::Null)?;
        compile_sources(&tools, work)?;
        check_oracle_mutations(&tools, work)?;
        prepare_special_inputs(&tools, work)?;
        let shim = tools.shim(work)?;
        let probe = run(
            Command::new(&tools.python)
                .args(["-B", "-c", "import ctypes; ctypes.CDLL('libctf.so.0')"])
                .env("BALD_CACHE", "0")
                .env("LD_PRELOAD", &shim),
            super::LINK_TIMEOUT,
        )?;
        assert_eq!(probe.status.code(), Some(98), "libctf loading guard did not intercept dlopen");
        let needed = checked(Command::new(readelf).arg("-d").arg(&bald))?;
        if !self_test {
            assert!(!String::from_utf8_lossy(&needed.stdout).contains("libctf"), "native linker depends on libctf");
        }
        Ok(Self {
            tools,
            work,
            reference,
            bald,
            shim: (!self_test).then_some(shim),
            commands: Vec::new(),
            passed: Vec::new(),
            failed: Vec::new(),
        })
    }

    fn log(&mut self, command: &Command) {
        self.commands.push(
            std::iter::once(command.get_program())
                .chain(command.get_args())
                .map(|part| part.to_string_lossy().into_owned())
                .collect(),
        );
    }

    fn candidate(&self) -> Command {
        let mut command = Command::new(&self.bald);
        command.env("BALD_CACHE", "0");
        if let Some(shim) = &self.shim {
            command.args(["-flavor", "ld.bfd"]).env("LD_PRELOAD", shim);
        }
        command
    }

    fn link_case(
        &mut self,
        name: &str,
        args: &[OsString],
        native_args: Option<&[OsString]>,
        selected: &[PathBuf],
        reference_tool: Option<&Path>,
    ) -> Result<(PathBuf, PathBuf)> {
        let reference = self.work.join(format!("{name}.gnu.o"));
        let candidate = self.work.join(format!("{name}.native.o"));
        remove(&reference)?;
        remove(&candidate)?;
        let linker = reference_tool.unwrap_or(&self.reference).to_path_buf();
        let mut command = Command::new(&linker);
        command.args(args).arg("-o").arg(&reference);
        self.log(&command);
        checked(&mut command)?;
        let proof = if selected.is_empty() {
            None
        } else {
            let proof = self.work.join(format!("{name}.source-proof.o"));
            let mut command = Command::new(&linker);
            command.args(["--ctf-variables", "-r"]).args(selected).arg("-o").arg(&proof);
            self.log(&command);
            checked(&mut command)?;
            Some(proof)
        };

        let mut command = self.candidate();
        command.args(native_args.unwrap_or(args)).arg("-o").arg(&candidate);
        self.log(&command);
        let result = checked(&mut command)
            .and_then(|_| self.tools.compare(&reference, &candidate, &self.work.join(name), proof.as_deref()));
        match result {
            Ok(()) => {
                self.passed.push(name.to_owned());
                println!("PASS {name}");
            }
            Err(Failure::Unavailable(reason)) => return Err(Failure::Unavailable(reason)),
            Err(error) => {
                println!("FAIL {name}: {error}");
                self.failed.push(json!({"name": name, "error": error.to_string()}));
            }
        }
        Ok((reference, candidate))
    }

    fn retention_guard(&self) -> Result<()> {
        let input = self.work.join("unselected.c");
        let output = object(self.work, "unselected");
        fs::write(&input, "int unselected_variable;\n")?;
        checked(Command::new(&self.tools.gcc).args(["-gctf", "-c"]).arg(input).arg("-o").arg(&output))?;
        let reference = self.work.join("all-kinds.gnu.o");
        let polluted = self.work.join("oracle-polluted.o");
        checked(
            Command::new(&self.reference).arg("-r").arg(object(self.work, "all")).arg(output).arg("-o").arg(&polluted),
        )?;
        let result = self.tools.compare(&reference, &polluted, &self.work.join("oracle-unselected"), Some(&reference));
        match result {
            Err(Failure::Check(error))
                if error.contains("unproven native bindings") && error.contains("unselected_variable") => {}
            Err(error) => return Err(error),
            Ok(()) => return Err(Failure::check("source-proof guard admitted an unselected variable")),
        }
        println!("PASS retention proof rejects metadata from unselected input");
        Ok(())
    }

    fn rejects_invalid_metadata(&mut self) -> Result<()> {
        let input = object(self.work, "all");
        let raw = self.work.join("valid-for-mutation.ctf");
        self.tools.ctf_section("--dump-section", &raw, &input, None)?;
        let valid = fs::read(&raw)?;
        let mut cases: Vec<_> = [1, 2, 3, 4, 12, 35, 51, 52, valid.len() - 1]
            .into_iter()
            .map(|size| (format!("truncate-{size}"), valid[..size].to_vec()))
            .collect();
        let mut version = valid.clone();
        version[2] = 255;
        cases.push(("unknown-version".into(), version));
        let mut offset = valid.clone();
        offset[36..40].fill(255);
        cases.push(("invalid-offset".into(), offset));
        let mut compressed = valid[..52].to_vec();
        compressed[3] |= 1;
        compressed.extend_from_slice(b"not a zlib stream");
        cases.push(("invalid-zlib".into(), compressed));
        let failures_before = self.failed.len();
        for (name, data) in &cases {
            fs::write(&raw, data)?;
            let fixture = object(self.work, &format!("malformed-{name}"));
            self.tools.ctf_section("--update-section", &raw, &input, Some(&fixture))?;
            let result = run(
                self.candidate()
                    .arg("-r")
                    .arg(fixture)
                    .arg("-o")
                    .arg(object(self.work, &format!("malformed-{name}.out"))),
                Duration::from_secs(5),
            );
            match result {
                Ok(result) => {
                    let stderr = String::from_utf8_lossy(&result.stderr);
                    if !result.status.code().is_some_and(|code| code > 0)
                        || stderr.contains("panicked at")
                        || stderr.contains("attempted to dlopen")
                    {
                        self.failed.push(json!({"name": format!("malformed-{name}"), "error": format!("{}: {stderr}", result.status)}));
                    }
                }
                Err(error) => {
                    self.failed.push(json!({"name": format!("malformed-{name}"), "error": error.to_string()}))
                }
            }
        }
        if failures_before == self.failed.len() {
            println!("PASS safely rejects {} malformed/truncated CTF sections", cases.len());
            self.passed.push("malformed-and-truncated".into());
        }
        Ok(())
    }

    fn report(self) -> Result<()> {
        write_json(&self.work.join("commands.json"), &json!(self.commands))?;
        write_json(
            &self.work.join("results.json"),
            &json!({
                "passed": self.passed, "failed": self.failed, "reference": self.reference, "bald": self.bald,
            }),
        )?;
        if !self.failed.is_empty() {
            return Err(Failure::check(format!("{} CTF cases failed. See results.json", self.failed.len())));
        }
        Ok(())
    }
}

fn args(flags: &[&str], files: impl IntoIterator<Item = PathBuf>) -> Vec<OsString> {
    flags.iter().map(OsString::from).chain(files.into_iter().map(PathBuf::into_os_string)).collect()
}

fn cross_inputs(suite: &mut Suite<'_>) -> Result<()> {
    let work = suite.work;
    let probe = run(
        Command::new(&suite.tools.gcc)
            .args(["-m32", "-gctf", "-c"])
            .arg(work.join("all.c"))
            .arg("-o")
            .arg(object(work, "ilp32")),
        super::LINK_TIMEOUT,
    )?;
    if probe.status.success() {
        suite.link_case("ilp32", &args(&["-m", "elf_i386", "-r"], [object(work, "ilp32")]), None, &[], None)?;
    } else {
        println!("SKIP ilp32: GCC -m32 unavailable");
    }
    for (compiler, linker, emulation) in [
        ("s390x-linux-gnu-gcc", "s390x-linux-gnu-ld", "elf64_s390"),
        ("powerpc-linux-gnu-gcc", "powerpc-linux-gnu-ld", "elf32ppc"),
        ("powerpc64-linux-gnu-gcc", "powerpc64-linux-gnu-ld", "elf64ppc"),
    ] {
        let Some(cc) = executable(OsStr::new(compiler)) else {
            println!("SKIP {emulation}: {compiler} unavailable");
            continue;
        };
        let path = object(work, emulation);
        let probe = run(
            Command::new(cc).args(["-gctf", "-c"]).arg(work.join("all.c")).arg("-o").arg(&path),
            super::LINK_TIMEOUT,
        )?;
        if !probe.status.success() {
            println!("SKIP {emulation}: compiler does not support -gctf");
            continue;
        }
        let Some(reference) = executable(OsStr::new(linker)) else {
            println!("SKIP {emulation}: matching GNU cross linker unavailable");
            continue;
        };
        suite.link_case(emulation, &args(&["-m", emulation, "-r"], [path]), None, &[], Some(&reference))?;
    }
    Ok(())
}

pub(super) fn suite(work: &Path) -> Result<()> {
    let mut suite = Suite::new(work)?;
    let obj = |name| object(work, name);
    let groups = ["all", "shared_a", "shared_b", "conflict_a", "conflict_b", "forward", "complete"].map(obj);
    suite.link_case("all-kinds", &args(&["-r"], [obj("all")]), None, &[], None)?;
    suite.retention_guard()?;
    let variable = args(&["-r"], [obj("variable_only")]);
    suite.link_case(
        "variable-only",
        &args(&["--ctf-variables", "-r"], [obj("variable_only")]),
        suite.shim.is_some().then_some(variable.as_slice()),
        &[],
        None,
    )?;
    for (name, inputs) in [
        ("enum-storage", &["enum_edges"][..]),
        ("short-enums", &["short_enums"][..]),
        ("large-storage", &["storage_edges"][..]),
        ("dedup", &["shared_a", "shared_b"][..]),
        ("conflicts", &["conflict_a", "conflict_b"][..]),
        ("forward-only", &["forward"][..]),
        ("forward-complete", &["forward", "complete"][..]),
        ("complete-forward", &["complete", "forward"][..]),
        ("conflicts-reversed", &["conflict_b", "conflict_a"][..]),
    ] {
        suite.link_case(name, &args(&["-r"], inputs.iter().copied().map(obj)), None, &[], None)?;
    }
    let (reference, candidate) = suite.link_case("combined", &args(&["-r"], groups.clone()), None, &[], None)?;
    if candidate.exists() {
        let (gnu, native) = suite.link_case(
            "relink",
            &args(&["-r"], [reference.clone()]),
            Some(&args(&["-r"], [candidate.clone()])),
            &[],
            None,
        )?;
        if native.exists() {
            suite.link_case("relink-twice", &args(&["-r"], [gnu]), Some(&args(&["-r"], [native])), &[], None)?;
        }
        suite.link_case(
            "relink-new-input",
            &args(&["-r"], [reference, obj("dead")]),
            Some(&args(&["-r"], [candidate, obj("dead")])),
            &[],
            None,
        )?;
    }
    suite.link_case("compressed", &args(&["-r"], [obj("compressed"), obj("shared_b")]), None, &[], None)?;
    let start: Vec<_> = std::iter::once(obj("start")).chain(groups.iter().cloned()).collect();
    suite.link_case("executable", &args(&["-e", "_start"], start.clone()), None, &start, None)?;
    suite.link_case("shared", &args(&["-shared"], groups.clone()), None, &groups, None)?;
    let gc = [obj("start"), obj("all"), obj("dead")];
    suite.link_case("gc", &args(&["--gc-sections", "-e", "_start"], gc.clone()), None, &gc, None)?;
    let archive = work.join("types.a");
    let ar = tool("BALD_TEST_CTF_AR", "ar")?;
    checked(Command::new(ar).arg("rcs").arg(&archive).args([obj("all"), obj("dead")]))?;
    suite.link_case(
        "archive-extraction",
        &args(&["-e", "_start"], [obj("start"), archive.clone()]),
        None,
        &[obj("start"), obj("all")],
        None,
    )?;
    suite.link_case("archive-relocatable", &args(&["-r", "-u", "entry"], [archive.clone()]), None, &[], None)?;
    let mut whole = args(&["-r", "--whole-archive"], [archive]);
    whole.extend([OsString::from("--no-whole-archive"), obj("shared_a").into_os_string()]);
    suite.link_case("archive-whole", &whole, None, &[], None)?;
    cross_inputs(&mut suite)?;
    if suite.shim.is_some() {
        suite.rejects_invalid_metadata()?;
    }
    suite.report()
}

pub(super) fn prepare_benchmark(work: &Path) -> Result<()> {
    let gcc = tool("BALD_TEST_CTF_CC", "gcc")?;
    let mut objects = [Vec::new(), Vec::new()];
    for index in 0..100 {
        let input = work.join(format!("unit-{index:03}.c"));
        fs::write(
            &input,
            format!(
                "\nstruct common {{ long value; struct common *next; }};\n\
                 enum state {{ READY = 3, BUSY = 17, DONE = 99 }};\n\
                 struct unit_{index} {{ struct common common; double data[16]; enum state state; }};\n\
                 struct unit_{index} global_{index};\n\
                 long function_{index}(struct common *node, long n) {{\n  return node ? node->value + n + global_{index}.state : n;\n}}\n"
            ),
        )?;
        for (output, (kind, flag)) in objects.iter_mut().zip([("ctf", "-gctf"), ("plain", "-g0")]) {
            let object = work.join(format!("unit-{index:03}-{kind}.o"));
            checked(Command::new(&gcc).args([flag, "-O2", "-fPIC", "-c"]).arg(&input).arg("-o").arg(&object))?;
            output.push(object);
        }
    }
    let compiler = checked(Command::new(gcc).arg("--version"))?;
    let compiler = String::from_utf8_lossy(&compiler.stdout);
    let mut cases = Vec::new();
    for count in [20, 100] {
        for (objects, kind) in objects.iter().zip(["ctf", "plain"]) {
            let name = format!("gcc-{count}-{kind}");
            let output = work.join(format!("{name}.out.o"));
            let options = args(&["-r"], objects[..count].iter().cloned());
            let mut options: Vec<_> = options.iter().map(|option| option.to_string_lossy().into_owned()).collect();
            options.extend(["-o".to_owned(), output.to_string_lossy().into_owned()]);
            fs::write(work.join(format!("{name}.rsp")), options.join("\n") + "\n")?;
            let input_bytes: u64 = objects[..count].iter().map(|path| path.metadata().unwrap().len()).sum();
            cases.push(json!({"name": name, "args": options, "input_bytes": input_bytes}));
        }
    }
    write_json(&work.join("manifest.json"), &json!({"compiler": compiler.lines().next().unwrap(), "cases": cases}))
}
