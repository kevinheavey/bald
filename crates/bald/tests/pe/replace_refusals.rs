use bald_binary_read::endian::{ByteOrder, Le};
use bald_pe_incr_model::Resolved;
use bald_pe_incr_state::state::State;
use bald_test_support_base::bald_executable;
use bald_test_support_drivers::CheckedCommand;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_lld::{Flavor, reference_lld};
use bald_test_support_pe::pe::{
    P, assert_exit_in_prefix, has, header_field, hex, pe_data_directory, pe_section_bytes, read_at_rva, readobj, run,
    stderr, tools,
};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const X64: &str = "x86_64-pc-windows-msvc";

/// An incremental link of `objects` to `<name>.exe`, re-placing allowed.
fn link_to(t: &P, name: &str, objects: &[&Path], extra: &[&str]) -> Output {
    link_command(t, name, objects, extra).checked_output()
}

fn link_command(t: &P, name: &str, objects: &[&Path], extra: &[&str]) -> Command {
    let mut command = Command::new(bald_executable());
    command
        .args(["--no-fork", "--stats", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
        .arg(format!("/out:{}", t.path(&format!("{name}.exe")).display()))
        .args(extra)
        .args(objects)
        .env_remove("BALD_CACHE");
    command
}

fn link(t: &P, objects: &[&Path]) -> Output {
    link_to(t, "app", objects, &[])
}

/// A cacheless full link of the same inputs, to `scratch.exe`.
fn scratch(t: &P, objects: &[&Path], extra: &[&str]) -> PathBuf {
    Command::new(bald_executable())
        .args(["--no-fork", "/incremental", "/entry:entry", "/subsystem:console", "/nodefaultlib"])
        .arg(format!("/out:{}", t.path("scratch.exe").display()))
        .args(extra)
        .args(objects)
        .env("BALD_CACHE", "0")
        .checked_output();
    t.path("scratch.exe")
}

fn patched(out: &Output) -> bool {
    stderr(out).contains("patch-link")
}

fn assert_patched(out: &Output, context: &str) {
    assert!(patched(out), "{context}: {}", stderr(out));
}

fn assert_full(out: &Output, context: &str, reason: &str) {
    assert!(!patched(out) && stderr(out).contains(reason), "{context}: {}", stderr(out));
}

fn cc(t: &P, name: &str, src: &str) -> PathBuf {
    t.cc_flags(X64, name, src, &[])
}

/// The exception table's records: (begin, end, unwind info).
fn exception_records(exe: &Path) -> Vec<(u32, u32, u32)> {
    let (rva, size) = pe_data_directory(exe, 3);
    let table = read_at_rva(exe, u64::from(rva), size as usize);
    table
        .as_chunks::<12>()
        .0
        .iter()
        .map(|r| (Le::get_at::<u32>(r, 0), Le::get_at::<u32>(r, 4), Le::get_at::<u32>(r, 8)))
        .collect()
}

/// A first patch sorts the exception table again; a second, of another
/// object, must not clear its old records by their full-link offsets,
/// which by then hold other objects' records.
#[test]
fn second_patches_keep_other_objects_unwind_records() {
    let Some(t) = P::with_tools() else { return };
    let sink = cc(
        &t,
        "m.c",
        "int fa(int);int fb(int);int sink(int x){return x;}\
         __declspec(noinline) int deep(int x){volatile int k=x;return sink(k)+1;}\
         int entry(void){return fa(3)+fb(3)+deep(1);}",
    );
    let object = |name: &str, n: u32| {
        cc(
            &t,
            &format!("{name}.c"),
            &format!(
                "int sink(int);\
                 __declspec(noinline) int {name}1(int x){{volatile int k=x;for(int i=0;i<{n};i++)k+=i;return sink(k);}}\
                 __declspec(noinline) int {name}2(int x){{volatile int k=x;return sink(k*2+{name}1(x));}}\
                 int f{name}(int x){{volatile int k=x;return sink({name}2(k)+1);}}"
            ),
        )
    };
    let a = object("a", 3);
    let b = object("b", 3);
    let objects: [&Path; 3] = [&sink, &a, &b];
    link(&t, &objects);
    object("b", 40);
    assert_patched(&link(&t, &objects), "first patch");
    object("a", 40);
    assert_patched(&link(&t, &objects), "second patch");
    let records = exception_records(&t.path("app.exe"));
    assert!(records.iter().all(|&(begin, end, unwind)| begin != 0 && end > begin && unwind != 0), "{records:x?}");
    assert!(records.is_sorted(), "{records:x?}");
    let fresh = exception_records(&scratch(&t, &objects, &[]));
    assert_eq!(records.len(), fresh.len(), "{records:x?}\n{fresh:x?}");
}

/// First data uses a virtual reserve or materializes a file-backed section
/// using a reserved header; neither may overwrite existing headers.
#[test]
fn first_data_of_an_image_without_any_is_materialized() {
    let Some(t) = P::with_tools() else { return };
    let main = cc(&t, "m.c", "int f(int);int entry(void){return f(3)+f(4);}");
    let a = cc(&t, "a.c", "int f(int x){return x+1;}");
    link(&t, &[&main, &a]);
    for (source, what) in [
        ("static int tab[4]={11,22,33,44};int f(int x){tab[x&3]+=x;return x+tab[x&3];}", ".data"),
        ("static int tab[64];int f(int x){tab[x&3]+=x;return x+tab[x&3];}", ".bss"),
    ] {
        cc(&t, "a.c", "int f(int x){return x+1;}");
        link(&t, &[&main, &a]);
        cc(&t, "a.c", source);
        let out = link(&t, &[&main, &a]);
        assert_patched(&out, what);
        let image = fs::read(t.path("app.exe")).unwrap();
        assert_eq!(&image[..2], b"MZ", "{what}");
        let sections = readobj(&["--sections"], &t.path("app.exe"));
        assert!(sections.contains("Name: .data "), "{what}: {sections}");
        assert!(!sections.contains("Name: .bss "), "{what}: {sections}");
    }
}

/// A changed object's directives (exports, aliases) are the full link's
/// to apply: the re-placing patch would drop them.
#[test]
fn changed_directives_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let main = cc(
        &t,
        "m.c",
        "int f(int);int hook_a(void){return 100;}int hook_b(void){return 200;}\
         int entry(void){return f(3);}",
    );
    let alias = |target: &str| {
        cc(
            &t,
            "a.c",
            &format!(
                "int hook(void);\n#pragma comment(linker, \"/alternatename:hook={target}\")\n\
                 int f(int x){{return x+hook();}}"
            ),
        )
    };
    let a = alias("hook_a");
    link(&t, &[&main, &a]);
    alias("hook_b");
    assert_full(&link(&t, &[&main, &a]), "alias", "directives changed");

    let t = P::new();
    let main = cc(&t, "m.c", "int f(int);int entry(void){return f(3);}");
    let a = cc(&t, "a.c", "int f(int x){return x+1;}int h(int x){return x+2;}");
    link(&t, &[&main, &a]);
    cc(&t, "a.c", "int f(int x){return x+1;}__declspec(dllexport) int h(int x){return x+2;}");
    assert_full(&link(&t, &[&main, &a]), "export", "exports changed");
    let exports = readobj(&["--coff-exports"], &t.path("app.exe"));
    assert!(exports.contains("Name: h"), "{exports}");
}

/// An archive member a full link would no longer pull in takes its
/// exports and static initializers with it, so a patch that leaves it
/// unreferenced links in full.
#[test]
fn members_no_longer_needed_link_in_full() {
    skip_unless!(tools());
    let cases = [
        ("export", "__declspec(dllexport) int g(int x){return x+2;}"),
        (
            "initializer",
            "extern int counter;static void init(void){counter+=100;}\n\
             #pragma section(\".CRT$XCU\", read)\n\
             __declspec(allocate(\".CRT$XCU\")) void (*init_ptr)(void)=init;\n\
             int g(int x){return x+2;}",
        ),
    ];
    for (case, provider) in cases {
        let t = P::new();
        let main = cc(&t, "m.c", "int f(int);int counter;int entry(void){return f(3);}");
        let caller = |body: &str| cc(&t, "a.c", &format!("int g(int);int f(int x){{{body}}}"));
        let a = caller("return g(x)+1;");
        let lib = t.llvm_ar("lib.a", &[&cc(&t, "b.c", provider)]);
        let inputs: [&Path; 3] = [&main, &a, &lib];
        link(&t, &inputs);
        caller("return g(x)+5;");
        assert_patched(&link(&t, &inputs), case);
        caller("return x+7;");
        assert_full(&link(&t, &inputs), case, "no longer");
        let app = fs::read(t.path("app.exe")).unwrap();
        let fresh = fs::read(scratch(&t, &inputs, &[])).unwrap();
        assert_eq!(app.len(), fresh.len(), "{case}");
        let exports = readobj(&["--coff-exports"], &t.path("app.exe"));
        assert!(!exports.contains("Name: g"), "{case}: {exports}");
    }
}

/// A member's last references may go in separate patches, or there may be
/// more of them than a few: the patch that leaves it unreferenced still
/// links in full.
#[test]
fn members_left_unneeded_by_several_patches_link_in_full() {
    skip_unless!(tools());
    let cases = [
        ("export", "__declspec(dllexport) int g(int x){return x+2;}"),
        (
            "initializer",
            "extern int counter;static void init(void){counter+=100;}\n\
             #pragma section(\".CRT$XCU\", read)\n\
             __declspec(allocate(\".CRT$XCU\")) void (*init_ptr)(void)=init;\n\
             int g(int x){return x+2;}",
        ),
    ];
    for (case, provider) in cases {
        for callers in [2, 17] {
            let context = format!("{case}, {callers} callers");
            let t = P::new();
            let calls: String = (0..callers).map(|i| format!("+f{i}(3)")).collect();
            let decls: String = (0..callers).map(|i| format!("int f{i}(int);")).collect();
            let main = cc(&t, "m.c", &format!("{decls}int counter;int entry(void){{return counter{calls};}}"));
            let caller =
                |i: usize, body: &str| cc(&t, &format!("a{i}.c"), &format!("int g(int);int f{i}(int x){{{body}}}"));
            let mut inputs: Vec<PathBuf> = vec![main];
            inputs.extend((0..callers).map(|i| caller(i, "return g(x)+1;")));
            inputs.push(t.llvm_ar("lib.a", &[&cc(&t, "b.c", provider)]));
            let inputs: Vec<&Path> = inputs.iter().map(PathBuf::as_path).collect();
            link(&t, &inputs);
            // Two callers drop theirs one patch at a time; many, all at once.
            if callers == 2 {
                caller(0, "return x+7;");
                assert_patched(&link(&t, &inputs), &context);
                caller(1, "return x+7;");
            } else {
                (0..callers).for_each(|i| drop(caller(i, "return x+7;")));
            }
            assert_full(&link(&t, &inputs), &context, "no longer");
            let app = fs::read(t.path("app.exe")).unwrap();
            let fresh = fs::read(scratch(&t, &inputs, &[])).unwrap();
            assert_eq!(app.len(), fresh.len(), "{context}");
            let exports = readobj(&["--coff-exports"], &t.path("app.exe"));
            assert!(!exports.contains("Name: g"), "{context}: {exports}");
        }
    }
}

/// Growing and shrinking a grouped table may reflow its complete registry,
/// but every live entry must remain between its begin/end markers.
#[test]
fn grouped_table_entries_stay_between_their_markers() {
    let Some(t) = P::with_tools() else { return };
    let main = cc(
        &t,
        "m.c",
        "#pragma section(\".rdata$reg$a\", read)\n#pragma section(\".rdata$reg$z\", read)\n\
         __declspec(allocate(\".rdata$reg$a\")) const int reg_start = 0;\n\
         __declspec(allocate(\".rdata$reg$z\")) const int reg_end = 0;\n\
         int entry(void){int n=0;for(const volatile int*p=&reg_start+1;p<&reg_end;p++)n+=*p!=0;return n;}",
    );
    let entries = |n: usize| {
        let mut source = String::from("#pragma section(\".rdata$reg$m\", read)\n");
        for i in 1..=n {
            source.push_str(&format!("__declspec(allocate(\".rdata$reg$m\")) const int e{i} = {i};\n"));
        }
        source.push_str("int keep(void){return e1;}\n");
        cc(&t, "a.c", &source)
    };
    let a = entries(2);
    link(&t, &[&main, &a]);
    for count in [40, 1, 12] {
        entries(count);
        assert_patched(&link(&t, &[&main, &a]), "reflowed table entries");
        let bytes = fs::read(t.cache_dir("app.exe").join("app.exe.bald-cache.pe-incr")).unwrap();
        let state = State::decode(&bytes).unwrap();
        let rva = |name: &[u8]| match state.resolve(name) {
            Some(Resolved::Address(rva) | Resolved::Defined { rva, .. }) => rva,
            value => panic!("missing {}: {value:?}", String::from_utf8_lossy(name)),
        };
        let (start, end) = (rva(b"reg_start"), rva(b"reg_end"));
        assert!(end >= start + 4, "reversed registry markers");
        let live = read_at_rva(&t.path("app.exe"), start + 4, (end - start - 4) as usize);
        let values = |bytes: &[u8]| {
            bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|word| Le::get_at::<u32>(word, 0))
                .filter(|&value| value != 0)
                .collect::<Vec<_>>()
        };
        let expected: Vec<_> = (1..=count as u32).collect();
        assert_eq!(values(&live), expected, "all entries remain between markers");
        let fresh = scratch(&t, &[&main, &a], &[]);
        for image in [t.path("app.exe"), fresh] {
            // Incremental slots may contain zero padding; no retired or extra
            // entry may survive outside the live table after a shrink.
            assert_eq!(values(&pe_section_bytes(&image, b".rdata")), expected);
            assert_exit_in_prefix(&image, &t.path("wine-grouped-table"), count as i32);
        }
        assert!(stderr(&link(&t, &[&main, &a])).contains("null-link"));
    }
}

/// A re-placing state left from an earlier link (a full link that failed
/// to replace it) does not describe the output, and is not used.
#[test]
fn stale_re_placing_states_are_refused() {
    let Some(t) = P::with_tools() else { return };
    let main = cc(&t, "m.c", "int f(int);int entry(void){return f(3);}");
    let pad = cc(&t, "pad.c", "int pad(int x){volatile int k=x;for(int i=0;i<9;i++)k+=i*x;return k;}");
    let a = cc(&t, "a.c", "int f(int x){return x+1;}");
    link(&t, &[&main, &a]);
    let (state, check) = (
        t.cache_dir("app.exe").join("app.exe.bald-cache.pe-incr"),
        t.cache_dir("app.exe").join("app.exe.bald-cache.pe-incr-check"),
    );
    let (old, old_check) = (fs::read(&state).unwrap(), fs::read(&check).unwrap());
    link(&t, &[&pad, &main, &a]);
    // Restored whole, its checksum with it: only the generation tells.
    fs::write(&state, old).unwrap();
    fs::write(&check, old_check).unwrap();
    cc(&t, "a.c", "int f(int x){return x+8;}");
    // The in-place patch, whose snapshot proves the output, may still apply.
    let out = link(&t, &[&pad, &main, &a]);
    assert!(stderr(&out).contains("the re-placing state belongs to another cache generation"), "{}", stderr(&out));
}

/// A name a patch's object stops defining loses its PDB public symbol.
#[test]
fn removed_names_lose_their_public_symbols() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let pdb = format!("/pdb:{}", t.path("app.pdb").display());
    let extra = ["/debug:full", pdb.as_str()];
    let flags = ["-g", "-gcodeview", "-O0"];
    let main = t.cc_flags(X64, "m.c", "int f(int);int entry(void){return f(3);}", &flags);
    let a = t.cc_flags(X64, "a.c", "int f(int x){return x+1;}int unused_name(int x){return x*3;}", &flags);
    link_to(&t, "app", &[&main, &a], &extra);
    t.cc_flags(X64, "a.c", "int f(int x){return x+2;}", &flags);
    assert_patched(&link_to(&t, "app", &[&main, &a], &extra), "removed name");
    let publics = Command::new("llvm-pdbutil").args(["dump", "-publics"]).arg(t.path("app.pdb")).checked_output();
    let publics = String::from_utf8_lossy(&publics.stdout);
    assert!(publics.contains("`f`"), "{publics}");
    assert!(!publics.contains("unused_name"), "{publics}");
}

/// Clang declares a class's `??_E` a weak alias in each object that uses it,
/// which may be the changed object alone.
#[test]
fn patched_objects_keep_the_publics_of_their_weak_aliases() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let pdb = format!("/pdb:{}", t.path("app.pdb").display());
    let extra = ["/debug:full", pdb.as_str()];
    let main = t.cc("m.s", ".globl entry\nentry: call real\n call f\n ret\n.globl real\nreal: movl $7, %eax\n ret\n");
    let source = |code: &str| format!(".globl f\nf: {code}\n call al\n ret\n.weak al\n.set al, real\n");
    let a = t.cc("a.s", &source("nop"));
    link_to(&t, "app", &[&main, &a], &extra);
    t.cc("a.s", &source("addl $1, %eax\n addl $2, %eax"));
    assert_patched(&link_to(&t, "app", &[&main, &a], &extra), "weak alias");
    let publics = Command::new("llvm-pdbutil").args(["dump", "-publics"]).arg(t.path("app.pdb")).checked_output();
    let publics = String::from_utf8_lossy(&publics.stdout);
    assert!(publics.contains("`al`"), "{publics}");
}

/// In a GNU-style link a patch's new public in code is a PDB function even
/// without the COFF function type, as the full link's are (GNU ld's
/// `--pdb` rule).
#[test]
fn gnu_style_patches_flag_code_publics_as_functions() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let pdb = t.path("app.pdb");
    let link = || {
        Command::new(bald_executable())
            .args(["--no-fork", "--stats", "-m", "i386pep", "--incremental"])
            .args(["-e", "entry", "-o"])
            .arg(t.path("app.exe"))
            .arg(format!("--pdb={}", pdb.display()))
            .args([t.path("m.o"), t.path("a.o")])
            .env_remove("BALD_CACHE")
            .checked_output()
    };
    let flags = ["-g", "-gcodeview", "-O0", "-c", "-o"];
    let compile = |name: &str, src: &str| {
        fs::write(t.path(&format!("{name}.c")), src).unwrap();
        Command::new("clang")
            .args(["--target=x86_64-w64-mingw32"])
            .args(flags)
            .arg(t.path(&format!("{name}.o")))
            .arg(t.path(&format!("{name}.c")))
            .checked_output();
    };
    compile("m", "int f(int);int entry(void){return f(3);}");
    compile("a", "int f(int x){return x+1;}");
    link();
    compile("a", "int f(int x){return x+2;}\n__asm__(\".text\\n.globl untyped\\nuntyped: ret\\n\");");
    assert_patched(&link(), "new untyped name");
    let publics = Command::new("llvm-pdbutil").args(["dump", "-publics"]).arg(&pdb).checked_output();
    let publics = String::from_utf8_lossy(&publics.stdout);
    let lines: Vec<&str> = publics.lines().map(str::trim).collect();
    let at = lines.iter().position(|line| line.ends_with("`untyped`")).unwrap_or_else(|| panic!("{publics}"));
    assert!(lines[at + 1].starts_with("flags = function"), "{publics}");
}

/// The PDB of a MinGW link with LLD's rules, `ld.lld -m i386pep --pdb=`,
/// has no `S_COFFGROUP`s and flags only publics with the COFF function type
/// as functions, in a full link and after a patch, as LLD's does.
#[test]
fn lld_mingw_pdbs_stay_lld_ones_when_patched() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let dump = |command: &mut Command, name: &str, what: &str| {
        let pdb = t.path(&format!("{name}.pdb"));
        let out = command
            .args(["-m", "i386pep", "-e", "entry", "-o"])
            .arg(t.path(&format!("{name}.exe")))
            .arg(format!("--pdb={}", pdb.display()))
            .args([t.path("m.o"), t.path("a.o")])
            .env_remove("BALD_CACHE")
            .checked_output();
        let text = Command::new("llvm-pdbutil").args(["dump", what]).arg(&pdb).checked_output();
        (out, String::from_utf8_lossy(&text.stdout).into_owned())
    };
    let bald = |args: &[&str]| {
        let mut command = Command::new(bald_executable());
        command.args(["--flavor", "ld.lld", "--no-fork", "--stats"]).args(args);
        command
    };
    let compile = |name: &str, src: &str| {
        fs::write(t.path(&format!("{name}.c")), src).unwrap();
        Command::new("clang")
            .args(["--target=x86_64-w64-mingw32", "-g", "-gcodeview", "-O0", "-c", "-o"])
            .arg(t.path(&format!("{name}.o")))
            .arg(t.path(&format!("{name}.c")))
            .checked_output();
    };
    let untyped = |publics: &str| {
        let lines: Vec<&str> = publics.lines().map(str::trim).collect();
        let at = lines.iter().position(|line| line.ends_with("`untyped`")).unwrap_or_else(|| panic!("{publics}"));
        lines[at + 1].split(',').next().unwrap().to_owned()
    };
    compile("m", "int f(int);int entry(void){return f(3);}");
    compile("a", "int f(int x){return x+1;}");
    let (_, symbols) = dump(&mut bald(&["--incremental"]), "app", "-symbols");
    assert!(symbols.contains("S_SECTION") && !symbols.contains("S_COFFGROUP"), "{symbols}");
    compile("a", "int f(int x){return x+2;}\n__asm__(\".text\\n.globl untyped\\nuntyped: ret\\n\");");
    let (out, publics) = dump(&mut bald(&["--incremental"]), "app", "-publics");
    assert_patched(&out, "new untyped name");
    assert_eq!(untyped(&publics), "flags = none");
    let symbols = Command::new("llvm-pdbutil").args(["dump", "-symbols"]).arg(t.path("app.pdb")).checked_output();
    assert!(!String::from_utf8_lossy(&symbols.stdout).contains("S_COFFGROUP"));
    let lld = || reference_lld(Flavor::LdLld);
    assert_eq!(untyped(&dump(&mut lld(), "lld", "-publics").1), "flags = none");
    assert!(!dump(&mut lld(), "lld", "-symbols").1.contains("S_COFFGROUP"));
}

/// Whole section names, which an executable's headers cut to eight bytes,
/// in the PDB's `S_SECTION`s, as lld-link writes them, and in a patched one.
#[test]
fn pdb_section_records_have_whole_names() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let object = |value: u32| {
        t.cc_flags(
            X64,
            "a.c",
            &format!(
                "#pragma section(\".longname1$a\", read)\n#pragma section(\".longname2\", read)\n\
                 __declspec(allocate(\".longname1$a\")) const int p = 4;\n\
                 __declspec(allocate(\".longname2\")) const int q = 5;\n\
                 int entry(void) {{ return p + q + {value}; }}\n"
            ),
            &["-g", "-gcodeview", "-fms-extensions"],
        )
    };
    let names = |exe: &str| {
        let pdb = t.path(&format!("{exe}.pdb"));
        let out = Command::new("llvm-pdbutil").args(["dump", "-symbols"]).arg(pdb).checked_output();
        let mut names: Vec<String> = String::from_utf8_lossy(&out.stdout)
            .lines()
            .filter(|line| line.contains("S_SECTION") && line.contains(".long"))
            .map(|line| line.split('`').nth(1).unwrap().to_owned())
            .collect();
        names.sort();
        names
    };
    let expected = [".longname1", ".longname2"];
    link_to(&t, "app", &[&object(1)], &["/debug"]);
    assert_eq!(names("app"), expected);
    assert_patched(&link_to(&t, "app", &[&object(200)], &["/debug"]), "edited code");
    assert_eq!(names("app"), expected);
}

/// A patch that drops `.reloc` (its object's last absolute pointer goes)
/// drops it from the PDB's section headers, section map and `* Linker *`
/// sections too, as a full link leaves them.
#[test]
fn patches_that_drop_reloc_drop_it_from_the_pdb() {
    let Some(t) = P::with_extra_tools(&["llvm-pdbutil"]) else { return };
    let pdb = format!("/pdb:{}", t.path("app.pdb").display());
    let extra = ["/debug:full", pdb.as_str()];
    let flags = ["-g", "-gcodeview", "-O0"];
    let a = t.cc_flags(X64, "a.c", "int x = 5; int *px = &x; int entry(void){return *px;}", &flags);
    link_to(&t, "app", &[&a], &extra);
    t.cc_flags(X64, "a.c", "int x = 5; int entry(void){return x;}", &flags);
    assert_patched(&link_to(&t, "app", &[&a], &extra), "dropped .reloc");
    let image = readobj(&["--sections"], &t.path("app.exe"));
    assert!(!image.contains("Name: .reloc"), "{image}");
    let count = image.matches("Name: ").count();
    let dump = Command::new("llvm-pdbutil")
        .args(["dump", "-section-headers", "-section-map", "-symbols"])
        .arg(t.path("app.pdb"))
        .checked_output();
    let dump = String::from_utf8_lossy(&dump.stdout);
    assert!(!dump.contains(".reloc"), "{dump}");
    assert_eq!(dump.matches("S_SECTION").count(), count, "{dump}");
    // One map entry per section, and the absolute one.
    assert_eq!(dump.matches("  Section 00").count(), count + 1, "{dump}");
}

/// GNU-style constructors (`.ctors`) are a member's initializers too: a
/// patch that leaves the member unneeded links in full, as GNU ld no
/// longer pulls the member in nor lists its constructor. A patch of an
/// object with a constructor keeps its entry in the list.
#[test]
fn gnu_style_members_with_constructors_link_in_full_when_unneeded() {
    let Some(t) = P::with_tools() else { return };
    let link = |inputs: &[&str]| {
        Command::new(bald_executable())
            .args(["--no-fork", "--stats", "-m", "i386pep", "--incremental"])
            .args(["-e", "entry", "-o"])
            .arg(t.path("app.exe"))
            .args(inputs.iter().map(|name| t.path(name)))
            .env_remove("BALD_CACHE")
            .checked_output()
    };
    let compile = |name: &str, src: &str| compile_mingw(&t, name, src);
    let ctor = |name: &str, n: u32| {
        format!(
            "extern int counter;__attribute__((constructor)) static void {name}_init(void)\
             {{counter+={n};}}"
        )
    };
    compile("m", "int f(int);int counter;int entry(void){return f(3)+counter;}");
    compile("c", &format!("{}int h(int x){{return x+2;}}", ctor("c", 1000)));
    compile("a", "int g(int);int f(int x){return g(x)+1;}");
    compile("b", &format!("{}int g(int x){{return x+2;}}", ctor("b", 100)));
    t.llvm_ar("lib.a", &[&t.path("b.o")]);
    let inputs = ["c.o", "m.o", "a.o", "lib.a"];
    link(&inputs);
    compile("c", &format!("{}int h(int x){{return x+3;}}", ctor("c", 2000)));
    assert_patched(&link(&inputs), "edited constructor");
    compile("a", "int f(int x){return x+7;}");
    assert_full(&link(&inputs), "unneeded member", "no longer");
    // Only c.o's constructor is left.
    let sections = readobj(&["--sections"], &t.path("app.exe"));
    assert!(!sections.contains("Name: .ctors"), "{sections}");
    let image = t.path("app.exe");
    let symbols = run(Command::new("llvm-nm").arg(&image));
    let address = symbols
        .lines()
        .find_map(|line| {
            line.strip_suffix(" __CTOR_LIST__")
                .and_then(|row| u64::from_str_radix(row.split_whitespace().next()?, 16).ok())
        })
        .expect("GNU constructor list");
    let list = read_at_rva(&image, address - hex(&header_field(&image, "ImageBase")), 24);
    let words: Vec<_> = list.as_chunks::<8>().0.iter().map(|word| u64::from_le_bytes(*word)).collect();
    assert_eq!(words[0], u64::MAX);
    assert_ne!(words[1], 0);
    assert_eq!(words[2], 0, "only c.o's constructor remains");
}

/// In a GNU-style link a strong reference pulls an archive member past a
/// weak external's default, and the member's definition wins for every
/// reference (GNU ld): a patch that adds the first strong reference
/// links in full rather than binding it to the default.
#[test]
fn gnu_style_strong_references_to_weak_defaults_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let link = |out: &str, cache: Option<&str>| {
        let mut command = Command::new(bald_executable());
        command
            .args(["--no-fork", "--stats", "-m", "i386pep", "--incremental"])
            .args(["-e", "entry", "-o"])
            .arg(t.path(out))
            .args(["m.o", "wdef.o", "lib.a"].map(|name| t.path(name)));
        match cache {
            Some(cache) => command.env("BALD_CACHE", cache),
            None => command.env_remove("BALD_CACHE"),
        };
        command.checked_output()
    };
    let compile = |name: &str, src: &str| compile_mingw(&t, name, src);
    compile("mem", "int chosen(void) { return 7; }");
    compile("wdef", "__attribute__((weak)) int chosen(void) { return 1; } int w(void) { return chosen(); }");
    t.llvm_ar("lib.a", &[&t.path("mem.o")]);
    compile("m", "int w(void); int entry(void) { return w()*3; }");
    link("app.exe", None);
    compile("m", "int w(void); int chosen(void); int entry(void) { return w()*3 + chosen(); }");
    assert_full(&link("app.exe", None), "strong reference", "weak external");
    link("fresh.exe", Some("0"));
    let app = fs::read(t.path("app.exe")).unwrap();
    assert!(app == fs::read(t.path("fresh.exe")).unwrap());
}

/// A library's member that only defines a name weakly does not end GNU ld's
/// search, so the first reference to the name can load another one as well.
#[test]
fn references_to_a_library_name_defined_weakly_first_match_a_full_link() {
    let Some(t) = P::with_tools() else { return };
    let link = |out: &str, cache: Option<&str>| {
        let mut command = Command::new(bald_executable());
        command
            .args(["--no-fork", "--stats", "-m", "i386pep", "--incremental"])
            .args(["-e", "entry", "-o"])
            .arg(t.path(out))
            .args(["m.o", "other.o", "lib.a"].map(|name| t.path(name)));
        match cache {
            Some(cache) => command.env("BALD_CACHE", cache),
            None => command.env_remove("BALD_CACHE"),
        };
        command.checked_output()
    };
    let compile = |name: &str, src: &str| compile_mingw(&t, name, src);
    compile("weak", "__attribute__((weak)) int chosen(void) { return 1; }");
    compile("strong", "int chosen(void) { return 7; }");
    compile("other", "int other(void) { return 5; }");
    t.llvm_ar("lib.a", &[&t.path("weak.o"), &t.path("strong.o")]);
    compile("m", "int other(void); int entry(void) { return other()*3; }");
    link("app.exe", None);
    compile("m", "int other(void); int chosen(void); int entry(void) { return other()*3 + chosen(); }");
    link("app.exe", None);
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine"), 22);
    link("fresh.exe", Some("0"));
    assert_exit_in_prefix(&t.path("fresh.exe"), &t.path("wine"), 22);
}

/// GNU `--defsym name=target` redirects references to `name` even where an
/// object defines it, which a patch reading a changed object would bind to.
#[test]
fn gnu_defsym_aliases_an_object_defines_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let gnu = |out: &str, cache: bool| {
        let mut command = Command::new(bald_executable());
        command
            .args(["--no-fork", "-m", "i386pep", "-e", "entry", "--incremental", "--stats", "--defsym=name=target"])
            .arg("-o")
            .arg(t.path(out))
            .args(["entry.o", "target.o", "other.o"].map(|name| t.path(name)))
            .env_remove("BALD_CACHE");
        if !cache {
            command.env("BALD_CACHE", "0");
        }
        command.checked_output()
    };
    let entry = |step: u32| {
        let src = format!(
            "extern __attribute__((visibility(\"hidden\"))) int name; int *entry(void) {{ return &name + {step}; }}"
        );
        compile_mingw(&t, "entry", &src);
    };
    compile_mingw(&t, "target", "int target = 0x1111;");
    for (other, full) in [("int name = 0x2222;", true), ("int unrelated = 0x2222;", false)] {
        compile_mingw(&t, "other", other);
        entry(0);
        gnu("app.exe", true);
        entry(1);
        let out = gnu("app.exe", true);
        gnu("scratch.exe", false);
        if full {
            assert_full(&out, other, "--defsym");
        } else {
            assert_patched(&out, other);
        }
        // Each image's entry returns the address of `target`, one int past it.
        for image in ["app.exe", "scratch.exe"] {
            assert_eq!(returned_int(&t.path(image)), 0x1111, "{image}: {other}");
        }
    }
}

/// The int before the address `lea`d into RAX by the entry point.
fn returned_int(exe: &Path) -> u32 {
    let mut at = hex(&header_field(exe, "AddressOfEntryPoint"));
    // A patch leaves a jump where it moved the entry's code from.
    let mut code = read_at_rva(exe, at, 7);
    if code[0] == 0xe9 {
        at = at.wrapping_add(5).wrapping_add_signed(i64::from(Le::get_at::<i32>(&code, 1)));
        code = read_at_rva(exe, at, 7);
    }
    assert_eq!(code[..3], [0x48, 0x8d, 0x05], "{code:x?}");
    let address = (at + 7).wrapping_add_signed(i64::from(Le::get_at::<i32>(&code, 3)));
    Le::get_at::<u32>(&read_at_rva(exe, address - 4, 4), 0)
}

/// A DLL's entry point is optional: an edit of a DLL without one, under
/// /NOENTRY or with its entry symbol undefined, is patched, and only an
/// edit that defines the missing entry links in full, which points the
/// header at it as GNU ld does.
#[test]
fn dlls_without_an_entry_point_are_patched() {
    let Some(t) = P::with_tools() else { return };
    let run = |args: &[&str], objects: &[PathBuf]| {
        Command::new(bald_executable())
            .args(["--no-fork", "--stats"])
            .args(args)
            .args(objects)
            .env_remove("BALD_CACHE")
            .checked_output()
    };
    let out = t.path("noentry.dll");
    let link = |a: &[PathBuf]| {
        let out = format!("/out:{}", out.display());
        let args = ["/dll", "/noentry", "/incremental", "/export:g"];
        run(&[&args[..], &["/nodefaultlib", &out]].concat(), a)
    };
    let a = vec![cc(&t, "a.c", "int g(int x){return x+1;}")];
    link(&a);
    cc(&t, "a.c", "int g(int x){return x+2;}");
    assert_patched(&link(&a), "/noentry");
    let mingw = |src: &str| {
        fs::write(t.path("m.c"), src).unwrap();
        Command::new("clang")
            .args(["--target=x86_64-w64-mingw32", "-O1", "-c", "-o"])
            .arg(t.path("m.o"))
            .arg(t.path("m.c"))
            .checked_output();
        vec![t.path("m.o")]
    };
    let dll = t.path("gnu.dll");
    let gnu = |m: &[PathBuf]| {
        let dll = dll.to_str().unwrap();
        let args = ["-m", "i386pep", "--shared", "--incremental", "-o", dll];
        run(&[&args[..], &["-e", "DllMainCRTStartup"]].concat(), m)
    };
    gnu(&mingw("int g(int x){return x+1;}"));
    assert_patched(&gnu(&mingw("int g(int x){return x+2;}")), "missing entry");
    let m = mingw(
        "int g(int x){return x+2;}\
         int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}",
    );
    assert_full(&gnu(&m), "defined entry", "entry point the image lacks");
    let headers = readobj(&["--file-headers"], &dll);
    assert!(!headers.contains("AddressOfEntryPoint: 0x0\n"), "{headers}");
}

/// Whether a changed object's weak alias names a member's definition is
/// asked of where objects lie now: a member the same patch moved earlier
/// owns its new place, not the object whose old slot it took.
#[test]
fn weak_aliases_of_a_member_moved_by_the_same_patch_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let cc = |name: &str, src: &str| t.cc_flags(X64, name, src, &["-ffunction-sections"]);
    let main = cc("m.c", "int f(int);int k(int);int entry(void){return f(3)*k(2);}");
    let caller = |n: u32| cc("a.c", &format!("int g(int);int f(int x){{return g(x)*{n};}}"));
    let members = |g: &str, d: &str| {
        let _ = fs::remove_file(t.path("lib.a"));
        t.llvm_ar("lib.a", &[&cc("b.c", g), &cc("d.c", d)])
    };
    let a = caller(2);
    let lib = members("int g(int x){return x+2;}", "int k(int x){return x+5;}");
    let inputs: [&Path; 3] = [&main, &a, &lib];
    link(&t, &inputs);
    // g, which only a.obj calls, outgrows its slot and moves; d.obj, laid
    // out after it, gives g a weak alias.
    caller(3);
    members(
        "int g(int x){__asm__ volatile(\".fill 8192,1,0x90\"); return x+2;}",
        "int k(int x){return x+5;} __attribute__((weak)) int g(int x){return 100;}",
    );
    // The added provider changes the index proof, so selection now declines
    // before either member moves or the weak-alias ownership check runs.
    assert_full(&link(&t, &inputs), "alias", "may now select different members");
}

/// lld-link warns of each object that imports a symbol the link defines
/// (LNK4217): a patch that adds such a reference links in full, which
/// warns of it; one that keeps a reference the full link warned of is
/// patched.
#[test]
fn new_references_to_local_imports_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let [main, a, c] = local_import_objects(&t);
    let import = "__declspec(dllimport) extern int val;";
    let inputs: [&Path; 3] = [&main, &a, &c];
    let warning = |file: &Path| {
        format!("{}: locally defined symbol imported: val (defined in {}) [LNK4217]", file.display(), main.display())
    };
    let out = stderr(&link(&t, &inputs));
    assert!(out.contains(&warning(&a)), "{out}");
    cc(&t, "a.c", &format!("{import}int f(int x){{return val+x+3;}}"));
    assert_patched(&link(&t, &inputs), "kept reference");
    cc(&t, "c.c", &format!("{import}int h(int x){{return val+x+1;}}"));
    let out = link(&t, &inputs);
    assert_full(&out, "new reference", "LNK4217");
    assert!(stderr(&out).contains(&warning(&c)), "{}", stderr(&out));
}

/// Retire an import on its last use, keeping the DLL and its other
/// imports. The references can disappear in one patch or several.
/// `dropped_uses` covers dropping the last import from a DLL.
#[test]
fn imports_retire_after_their_last_caller_while_the_dll_is_used() {
    skip_unless!(tools());
    for callers in [2, 17] {
        let context = format!("{callers} callers");
        let t = P::new();
        let Some(lib) = t.import_lib("other", &["ext_a", "ext_b"]) else {
            return;
        };
        let calls: String = (0..callers).map(|i| format!("+f{i}(3)")).collect();
        let decls: String = (0..callers).map(|i| format!("int f{i}(int);")).collect();
        let main = cc(&t, "m.c", &format!("{decls}int entry(void){{return 0{calls};}}"));
        let caller = |i: usize, body: &str| {
            let decls = "__declspec(dllimport) int ext_a(int);__declspec(dllimport) int ext_b(int);";
            cc(&t, &format!("a{i}.c"), &format!("{decls}int f{i}(int x){{{body}}}"))
        };
        let mut inputs: Vec<PathBuf> = vec![main];
        inputs.extend((0..callers).map(|i| caller(i, "return ext_a(x)*ext_b(x);")));
        inputs.push(lib);
        let inputs: Vec<&Path> = inputs.iter().map(PathBuf::as_path).collect();
        link(&t, &inputs);
        let imports = |path: &Path| {
            let dump = readobj(&["--coff-imports"], path);
            assert!(dump.contains("other.dll") && dump.contains("ext_a"), "{context}: {dump}");
            dump.lines().filter(|line| line.contains("Symbol:")).map(str::to_owned).collect::<Vec<_>>()
        };
        let image = t.path("app.exe");
        let drop_b = "return ext_a(x)*3;";
        if callers == 2 {
            caller(0, drop_b);
            assert_patched(&link(&t, &inputs), &context);
            assert!(imports(&image).iter().any(|symbol| symbol.contains("ext_b")), "{context}");
            caller(1, drop_b);
        } else {
            (0..callers).for_each(|i| drop(caller(i, drop_b)));
        }
        assert_patched(&link(&t, &inputs), &context);
        let patched = imports(&image);
        assert!(!patched.iter().any(|symbol| symbol.contains("ext_b")), "{context}: {patched:?}");
        assert_eq!(patched, imports(&scratch(&t, &inputs, &[])), "{context}");
    }
}

/// A relink that does not link in full prints the full link's warnings
/// that still hold, as lld-link prints them on every link: LNK4217 for an
/// unchanged object, and for a changed one while it still imports the
/// symbol. A patch that drops the reference drops the warning, for later
/// relinks too.
#[test]
fn relinks_print_the_full_links_warnings() {
    let Some(t) = P::with_tools() else { return };
    let [main, a, c] = local_import_objects(&t);
    let import = "__declspec(dllimport) extern int val;";
    let inputs: [&Path; 3] = [&main, &a, &c];
    let warning =
        format!("{}: locally defined symbol imported: val (defined in {}) [LNK4217]", a.display(), main.display());
    let warns = |out: &Output| stderr(out).matches(&warning).count();
    assert_eq!(warns(&link(&t, &inputs)), 1);
    let out = link(&t, &inputs);
    assert!(stderr(&out).contains("null-link"), "{}", stderr(&out));
    assert_eq!(warns(&out), 1, "null link");
    cc(&t, "c.c", "int h(int x){return x+2;}");
    let out = link(&t, &inputs);
    assert_patched(&out, "other object");
    assert_eq!(warns(&out), 1, "other object");
    cc(&t, "a.c", &format!("{import}int f(int x){{return val+x+3;}}"));
    let out = link(&t, &inputs);
    assert_patched(&out, "kept reference");
    assert_eq!(warns(&out), 1, "kept reference");
    cc(&t, "a.c", "extern int val;int f(int x){return val+x+3;}");
    let out = link(&t, &inputs);
    assert_eq!(warns(&out), 0, "dropped reference: {}", stderr(&out));
    assert_eq!(warns(&link(&t, &inputs)), 0, "null link after the drop");
}

/// lld-link makes a local import's pointer only while something imports
/// the symbol: a patch that drops the last such reference links in full,
/// rather than keep the pointer.
#[test]
fn local_imports_left_unreferenced_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let main = cc(&t, "m.c", "int val=42;int f(int);int entry(void){return f(1);}");
    let a = cc(&t, "a.c", "__declspec(dllimport) extern int val;int f(int x){return val+x;}");
    let inputs: [&Path; 2] = [&main, &a];
    link(&t, &inputs);
    cc(&t, "a.c", "extern int val;int f(int x){return val+x+3;}");
    assert_full(&link(&t, &inputs), "dropped", "a local import would no longer");
    let app = fs::read(t.path("app.exe")).unwrap();
    assert!(app == fs::read(scratch(&t, &inputs, &[])).unwrap());
}

/// Under /IGNORE:4217 no local import warns, in a full link or a relink:
/// a patch that adds such a reference is patched, and prints nothing.
#[test]
fn ignored_local_import_warnings_stay_ignored_on_relinks() {
    let Some(t) = P::with_tools() else { return };
    let [main, a, c] = local_import_objects(&t);
    let import = "__declspec(dllimport) extern int val;";
    let inputs: [&Path; 3] = [&main, &a, &c];
    let link = || link_to(&t, "app", &inputs, &["/ignore:4217"]);
    let quiet = |out: &Output, context: &str| {
        assert!(!stderr(out).contains("LNK4217"), "{context}: {}", stderr(out));
    };
    quiet(&link(), "full link");
    quiet(&link(), "null link");
    cc(&t, "c.c", &format!("{import}int h(int x){{return val+x+1;}}"));
    let out = link();
    assert_patched(&out, "new reference");
    quiet(&out, "new reference");
}

/// Local import roots follow moved definitions through their existing slots.
/// Check the pointer and actual program result against fresh links across
/// repeated growth/shrink edits, then require unchanged reuse.
#[test]
fn local_import_pointers_follow_moving_definitions() {
    let Some(t) = P::with_tools() else { return };
    let main = |pad: usize, val: i32| {
        let src = format!(
            "int pad[{pad}]={{1}};int val={val};int f(int);int g(int);\
             int entry(void){{return f(1)+g(2)+pad[0];}}"
        );
        cc(&t, "m.c", &src)
    };
    let m = main(4, 42);
    let a = cc(&t, "a.c", "__declspec(dllimport) extern int val;int f(int x){return val+x;}");
    let c = cc(&t, "c.c", "int h(int);int g(int x){return h(x)+1;}int h(int x){return x*2;}");
    let inputs: [&Path; 3] = [&m, &a, &c];
    link(&t, &inputs);
    let check_root = |expected| {
        let bytes = fs::read(t.cache_dir("app.exe").join("app.exe.bald-cache.pe-incr")).unwrap();
        let state = State::decode(&bytes).unwrap();
        let rva = |name: &[u8]| match state.resolve(name) {
            Some(Resolved::Address(rva) | Resolved::Defined { rva, .. }) => rva,
            value => panic!("missing {}: {value:?}", String::from_utf8_lossy(name)),
        };
        let target = rva(b"val");
        let slot = rva(b"__imp_val");
        let pointer = u64::from_le_bytes(read_at_rva(&t.path("app.exe"), slot, 8).try_into().unwrap());
        assert_eq!(pointer, state.image_base + target);
        assert_eq!(Le::get_at::<u32>(&read_at_rva(&t.path("app.exe"), target, 4), 0), expected);
        slot
    };
    let slot = check_root(42);
    for (pad, value, expected) in [(400, 7, 14), (8, 40, 47)] {
        main(pad, value);
        assert_patched(&link(&t, &inputs), "moved local-import definition");
        assert_eq!(check_root(value as u32), slot, "existing import users keep their slot");
        let fresh = scratch(&t, &inputs, &[]);
        for image in [t.path("app.exe"), fresh] {
            assert_exit_in_prefix(&image, &t.path("wine-local-import"), expected);
        }
        assert!(stderr(&link(&t, &inputs)).contains("null-link"));
    }
}

/// An exporting member's last reference may come from an object a patch
/// gave it: the patch that drops that reference links in full too, though
/// the full link recorded no such user.
#[test]
fn exporting_members_left_unneeded_by_a_patchs_new_user_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let main = cc(&t, "m.c", "int f(int);int h(int);int entry(void){return f(3)+h(1);}");
    let a = |body: &str| cc(&t, "a.c", &format!("int g(int);int f(int x){{{body}}}"));
    let c = |body: &str| cc(&t, "c.c", &format!("int g(int);int h(int x){{{body}}}"));
    let lib = t.llvm_ar("lib.a", &[&cc(&t, "b.c", "__declspec(dllexport) int g(int x){return x+2;}")]);
    let inputs = [a("return g(x)+1;"), c("return x+1;"), main, lib];
    let inputs: Vec<&Path> = inputs.iter().map(PathBuf::as_path).collect();
    link(&t, &inputs);
    c("return g(x)+1;");
    assert_patched(&link(&t, &inputs), "new user");
    a("return x+7;");
    assert_patched(&link(&t, &inputs), "first user gone");
    c("return x+9;");
    assert_full(&link(&t, &inputs), "last user gone", "no longer");
    let exports = readobj(&["--coff-exports"], &t.path("app.exe"));
    assert!(!exports.contains("Name: g"), "{exports}");
}

fn compile_mingw(t: &P, name: &str, src: &str) {
    fs::write(t.path(&format!("{name}.c")), src).unwrap();
    Command::new("clang")
        .args(["--target=x86_64-w64-mingw32", "-O1", "-c", "-o"])
        .arg(t.path(&format!("{name}.o")))
        .arg(t.path(&format!("{name}.c")))
        .checked_output();
}

fn local_import_objects(t: &P) -> [PathBuf; 3] {
    [
        cc(t, "m.c", "int val=42;int f(int);int h(int);int entry(void){return f(1)+h(2);}"),
        cc(t, "a.c", "__declspec(dllimport) extern int val;int f(int x){return val+x;}"),
        cc(t, "c.c", "int h(int x){return x+1;}"),
    ]
}

/// The SECTION sentinel `.sent` holds and the image's section count.
fn sentinel(exe: &Path) -> (u16, usize) {
    let sections = readobj(&["--sections"], exe);
    let rva = sections
        .split("Section {")
        .find(|section| section.contains("Name: .sent "))
        .and_then(|section| {
            let line = section.lines().find(|line| line.trim().starts_with("VirtualAddress:"))?;
            u64::from_str_radix(line.trim().strip_prefix("VirtualAddress: 0x")?, 16).ok()
        })
        .expect("a .sent section");
    let bytes = read_at_rva(exe, rva, 2);
    (u16::from_le_bytes([bytes[0], bytes[1]]), sections.matches("Name: ").count())
}

/// MSVC's SECTION sentinel for an absolute or header symbol counts the
/// image's sections, `.reloc` included. A patch that adds `.reloc` would
/// change it in objects the patch leaves alone, so an image with one links
/// in full, as does a patch that brings one in, and either way the sentinel
/// is the full link's.
#[test]
fn section_sentinels_link_in_full() {
    let Some(t) = P::with_tools() else { return };
    let entry_source = |sentinel: bool| {
        format!(
            ".text\n.globl entry\nentry:\n call helper\n ret\n\
             .section .sent,\"dr\"\n{}.short 0\n",
            if sentinel { ".secidx __ImageBase\n" } else { ".short 0\n" }
        )
    };
    let helper = |pointer: bool| {
        cc(
            &t,
            "helper.s",
            if pointer {
                ".text\n.globl helper\nhelper:\n movabsq ptr, %rax\n mov $42, %eax\n ret\n\
                 .data\nptr: .quad ptr\n"
            } else {
                ".text\n.globl helper\nhelper:\n mov $42, %eax\n ret\n.data\nptr: .quad 0\n"
            },
        )
    };
    // An image with a sentinel gains `.reloc`: the unchanged entry object's
    // sentinel counts it.
    let entry = cc(&t, "entry.s", &entry_source(true));
    let object = helper(false);
    link(&t, &[&entry, &object]);
    let (value, count) = sentinel(&t.path("app.exe"));
    assert_eq!(usize::from(value), count + 1);
    helper(true);
    let out = link(&t, &[&entry, &object]);
    assert!(!patched(&out), "{}", stderr(&out));
    let (value, count) = sentinel(&t.path("app.exe"));
    assert!(readobj(&["--sections"], &t.path("app.exe")).contains("Name: .reloc "));
    assert_eq!(usize::from(value), count + 1);
    assert_eq!(sentinel(&scratch(&t, &[&entry, &object], &[])), (value, count));
    // A patch that brings a sentinel in links in full too.
    helper(false);
    cc(&t, "entry.s", &entry_source(false));
    link(&t, &[&entry, &object]);
    cc(&t, "entry.s", &entry_source(true));
    helper(true);
    let out = link(&t, &[&entry, &object]);
    assert_full(&out, "a new sentinel", "SECTION relocation");
    assert_eq!(sentinel(&t.path("app.exe")), sentinel(&scratch(&t, &[&entry, &object], &[])));
}

/// The FIDs of a /GUARD:CF image whose `_load_config_used` is in
/// `config.obj`, as image RVAs.
fn fids(exe: &Path) -> Vec<u32> {
    let directory = pe_data_directory(exe, 10);
    let config = read_at_rva(exe, u64::from(directory.0), 0x94);
    let u64_at =
        |at: usize| u64::from(Le::get_at::<u32>(&config, at)) | u64::from(Le::get_at::<u32>(&config, at + 4)) << 32;
    let count = u64_at(0x88) as usize;
    let table = u64_at(0x80) - 0x1_4000_0000;
    let bytes = read_at_rva(exe, table, count * 4);
    (0..count).map(|i| Le::get_at::<u32>(&bytes, i * 4)).collect()
}

/// An address an uninstrumented object takes is a FID only for a COFF
/// function, as lld-link's `maybeAddAddressTakenFunction` decides, even
/// when it names another object's definition. A patch that changes whether
/// a definition is a function links in full, so the FIDs stay the full
/// link's; one that keeps it is re-placed.
#[test]
fn guard_fids_of_uninstrumented_objects_need_function_definitions() {
    let Some(t) = P::with_tools() else { return };
    let config = cc(
        &t,
        "config.s",
        ".section .rdata,\"dr\"\n.globl _load_config_used\n.p2align 3\n_load_config_used:\n\
         .long 0x100\n.zero 0x7c\n.quad __guard_fids_table\n.quad __guard_fids_count\n\
         .long __guard_flags\n.zero 0x6c\n",
    );
    let user = cc(
        &t,
        "user.s",
        ".text\n.globl entry\n.def entry; .scl 2; .type 32; .endef\nentry:\n\
         lea func(%rip), %rax\n lea label(%rip), %rcx\n xor %eax, %eax\n ret\n",
    );
    let target = |typed: bool, pad: usize| {
        cc(
            &t,
            "target.s",
            &format!(
                ".text\n.globl func\n.def func; .scl 2; .type 32; .endef\nfunc:\n{} ret\n\
                 .globl label\n{}label:\n ret\n",
                " nop\n".repeat(pad),
                if typed { ".def label; .scl 2; .type 32; .endef\n" } else { "" }
            ),
        )
    };
    let guard = ["/guard:cf"];
    let object = target(false, 0);
    let objects = [user.as_path(), object.as_path(), config.as_path()];
    link_to(&t, "app", &objects, &guard);
    // `entry` and `func`, not `label`.
    let before = fids(&t.path("app.exe"));
    assert_eq!(before.len(), 2, "{before:x?}");
    target(false, 1);
    assert_patched(&link_to(&t, "app", &objects, &guard), "types kept");
    assert_eq!(fids(&t.path("app.exe")), fids(&scratch(&t, &objects, &guard)));
    target(true, 1);
    assert_full(&link_to(&t, "app", &objects, &guard), "label typed", "CFG function");
    let after = fids(&t.path("app.exe"));
    assert_eq!(after.len(), 3, "{after:x?}");
    assert_eq!(after, fids(&scratch(&t, &objects, &guard)));
}

/// A library read while a name is still undefined queues its member even
/// though an object after the library defines the name: a patch that newly
/// refers to such a name, defined in the image, links in full and pulls the
/// member as a full link does.
#[test]
fn new_references_to_names_a_later_object_defines_link_in_full() {
    skip_unless!(tools() && has("llvm-lib"));
    for thin in [false, true] {
        if thin && !has("llvm-ar") {
            continue;
        }
        let t = P::new();
        let member = cc(&t, "ma.c", "__declspec(selectany) int s_ma = 1; int ma_marker = 0x5a5a5a5a;");
        let lib = if thin {
            let lib = t.path("l.lib");
            Command::new("llvm-ar").current_dir(t.path("")).args(["crsDT", "l.lib"]).arg(&member).checked_output();
            lib
        } else {
            t.llvm_lib("l.lib", &[&member])
        };
        let later = cc(&t, "z.c", "__declspec(selectany) int s_ma = 7; int other(void){return 3;}");
        let main = |body: &str| cc(&t, "me.c", &format!("extern int s_ma; int other(void); int entry(void){{{body}}}"));
        let me = main("return other()+1;");
        let inputs: [&Path; 3] = [&me, &lib, &later];
        link(&t, &inputs);
        main("return other()+2;");
        assert_patched(&link(&t, &inputs), "no new reference");
        main("return other()+s_ma;");
        assert_full(&link(&t, &inputs), "new reference", "new reference may pull");
        let marker = 0x5a5a_5a5au32.to_le_bytes();
        let app = fs::read(t.path("app.exe")).unwrap();
        assert!(app.windows(4).any(|window| window == marker));
        let fresh = fs::read(scratch(&t, &inputs, &[])).unwrap();
        assert_eq!(app.len(), fresh.len());
    }
}

/// CMake names system libraries more than once on a link line. A repeated
/// path is the same input, so an edit still patches.
#[test]
fn repeated_libraries_still_patch() {
    let Some(t) = P::with_extra_tools(&["llvm-lib"]) else { return };
    let helper = cc(&t, "h.c", "int helper(int x){return x*3;}");
    let library = t.llvm_lib("helper.lib", &[&helper]);
    let body = |n: u32| {
        cc(
            &t,
            "m.c",
            &format!(
                "int helper(int);__declspec(noinline) int f(int x){{volatile int k=x;for(int i=0;i<{n};i++)k+=i;return k;}}\
                 int entry(void){{return helper(f(2));}}"
            ),
        )
    };
    let main = body(3);
    let objects: [&Path; 3] = [&main, &library, &library];
    link(&t, &objects);
    body(40);
    assert_patched(&link(&t, &objects), "edit with a repeated library");
}

/// Unoptimized code is full of bytes that read as a local `call` or a
/// RIP-relative `lea` (here bytes that read as `call .+0x10`). A
/// compiled object's moved function keeps a thunk at its old entry, so its
/// callers elsewhere are not patched with it.
#[test]
fn compiled_moved_functions_keep_their_callers_in_place() {
    let Some(t) = P::with_tools() else { return };
    let flags = ["-O0", "-g", "-gcodeview", "-fno-function-sections"];
    // `grow` with `n` more statements, each adding nothing.
    let body = |n: usize| {
        t.cc_flags(
            X64,
            "m.c",
            &format!(
                "static int twice(int x){{return x*2;}}\
                 int grow(int x){{if(x==12345)__asm__ volatile(\".byte 0xe8,0x10,0,0,0\");\
                 volatile int k=x;{}return k;}}\
                 int moved(int x){{return twice(x)+1;}}",
                "k+=twice(k)-2*k;".repeat(n)
            ),
            &flags,
        )
    };
    let edited = body(1);
    let caller = t.cc_flags(X64, "c.c", "int moved(int);int entry(void){return moved(20)-41;}", &flags);
    let objects: [&Path; 2] = [&caller, &edited];
    link(&t, &objects);
    // `grow` grows, so `moved` after it moves.
    body(64);
    let out = link(&t, &objects);
    assert_patched(&out, "a grown compiled object");
    assert!(!stderr(&out).contains("pe-replay-users"), "the caller was patched too: {}", stderr(&out));
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-moved"), 0);
}

/// Without a compiler's record the conservative rule stands: every function
/// moving behind a thunk needs its callers patched too. One replay adds the
/// callers of all of them, rather than one retry of the whole patch each.
#[test]
fn every_moved_function_brings_its_callers_in_one_replay() {
    let Some(t) = P::with_extra_tools(&["llvm-objcopy"]) else { return };
    let flags = ["-O0", "-fno-function-sections"];
    let body = |n: usize| {
        t.cc_flags(
            X64,
            "m.c",
            &format!(
                "int grow(int x){{if(x==12345)__asm__ volatile(\".byte 0xe8,0x10,0,0,0\");\
                 volatile int k=x;{}return k;}}\
                 int one(int x){{return x+1;}}int two(int x){{return x+2;}}",
                "k+=k-k;".repeat(n)
            ),
            &flags,
        );
        // Clang 22 records S_COMPILE3 even without -g; drop it, as an
        // assembler would not write one.
        run(Command::new("llvm-objcopy").arg("--remove-section=.debug$S").arg(t.path("m.obj")));
        t.path("m.obj")
    };
    let edited = body(1);
    let a =
        t.cc_flags(X64, "a.c", "int one(int);int two(int);int fb(void);int entry(void){return one(1)+fb()-6;}", &flags);
    let b = t.cc_flags(X64, "b.c", "int two(int);int fb(void){return two(2);}", &flags);
    let objects: [&Path; 3] = [&a, &b, &edited];
    link(&t, &objects);
    body(64);
    let out = link(&t, &objects);
    assert_patched(&out, "two moved functions");
    assert_eq!(stderr(&out).matches("pe-replay-users").count(), 1, "{}", stderr(&out));
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-two-moved"), 0);
}

/// An inline variable's dynamic initializer is a `.CRT$XCU` COMDAT beside it.
/// An object whose copy another object provided placed nothing in the CRT
/// table: editing it leaves the table alone, so it patches even beside an
/// object the patch would refuse to lay out again (`.00cfg`, as libcmt's
/// guard support has).
#[test]
fn discarded_initializer_copies_leave_the_crt_table_alone() {
    let Some(t) = P::with_tools() else { return };
    let runtime = cc(
        &t,
        "crt.c",
        "static int nop(void){return 0;}\
         __attribute__((section(\".00cfg\"),used)) int (*const guard_fptr)(void)=nop;\
         static void start(void){}\
         __attribute__((section(\".CRT$XCA\"),used)) void (*const first)(void)=start;\
         int guard(void){return guard_fptr();}",
    );
    let shared = "int seed(); inline int shared = seed();";
    let a = cc(
        &t,
        "a.cpp",
        &format!(
            "{shared}int seed(){{return 1;}}int other(int);extern \"C\" int guard(void);\
             extern \"C\" int entry(void){{return guard()+other(shared);}}"
        ),
    );
    let b = |n: u32| {
        cc(
            &t,
            "b.cpp",
            &format!("{shared}int other(int x){{volatile int k=x;for(int i=0;i<{n};i++)k+=i;return k+shared;}}"),
        )
    };
    let b0 = b(3);
    let objects: [&Path; 3] = [&a, &b0, &runtime];
    link(&t, &objects);
    for n in [20, 30] {
        b(n);
        let out = link(&t, &objects);
        assert_patched(&out, "an object whose initializer copy another provides");
        // Re-placed, without reflowing the table (whose `.00cfg` object
        // re-placing refuses) and falling back in place.
        assert!(!stderr(&out).contains("tries in place"), "{}", stderr(&out));
    }
}

/// An archive member's first edit rebuilds its detail from where its
/// contributions lie. A COMDAT in an ordered group (`inline thread_local`'s
/// `.tls$`) has its place in the group's row, not among the member's section
/// starts: it keeps it there, and the edit patches.
#[test]
fn first_member_edits_keep_ordered_comdats() {
    let Some(t) = P::with_extra_tools(&["llvm-lib"]) else { return };
    let main = cc(
        &t,
        "a.cpp",
        "extern \"C\" unsigned _tls_index = 0; int other(int); extern \"C\" int entry(void){return other(1);}",
    );
    let member = |n: u32| {
        let object = cc(
            &t,
            "b.cpp",
            &format!(
                "inline thread_local int counter = 0; int bump(){{return ++counter;}} int other(int x){{volatile int k=x;for(int i=0;i<{n};i++)k+=i;return k;}}"
            ),
        );
        t.llvm_lib("b.lib", &[&object])
    };
    let library = member(3);
    let objects: [&Path; 2] = [&main, &library];
    link(&t, &objects);
    for n in [20, 30] {
        member(n);
        assert_patched(&link(&t, &objects), &format!("member edit {n}"));
    }
}

/// Every program linked against the MSVC C runtime merges its control-flow
/// guard pointers (`.00cfg`) into `.rdata`. Such an image still patches
/// edits to other objects; an object contributing those pointers links in
/// full.
#[test]
fn guard_pointer_images_patch_other_objects() {
    let Some(t) = P::with_tools() else { return };
    let runtime = |n: u32| {
        cc(
            &t,
            "crt.c",
            &format!(
                "static int nop(void){{return {n};}}\
                 __attribute__((section(\".00cfg\"),used)) int (*const guard_fptr)(void)=nop;\
                 int guard(void){{return guard_fptr()-{n};}}"
            ),
        )
    };
    let code = |n: u32| {
        cc(
            &t,
            "a.c",
            &format!(
                "int guard(void);__declspec(noinline) int f(int x){{volatile int k=x;for(int i=0;i<{n};i++)k+=i;return k;}}int entry(void){{return guard()+f(0);}}"
            ),
        )
    };
    let crt = runtime(7);
    let a = code(3);
    let objects: [&Path; 2] = [&a, &crt];
    link(&t, &objects);
    let sections = readobj(&["--sections"], &t.path("app.exe"));
    assert!(!sections.contains("Name: .00cfg"), "merged into .rdata: {sections}");
    // (Wine reports the exit code's low byte: the sums stay under 256.)
    code(20);
    assert_patched(&link(&t, &objects), "an edit beside the guard pointers");
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-guard"), 190);
    runtime(9);
    assert_full(&link(&t, &objects), "the guard pointers' object", "contributes to .00cfg");
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-guard"), 190);
}

/// A new dynamic initializer changes the CRT table. The C runtime's guard
/// support (`.00cfg` beside `.CRT$XCA`) uses the name its entry defines, so
/// rather than moving that entry the patch replays it, as it does every
/// contributor when a table cannot move. Unchanged, it keeps its guard
/// pointers where they were, and the edit patches.
#[test]
fn a_changed_crt_table_replays_unchanged_guard_pointers() {
    let Some(t) = P::with_tools() else { return };
    let runtime = cc(
        &t,
        "crt.c",
        "#pragma comment(linker, \"/merge:.CRT=.rdata\")\n\
         static int nop(void){return 7;}\
         __attribute__((section(\".00cfg\"),used)) int (*const guard_fptr)(void)=nop;\
         static void start(void){}\
         __attribute__((section(\".CRT$XCA\"),used)) void (*const first)(void)=start;\
         int guard(void){return guard_fptr()+(*(void (*const volatile*)(void))&first!=start);}",
    );
    let a = |extra: &str| {
        cc(
            &t,
            "a.c",
            &format!(
                "static void init(void){{}}\
                 __attribute__((section(\".CRT$XCU\"),used)) static void (*const one)(void)=init;{extra}\
                 int guard(void);int entry(void){{return guard()+40;}}"
            ),
        )
    };
    let a0 = a("");
    let objects: [&Path; 2] = [&a0, &runtime];
    link(&t, &objects);
    a("__attribute__((section(\".CRT$XCU\"),used)) static void (*const two)(void)=init;");
    let out = link(&t, &objects);
    assert_patched(&out, "a new initializer beside unchanged guard pointers");
    assert!(stderr(&out).contains("pe-replay-users"), "the table was not replayed: {}", stderr(&out));
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-crt-guard"), 47);
}

/// A new initializer in one object grows the CRT table: the other objects'
/// entries move, copied with their base relocations, rather than replaying
/// those objects, and the table's end marker moves, whose definer and user
/// are replayed. The initializers run in a full link's order: `a`'s, then
/// `b`'s. Then `b`, whose entry moved, is edited: its first edit finds its
/// entry where the move left it.
fn crt_table_moves(extra: &[&str]) {
    let t = P::new();
    let runtime = cc(
        &t,
        "crt.c",
        "#pragma comment(linker, \"/merge:.CRT=.rdata\")\n\
         __attribute__((section(\".CRT$XCA\"),used)) void (*const xc_a)(void)=0;\
         __attribute__((section(\".CRT$XCZ\"),used)) void (*const xc_z)(void)=0;",
    );
    let start = cc(
        &t,
        "start.c",
        "extern void (*const xc_a)(void),(*const xc_z)(void);int seq;\
         __declspec(noinline) static void run(void (*const volatile*p)(void),void (*const volatile*end)(void))\
         {for(;p<end;++p)if(*p)(*p)();}\
         int entry(void){run(&xc_a+1,&xc_z);return seq;}",
    );
    // `.rdata$aa` and `.rdata$zz` make `.rdata` a registry of the same
    // reflowed group, as RTTI's `.rdata$r` does: `b`'s row there stays put
    // when the CRT table changes, and `b` reads its digit from it.
    let a_sized = |pad: usize, extra: &str| {
        cc(
            &t,
            "a.c",
            &format!(
                "extern int seq;static void one(void){{seq=seq*10+1;}}\
                 __attribute__((section(\".CRT$XCU\"),used)) static void (*const p1)(void)=one;\
                 __attribute__((section(\".rdata$aa\"),used)) const char pa[{pad}]={{1}};{extra}"
            ),
        )
    };
    let a = |extra: &str| a_sized(8, extra);
    let b = |digit: u32, extra: &str| {
        cc(
            &t,
            "b.c",
            &format!(
                "extern int seq;__attribute__((section(\".rdata$zz\"))) const volatile int bz={digit};\
                 static void three(void){{seq=seq*10+bz;}}\
                 __attribute__((section(\".CRT$XCU\"),used)) static void (*const p3)(void)=three;{extra}"
            ),
        )
    };
    let (a0, b0) = (a(""), b(3, ""));
    let objects: [&Path; 4] = [&start, &runtime, &a0, &b0];
    let exit = |code: i32| assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-crt-move"), code);
    link_to(&t, "app", &objects, extra);
    exit(13);
    a("static void two(void){seq=seq*10+2;}\
       __attribute__((section(\".CRT$XCU\"),used)) static void (*const p2)(void)=two;");
    let out = link_to(&t, "app", &objects, extra);
    assert_patched(&out, "a new initializer beside an unchanged one");
    assert!(stderr(&out).contains("pe-replace-moved"), "no entry moved: {}", stderr(&out));
    exit(123);
    // `a`'s entries shrink within the slot they had: nothing moves, and
    // the cleared table is written back.
    a("");
    assert_patched(&link_to(&t, "app", &objects, extra), "an initializer removed beside an unchanged one");
    exit(13);
    b(4, "");
    assert_patched(&link_to(&t, "app", &objects, extra), "the moved entry's object edited");
    exit(14);
    // `b` grows the table after `a`'s entry, which stays where it is: the
    // reflow clears it with the rest, and the patch writes it back.
    b(
        4,
        "static void five(void){seq=seq*10+5;}\
          __attribute__((section(\".CRT$XCU\"),used)) static void (*const p5)(void)=five;",
    );
    assert_patched(&link_to(&t, "app", &objects, extra), "an entry after an unmoved one");
    exit(145);
    // `a`'s registry row grows and moves `b`'s, which only `b`'s object can
    // lay out: `b` is replayed.
    a_sized(64, "");
    assert_patched(&link_to(&t, "app", &objects, extra), "a registry row moved");
    exit(145);
}

#[test]
fn a_grown_crt_table_moves_unchanged_entries() {
    if tools() {
        crt_table_moves(&[]);
    }
}

#[test]
fn a_grown_crt_table_moves_unchanged_entries_with_a_pdb() {
    if tools() {
        crt_table_moves(&["/debug"]);
    }
}

/// `<cstdio>` adds `/FAILIFMISMATCH:_CRT_STDIO_ISO_WIDE_SPECIFIERS=0` to an
/// object that had none. A pair the image already agrees on changes nothing
/// a patch writes; a key the image lacks links in full.
#[test]
fn edits_may_add_failifmismatch_pairs_the_image_agrees_on() {
    let Some(t) = P::with_tools() else { return };
    let edited = |directives: &str, n: u32| {
        cc(
            &t,
            "a.c",
            &format!(
                "#pragma comment(linker, \"/INCLUDE:entry\")\n{directives}__declspec(noinline) int f(int x){{volatile int k=x;for(int i=0;i<{n};i++)k+=i;return k;}}\
                 int entry(void){{return f(0);}}"
            ),
        )
    };
    let other =
        cc(&t, "b.c", "#pragma comment(linker, \"/FAILIFMISMATCH:Runtime=Debug\")\nint unused(void){return 1;}");
    let a = edited("", 3);
    let objects: [&Path; 2] = [&a, &other];
    link(&t, &objects);
    // (Wine reports the exit code's low byte: the sums stay under 256.) With
    // a new global too, as a header's inline functions add sections ahead of
    // the object's directives.
    edited("#pragma comment(linker, \"/FAILIFMISMATCH:Runtime=Debug\")\n__declspec(selectany) int extra=1;\n", 20);
    assert_patched(&link(&t, &objects), "a pair the image agrees on");
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-mismatch"), 190);
    edited(
        "#pragma comment(linker, \"/FAILIFMISMATCH:Runtime=Debug\")\n#pragma comment(linker, \"/FAILIFMISMATCH:Other=1\")\n",
        21,
    );
    assert_full(&link(&t, &objects), "a key the image lacks", "does not already agree on");
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-mismatch"), 210);
}

/// An object that kept a shared COMDAT and now defines the name under
/// another rule needs every copy compared again: a relink accepted what a
/// full link refuses. Editing a copy whose rule stays is still patched.
#[test]
fn a_shared_comdats_changed_rule_takes_a_full_link() {
    let Some(t) = P::with_tools() else { return };
    let copy = |name: &str, rule: &str, body: &str| {
        let comdat = if rule.is_empty() { String::new() } else { format!(",{rule},v") };
        let entry = if name == "a" { ".globl entry\nentry: call v\ncall mb\nret\n" } else { "" };
        cc(
            &t,
            &format!("{name}.s"),
            &format!(
                ".text\n.globl m{name}\nm{name}: call v\n{body}ret\n{entry}.section .text$x,\"xr\"{comdat}\n.globl v\nv: movl $5, %eax\nret\n"
            ),
        )
    };
    for (rule, new, error) in [
        ("discard", "", "duplicate symbol `v`"),
        ("same_contents", "", "duplicate symbol `v`"),
        ("same_contents", "discard", "conflicting COMDAT selection for `v`"),
    ] {
        let (a, b) = (copy("a", rule, ""), copy("b", rule, ""));
        link(&t, &[&a, &b]);
        copy("a", rule, "nop\n");
        assert_patched(&link(&t, &[&a, &b]), rule);
        copy("a", new, "nop\n");
        let out = link_command(&t, "app", &[&a, &b], &[]).output().unwrap();
        assert!(!out.status.success(), "{rule} to `{new}`: {}", stderr(&out));
        assert!(stderr(&out).contains(error), "{rule} to `{new}`: {}", stderr(&out));
    }
    // A copy selected as ANY beside a LARGEST one is compared by its size,
    // even the one the image leaves out.
    let (a, b) = (copy("a", "discard", ""), cc(&t, "b.s", LARGER));
    link(&t, &[&a, &b]);
    let grown = fs::read_to_string(t.path("a.s")).unwrap().replace("v: ", &format!("v: {}", "nop\n".repeat(64)));
    cc(&t, "a.s", &grown);
    let out = link(&t, &[&a, &b]);
    assert_full(&out, "grown ANY copy", "changes the COMDAT selection of `v`");
}

/// A LARGEST copy that a later, larger ANY copy displaced makes the choice one
/// by size as much as a kept one does: once it is an ANY copy like the kept
/// one, a full link keeps it, the first, and the sections associated with it.
#[test]
fn a_displaced_largest_copy_that_selects_any_takes_a_full_link() {
    let Some(t) = P::with_tools() else { return };
    let copy = |name: &str, rule: &str, pad: usize, value: u32| {
        let entry = "call v\nleaq first(%rip), %rax\nmovl 4(%rax), %eax\nret\n.section .arr$a,\"dr\"\nfirst: .long 0\n";
        let entry = if name == "a" { format!(".globl entry\nentry: {entry}") } else { String::new() };
        cc(
            &t,
            &format!("{name}.s"),
            &format!(
                ".text\n.globl m{name}\nm{name}: call v\nret\n{entry}.section .text$x,\"xr\",{rule},v\n.globl v\n\
                 v: .fill {pad}, 1, 0x90\nret\n.section .arr$b,\"dr\",associative,v\n.long {value}\n"
            ),
        )
    };
    let (a, b) = (copy("a", "largest", 0, 5), copy("b", "discard", 32, 6));
    link(&t, &[&a, &b]);
    copy("a", "discard", 32, 5);
    let out = link(&t, &[&a, &b]);
    assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-displaced"), 5);
    assert_full(&out, "displaced copy", "changes the COMDAT selection of `v`");
}

/// The sections associated with a COMDAT come from the copy a full link keeps.
/// A relink kept the image's copy in place of another object's equal one,
/// without that one's associated data, or with data the other has none of.
#[test]
fn a_comdat_copy_with_associated_data_does_not_stand_for_another() {
    let Some(t) = P::with_tools() else { return };
    let unit = |name: &str, copy: Option<u32>| {
        let entry = ".globl entry\nentry: call v\nleaq first(%rip), %rax\nmovl 4(%rax), %eax\nret\n\
                     .section .arr$a,\"dr\"\nfirst: .long 0\n.section .arr$c,\"dr\"\n.long 9\n";
        let copy = copy.map_or_else(String::new, |value| {
            let data = format!(".section .arr$b,\"dr\",associative,v\n.long {value}\n");
            let copy = ".section .text$x,\"xr\",discard,v\n.globl v\nv: movl $1, %eax\nret\n";
            format!("{copy}{}", if value == 0 { "" } else { &data })
        });
        let entry = if name == "e" { entry } else { "" };
        cc(&t, &format!("{name}.s"), &format!(".text\n.globl m{name}\nm{name}: ret\n{entry}{copy}"))
    };
    let (kept, changed) = ("a COMDAT copy the image keeps", "changes its copy of `v`");
    for (before, after, exit, reason) in [
        ([Some(0), Some(5)], [None, Some(5)], 5, kept),
        ([Some(6), Some(5)], [None, Some(5)], 5, kept),
        ([None, Some(5)], [Some(0), Some(5)], 9, kept),
        ([None, Some(5)], [Some(6), Some(5)], 6, changed),
        ([None, Some(0)], [Some(6), Some(0)], 6, changed),
    ] {
        let inputs = [unit("e", None), unit("a", before[0]), unit("b", before[1])];
        let inputs = inputs.each_ref().map(|path| path.as_path());
        let _ = fs::remove_file(t.path("app.exe"));
        link(&t, &inputs);
        unit("a", after[0]);
        let out = link(&t, &inputs);
        assert_exit_in_prefix(&t.path("app.exe"), &t.path("wine-associated"), exit);
        assert_full(&out, &format!("{before:?} to {after:?}"), reason);
    }
}

/// `mb`, and a LARGEST copy of `v`.
const LARGER: &str = ".text\n.globl mb\nmb: call v\nret\n.section .text$x,\"xr\",largest,v\n.globl v\nv: .fill 32, 1, 0x90\n\
                      movl $5, %eax\nret\n";
