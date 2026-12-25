//! Edits that give an object its first initializer, or take its last one.

use super::*;

/// An object whose initializers and finalizers print its name and `version`.
fn unit(name: &str, initializers: usize, finalizers: usize, version: usize) -> String {
    let mut source = String::from("#include <stdio.h>\n");
    for (count, kind) in [(initializers, "constructor"), (finalizers, "destructor")] {
        for i in 0..count {
            source += &format!(
                "__attribute__(({kind})) static void {kind}{i}(void) {{ puts(\"{kind} {name}{i} {version}\"); }}\n"
            );
        }
    }
    source + &format!("int {name}(void) {{ return {version}; }}\n")
}

const MAIN: &str = "#include <stdio.h>\nint a(void); int b(void); int c(void); int d(void);\n\
                    int main(void) { printf(\"%d %d %d %d\\n\", a(), b(), c(), d()); return 0; }\n";

/// The image's `.init_array` and `.fini_array` sizes, by the header and by the loader's tag.
fn arrays(image: &Path) -> [(u64, u64); 2] {
    let data = std::fs::read(image).unwrap();
    let elf = Elf64View::parse(&data).unwrap();
    let section = |name: &[u8]| elf.sections().find(|&section| elf.section_name_eq(section, name));
    let bytes = |name: &[u8]| section(name).map_or(&[][..], |section| &data[section.file_range(data.len()).unwrap()]);
    let word = |entry: &[u8], at: usize| u64::from_le_bytes(entry[at..at + 8].try_into().unwrap());
    let tag = |wanted: u64| {
        let entry = bytes(b".dynamic").as_chunks::<16>().0.iter().find(|entry| word(*entry, 0) == wanted);
        entry.map_or(0, |entry| word(entry, 8))
    };
    let size = |name: &[u8]| section(name).map_or(0, |section| section.size());
    [(size(b".init_array"), tag(27)), (size(b".fini_array"), tag(28))]
}

struct History {
    t: TestDir,
    inputs: Vec<PathBuf>,
    extra: Vec<&'static str>,
}

impl History {
    #[track_caller]
    fn step(&mut self, name: &str, source: &str, expected: &str) {
        self.t.pie(&format!("{name}.c"), source);
        self.link(expected);
    }

    /// [`Self::link`], by whichever route.
    #[track_caller]
    fn unrouted(&mut self) {
        self.link_by(|log| log);
    }

    /// The patched program runs what a full link's runs, in its order.
    #[track_caller]
    fn link(&mut self, expected: &str) {
        self.link_by(|log| expect_route(log, expected));
    }

    #[track_caller]
    fn link_by(&mut self, route: impl Fn(String) -> String) {
        let link = |image: &str| {
            let mut command = pie_command(&self.t, image, &self.extra, &self.inputs);
            checked_log(command.env("BALD_INTERNAL_REPLACE_SPACING", "0"))
        };
        let log = route(link("out"));
        link("fresh");
        let (out, fresh) = (self.t.path("out"), self.t.path("fresh"));
        assert_eq!(stdout(&out, &[]), stdout(&fresh, &[]), "{log}");
        assert_eq!(arrays(&out), arrays(&fresh), "{log}");
    }
}

/// Four units about `main.o`, `a` and `c` with initializers of their own.
fn history(extra: &[&'static str]) -> Option<History> {
    let mut t = TestDir::x86_64()?;
    let mut inputs = vec![t.pie("a.c", &unit("a", 1, 1, 1)), t.pie("main.c", MAIN)];
    inputs.extend([("b", 0), ("c", 1), ("d", 0)].map(|(name, n)| t.pie(&format!("{name}.c"), &unit(name, n, n, 1))));
    let mut history = History { t, inputs, extra: extra.to_vec() };
    history.link("full");
    Some(history)
}

fn edits(h: &mut History) {
    // The first of an object between two others, and after them all.
    h.step("b", &unit("b", 1, 0, 2), "replace");
    h.step("d", &unit("d", 2, 1, 2), "replace");
    // Objects whose entries moved, which no patch placed until now.
    h.step("c", &unit("c", 1, 1, 100), "replace");
    h.step("c", &unit("c", 3, 0, 3), "replace");
    h.step("a", &unit("a", 0, 1, 4), "replace");
    h.step("b", &unit("b", 0, 2, 5), "replace");
    h.step("a", &unit("a", 1, 0, 6), "replace");
    h.step("d", &unit("d", 0, 0, 7), "replace");
    h.step("b", &unit("b", 1, 1, 8), "replace");
}

#[test]
fn a_first_or_last_initializer_is_patched_in_the_links_order() {
    let Some(mut h) = history(&[]) else { return };
    edits(&mut h);
    // More than the array has room for link in full, which leaves new room.
    h.step("d", &unit("d", 40, 0, 9), "full");
    h.step("c", &unit("c", 0, 0, 10), "replace");
    h.step("a", &unit("a", 2, 2, 11), "replace");
}

#[test]
fn a_first_or_last_initializer_is_patched_with_packed_relocations() {
    let Some(mut h) = history(&["-Wl,-z,pack-relative-relocs,-z,now"]) else { return };
    edits(&mut h);
}

/// An unchanged object's entry moves in each link that follows, though its
/// record is the full link's.
#[test]
fn an_unplaced_initializer_moves_with_each_patch() {
    let Some(mut h) = history(&[]) else { return };
    for version in 2..6 {
        h.step("b", &unit("b", version % 2, 1, version), "replace");
    }
    h.step("a", &unit("a", 0, 0, 7), "replace");
    // Only code changes, which is where it was: its entries are not.
    h.step("c", &unit("c", 1, 1, 8), "patch");
}

/// Code that has the end of the array in it would go on using the old one.
#[test]
fn a_program_that_reads_the_arrays_bounds_links_in_full() {
    let Some(mut h) = history(&[]) else { return };
    let bounds = "#include <stdio.h>\nint a(void); int b(void); int c(void); int d(void);\n\
         extern void (*__init_array_start[])(void) __attribute__((visibility(\"hidden\")));\n\
         extern void (*__init_array_end[])(void) __attribute__((visibility(\"hidden\")));\n\
         int main(void) { printf(\"%d\\n\", (int)(__init_array_end - __init_array_start)); return a() + b() + c() + d() - 4; }\n";
    h.step("main", bounds, "full");
    h.step("b", &unit("b", 1, 0, 1), "full");
}

/// Archive members load, and so initialize, in the order they are first
/// asked for: the records of those say where the full link put them, also
/// once a patch has moved the array or given one its first initializer.
#[test]
fn members_with_initializers_that_load_in_another_order_link_in_full() {
    let user = |calls: &str, add: i32| {
        format!("int p(void); int q(void); int r(void); int s(void);\nint d(void) {{ return {calls} + {add}; }}\n")
    };
    let Some(mut h) = history(&[]) else { return };
    let members = |h: &mut History, r: &str| {
        let sources =
            [("p", unit("p", 1, 1, 1)), ("q", unit("q", 1, 0, 1)), ("r", r.into()), ("s", unit("s", 0, 0, 1))];
        let objects = sources.map(|(name, source)| h.t.pie(&format!("{name}.c"), &source));
        pack_archive(&h.t, "libunits.a", &objects, "pack the units")
    };
    let archive = members(&mut h, &unit("r", 0, 0, 1));
    h.inputs.push(archive);
    h.step("d", &user("p() + q() + r() + s()", 0), "full");
    h.step("b", &unit("b", 1, 1, 2), "replace");
    h.step("d", &user("q() + p() + r() + s()", 0), "full");
    h.step("d", &user("q() + p() + r() + s()", 1), "replace");
    // A member's first, which goes where the member is.
    members(&mut h, &unit("r", 1, 1, 2));
    h.link("replace");
    // The member edited again, as what is asked for first changes.
    members(&mut h, &unit("r", 1, 1, 300));
    h.step("d", &user("r() + q() + p() + s()", 1), "full");
}

/// A COMDAT group of local names only, as `asan.module_ctor` is: nothing in
/// the image says whose copy it has, and each runs its own initializer.
#[test]
fn an_initializer_that_objects_share_runs_once() {
    const ONCE: &str = "#include <stdio.h>\nstatic void hello(void) __attribute__((used));\n\
        static void hello(void) { puts(\"once\"); }\n\
        asm(\".section .text.once,\\\"axG\\\",@progbits,once,comdat\\nregister_once: jmp hello\\n\"\n\
        \".section .init_array,\\\"awG\\\",@init_array,once,comdat\\n.p2align 3\\n.quad register_once\\n.text\");\n";
    let once = |name: &str, version: usize| format!("{ONCE}int {name}(void) {{ return {version}; }}\n");
    // The one that has it loses it, and it is the next one's.
    let Some(mut h) = history(&[]) else { return };
    h.step("a", &once("a", 2), "replace");
    h.step("c", &once("c", 2), "full");
    h.step("a", &once("a", 3), "patch");
    h.step("a", &unit("a", 0, 0, 4), "full");
    // The later ones leave theirs out, wherever theirs came from.
    h.step("a", &once("a", 5), "full");
    h.step("d", &once("d", 5), "replace");
    h.step("c", &once("c", 6), "patch");
    h.step("d", &unit("d", 1, 0, 7), "replace");
    h.step("a", &unit("a", 0, 0, 8), "full");
    // One gains it as another that has it is edited too, and loses it.
    h.t.pie("a.c", &once("a", 10));
    h.step("c", &once("c", 10), "full");
    h.step("a", &unit("a", 0, 0, 11), "full");
}

/// Clang puts the initializer of an inline variable, or of a template's, in the variable's COMDAT group. It runs in the
/// place of the first object that has the group, whose own initializers may read the variable.
#[test]
fn an_inline_variables_initializer_runs_where_its_first_object_is() {
    let Some(mut h) = history(&[]) else { return };
    let shares = |name: &str, version: usize| {
        unit(name, 1, 0, version)
            + "extern int once; static int *volatile shared __attribute__((used)) = &once;\n\
               __asm__(\".pushsection .bss.once,\\\"awG\\\",@nobits,once,comdat\\n.weak once\\n.type once,@object\\n\
               .size once,4\\nonce: .zero 4\\n\
               .section .rodata.once,\\\"aG\\\",@progbits,once,comdat\\n.Ltext: .string \\\"once\\\"\\n\
               .section .text.once,\\\"axG\\\",@progbits,once,comdat\\n\
               .Lrun: leaq .Ltext(%rip), %rdi\\njmp puts@PLT\\n\
               .section .init_array,\\\"awG\\\",@init_array,once,comdat\\n.balign 8\\n.quad .Lrun\\n.popsection\");\n"
    };
    // `d` is the only one, then `b` is before it, then `a` before both, and they go again.
    h.t.pie("d.c", &shares("d", 2));
    h.unrouted();
    for (name, source) in [
        ("b", shares("b", 3)),
        ("a", shares("a", 4)),
        ("d", unit("d", 1, 0, 5)),
        ("a", unit("a", 1, 0, 6)),
        ("d", shares("d", 7)),
        ("b", unit("b", 1, 0, 8)),
        ("c", shares("c", 9)),
    ] {
        h.t.pie(&format!("{name}.c"), &source);
        h.unrouted();
    }
}

/// The same of archive members and `--start-lib` objects, whose signatures
/// the link records apart from those of the objects it is given to load.
#[test]
fn an_initializer_that_members_share_runs_once() {
    const ONCE: &str = "#include <stdio.h>\nstatic void hello(void) __attribute__((used));\n\
        asm(\".section .text.once,\\\"axG\\\",@progbits,once,comdat\\nregister_once: jmp hello\\n\"\n\
        \".section .init_array,\\\"awG\\\",@init_array,once,comdat\\n.p2align 3\\n.quad register_once\\n.text\");\n";
    // Each version's code is longer than the last, which moves it.
    let body = |name: &str, version: usize| {
        format!("int {name}(void) {{ volatile int v = {version}; {} return v; }}\n", "v = v * 3 + 1; ".repeat(version))
    };
    let once = |name: &str, version: usize| {
        format!("{ONCE}static void hello(void) {{ puts(\"once {name}\"); }}\n{}", body(name, version))
    };
    for lib in [false, true] {
        let Some(mut h) = history(&[]) else { return };
        let member = |h: &mut History, name: &str, source: &str| h.t.pie(&format!("{name}.c"), source);
        let members = [member(&mut h, "p", &once("p", 1)), member(&mut h, "q", &once("q", 1))];
        if lib {
            h.inputs.push("-Wl,--start-lib".into());
            h.inputs.extend(members.clone());
            h.inputs.push("-Wl,--end-lib".into());
        } else {
            h.inputs.push(pack_archive(&h.t, "libunits.a", &members, "pack the units"));
        }
        let edit = |h: &mut History, name: &str, source: &str, expected: &str| {
            member(h, name, source);
            if !lib {
                pack_archive(&h.t, "libunits.a", &members, "pack the units");
            }
            h.link(expected);
        };
        h.step("d", "int p(void); int q(void);\nint d(void) { return p() + q(); }\n", "full");
        // The later one's is left out again.
        edit(&mut h, "q", &once("q", 2), "replace");
        edit(&mut h, "p", &once("p", 2), "full");
        edit(&mut h, "p", &once("p", 3), "replace");
        // The first loses its own, and it is the next one's.
        edit(&mut h, "p", &body("p", 4), "full");
        edit(&mut h, "q", &once("q", 5), "replace");
    }
}

/// The loader moves a name with the image if the name is a section's.
#[test]
fn a_named_entry_in_the_room_after_the_array_is_the_sections() {
    let Some(mut h) = history(&["-Wl,--export-dynamic-symbol=first,--export-dynamic-symbol=named"]) else { return };
    let named = "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <stdio.h>\n\
        static void hello(void) { puts(\"named\"); }\n\
        #define ENTRIES __attribute__((section(\".init_array\"), used, aligned(8))) void\n\
        ENTRIES (*first[2])(void) = { hello, hello };\nENTRIES (*named[2])(void) = { hello, hello };\n\
        int d(void) { return (dlsym(RTLD_DEFAULT, \"first\") == (void *)first)\n\
        + (dlsym(RTLD_DEFAULT, \"named\") == (void *)named); }\n";
    h.step("d", named, "replace");
}

/// Constructors and destructors with a priority each (0 for none), which print it and `version`.
fn ranked(name: &str, priorities: &[u32], version: usize) -> String {
    let mut source = String::from("#include <stdio.h>\n");
    for (i, &priority) in priorities.iter().enumerate() {
        let rank = if priority == 0 { String::new() } else { format!("({priority})") };
        for kind in ["constructor", "destructor"] {
            source += &format!(
                "__attribute__(({kind}{rank})) static void {kind}{i}(void) \
                 {{ puts(\"{kind} {name}{i} {priority} {version}\"); }}\n"
            );
        }
    }
    source + &format!("int {name}(void) {{ return {version}; }}\n")
}

/// Every object of a build with coverage or a sanitizer of GCC's has an initializer with a priority. It stays
/// among the others as long as the object has one of that name.
#[test]
fn an_initializer_keeps_its_priority_and_its_place() {
    for extra in [&[][..], &["-Wl,-z,pack-relative-relocs,-z,now"]] {
        let Some(mut h) = history(extra) else { return };
        h.t.pie("a.c", &ranked("a", &[200], 1));
        h.t.pie("b.c", &ranked("b", &[101, 200, 0], 1));
        h.t.pie("c.c", &ranked("c", &[0, 200, 101], 1));
        h.link("full");
        // The code grows, and no entry's place changes: in the object of all, and then in others.
        h.step("b", &ranked("b", &[101, 200, 0], 1000), "replace");
        h.step("c", &ranked("c", &[0, 200, 101], 100_000), "replace");
        // The sections may come in another order: each takes the place of its name.
        h.step("c", &ranked("c", &[200, 0, 101], 1_000_000), "replace");
        // Those without a priority come and go beside them.
        h.step("a", &ranked("a", &[200, 0, 0], 2), "replace");
        h.step("b", &ranked("b", &[101, 200], 3000), "replace");
        h.step("b", &ranked("b", &[0, 101, 200], 40_000), "replace");
        h.step("a", &ranked("a", &[200], 5000), "replace");
        // Another priority, one more or one less is a full link's to order.
        h.step("a", &ranked("a", &[201], 60_000), "full");
        h.step("a", &ranked("a", &[201], 7), "replace");
        h.step("a", &ranked("a", &[0], 8000), "full");
        h.step("a", &ranked("a", &[0, 200], 90_000), "full");
        h.step("b", &ranked("b", &[0, 101, 200, 200], 10), "full");
        // Two of one name stay in the object's order.
        h.step("b", &ranked("b", &[0, 101, 200, 200], 11_000), "replace");
    }
}

/// What a patch says of priorities is the full link's record, wherever patches have moved the entries. Without
/// that record no entry is taken for one without a priority.
#[test]
fn a_lost_priority_is_noticed_after_patches() {
    for forget in [false, true] {
        let Some(mut h) = history(&[]) else { return };
        h.t.pie("a.c", &ranked("a", &[200], 1));
        h.t.pie("d.c", &ranked("d", &[150], 1));
        h.link("full");
        h.step("a", &ranked("a", &[200, 0], 1000), "replace");
        h.step("b", &unit("b", 2, 2, 2), "replace");
        if forget {
            let mut records = std::fs::read_dir(h.t.dir.path()).unwrap().map(|entry| entry.unwrap().path());
            let record = records.find(|path| path.to_string_lossy().ends_with(".elf-zeroed")).unwrap();
            std::fs::remove_file(record).unwrap();
        }
        // They run with the rest now, by whichever route.
        h.t.pie("a.c", &ranked("a", &[0, 0], 20_000));
        h.unrouted();
        h.t.pie("d.c", &ranked("d", &[0], 30_000));
        h.unrouted();
    }
}
