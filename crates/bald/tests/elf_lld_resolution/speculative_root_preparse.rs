#![cfg(target_os = "linux")]

use bald_test_support_base::bald_as;
use bald_test_support_base::elf_core::TestDir;
use bald_test_support_drivers::{CheckedCommand, uncached};
use std::fmt::Write as _;
use std::path::PathBuf;
use std::process::Command;

#[test]
fn speculative_root_parse_errors_only_matter_for_selected_members() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut first_source = ".text\n.globl foo\nfoo: call baz\n ret\n".to_owned();
    // A partitioned archive namespace exercises the ordered/preparse route.
    for index in 0..16_384 {
        writeln!(first_source, ".globl pad_{index}\n.set pad_{index},1").unwrap();
    }
    let first = t.object("first.s", &first_source);
    let unused = t.object("unused.s", ".data\n.globl bar\nbar: .quad missing\n");
    let last = t.object("last.s", ".text\n.globl baz,bar\nbaz: ret\nbar: mov $60,%eax\n mov $37,%edi\n syscall\n");
    for object in [&first, &unused] {
        std::fs::OpenOptions::new().write(true).open(object).unwrap().set_len(8 << 20).unwrap();
    }
    let archive = t.archive("providers.a", &[&first, &unused, &last], "crsT");
    // Leave the thin archive's symbol map and ELF summary readable, but
    // invalidate a relocation payload that only a full object parse reads.
    let mut bytes = std::fs::read(&unused).unwrap();
    let shoff = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
    let count = u16::from_le_bytes(bytes[60..62].try_into().unwrap()) as usize;
    let relocation = (0..count)
        .map(|index| shoff + index * 64)
        .find(|&offset| u32::from_le_bytes(bytes[offset + 4..offset + 8].try_into().unwrap()) == 4)
        .unwrap();
    bytes[relocation + 24..relocation + 32].copy_from_slice(&u64::MAX.to_le_bytes());
    std::fs::write(&unused, bytes).unwrap();
    let linker = bald_as(t.dir.path(), "ld.lld");
    for threads in [1, 4, 16] {
        for fork in ["--fork", "--no-fork"] {
            let image = t.path(&format!("image-{threads}-{fork}"));
            // Explicit -u foo precedes the entry root bar. foo pulls baz,
            // whose member defines bar before that entry root is settled.
            uncached(&linker)
                .arg(fork)
                .arg(format!("--threads={threads}"))
                .args(["-u", "foo", "-e", "bar", "-o"])
                .arg(&image)
                .arg(&archive)
                .checked_as("link with unselected malformed root provider");
            assert_eq!(Command::new(&image).status().unwrap().code(), Some(37));
        }
    }
    let required = uncached(&linker)
        .args(["--no-fork", "-u", "bar", "-o"])
        .arg(t.path("required"))
        .arg(&archive)
        .output()
        .unwrap();
    assert!(!required.status.success(), "a selected malformed provider must still fail");
}

#[test]
fn cached_member_references_match_the_ordinary_engine_across_buckets() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("start.s", ".text\n.globl _start\n_start: jmp f0\n");
    // At least 64 members give the one-pass map multiple buckets. Alternate
    // hidden and ordinary references and leave a second provider unloaded.
    let mut members = Vec::new();
    for i in 0..64 {
        let mut source = format!(".text\n.globl f{i}\nf{i}:\n");
        if i == 63 {
            source.push_str("mov $60,%eax\nmov $37,%edi\nsyscall\n");
        } else {
            if i % 2 == 0 {
                writeln!(source, ".hidden f{}", i + 1).unwrap();
            }
            writeln!(source, "jmp f{}", i + 1).unwrap();
        }
        members.push(t.object(&format!("member{i}.s"), &source));
    }
    let later = t.object("later.s", ".text\n.globl f15\nf15: mov $60,%eax\nmov $1,%edi\nsyscall\n");
    let mut paths: Vec<_> = members.iter().map(std::path::PathBuf::as_path).collect();
    paths.push(&later);
    let archive = t.archive("providers.a", &paths, "crs");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let image = t.path("image");
    let shared = t.path("def.so");
    uncached(&linker).args(["--no-fork", "-shared"]).arg(&later).arg("-o").arg(&shared).checked_output();

    for threads in [1, 4] {
        let link = || {
            let mut command = uncached(&linker);
            command
                .args(["--no-fork", "--no-incremental", "--gc-sections"])
                .arg(format!("--threads={threads}"))
                .arg(&entry)
                .arg("-o")
                .arg(&image);
            command
        };
        link().arg(&archive).checked_output();
        assert_eq!(Command::new(&image).status().unwrap().code(), Some(37));
        let out = link().env("BALD_INTERNAL_VERIFY_ONEPASS", "1").arg(&archive).checked_output();
        let diagnostics = String::from_utf8_lossy(&out.stderr);
        assert!(diagnostics.contains("verified one-pass extraction"), "{diagnostics}");

        // f14's hidden reference must still select the archive definition
        // when a shared library advertises the same name.
        link().arg("--as-needed").arg(&shared).arg(&archive).checked_output();
        assert_eq!(Command::new(&image).status().unwrap().code(), Some(37));
    }
}

/// `second.o`'s reference to `foo` is met by the member that `first.o` leads
/// to, but only after the relaxation has proposed `foo`'s first provider.
/// Whether that happens may depend on how tasks interleave in other links, so
/// refusing the plan then would let the member order vary from run to run.
#[test]
fn a_provider_proposed_too_early_does_not_refuse_the_one_pass_plan() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let unused = t.object("unused.s", ".globl foo\nfoo: ret\n");
    let used = t.object("used.s", ".globl bar\n.weak foo\nbar: ret\nfoo: ret\n");
    let chain = t.object("chain.s", ".globl chain\nchain: jmp bar\n");
    let archive = t.archive("chain.a", &[&unused, &used, &chain], "crs");
    let first = t.object("first.s", ".globl _start\n_start: jmp chain\n");
    let second = t.object("second.s", "call foo\n");
    let linker = bald_as(t.dir.path(), "ld.lld");
    for threads in [1, 4] {
        let out = uncached(&linker)
            .args(["--no-fork", "--no-incremental"])
            .arg(format!("--threads={threads}"))
            .env("BALD_INTERNAL_VERIFY_ONEPASS", "1")
            .args([&archive, &first, &second])
            .arg("-o")
            .arg(t.path("image"))
            .checked_output();
        let diagnostics = String::from_utf8_lossy(&out.stderr);
        assert!(diagnostics.contains("verified one-pass extraction: 4 inputs live"), "{diagnostics}");
    }
}

/// A COMMON or a weak hidden reference can require the ordinary engine
/// without adding a root. The entry and `-u` can start an archive chain.
#[test]
fn shared_definitions_are_considered_when_an_archive_can_load() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let idle = t.object("idle.s", ".globl _start\n_start: ret\n");
    let entry = t.object("entry.s", ".globl _start\n_start: jmp pick@PLT\n");
    let common = t.object("common.s", ".comm pick,4,4\n.globl _start\n_start: ret\n");
    let local = t.object("local.s", ".globl _start\n.weak pick\n.hidden pick\n_start: jmp pick@PLT\n");
    let member = t.object("pick.s", ".globl pick\n.type pick,@function\npick: ret\n");
    let indirect = t.object("via.s", ".globl via\nvia: jmp pick@PLT\n");
    let archive = t.archive("providers.a", &[&member, &indirect], "crs");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let shared = t.path("lib.so");
    let image = t.path("result");

    for style in ["--hash-style=gnu", "--hash-style=sysv"] {
        uncached(&linker).args(["--no-fork", "-shared", style]).arg(&member).arg("-o").arg(&shared).checked_output();
        for threads in [1, 4] {
            for (root, first, flags, count) in [
                (&idle, &shared, &[][..], Some(2)),
                (&entry, &shared, &[], Some(2)),
                (&entry, &archive, &[], Some(3)),
                (&idle, &shared, &["-u", "via"], Some(3)),
                (&idle, &shared, &["-e", "via"], Some(3)),
                (&common, &shared, &[], None),
                (&local, &shared, &[], None),
            ] {
                let last = if first == &shared { &archive } else { &shared };
                let link = || {
                    let mut command = uncached(&linker);
                    command
                        .args(["--no-fork", "--no-incremental", "--no-as-needed"])
                        .arg(format!("--threads={threads}"))
                        .args(flags)
                        .args([root, first, last])
                        .arg("-o")
                        .arg(&image);
                    command
                };
                link().checked_output();
                let ordinary = std::fs::read(&image).unwrap();
                let result = link().env("BALD_INTERNAL_VERIFY_ONEPASS", "1").checked_output();
                let text = String::from_utf8_lossy(&result.stderr);
                if let Some(count) = count {
                    assert!(text.contains(&format!("verified one-pass extraction: {count} inputs live")), "{text}");
                } else {
                    assert!(!text.contains("verified one-pass extraction"), "{text}");
                }
                assert!(ordinary == std::fs::read(&image).unwrap(), "{root:?} {first:?} {style} {flags:?}");
            }
        }
    }
}

/// A shared library can be the first reference that pulls a member from
/// an earlier archive. Follow its references in depth-first order even
/// where the definitions are all strong.
#[test]
fn shared_references_to_an_earlier_archive_preserve_member_order() {
    use bald_test_support_host_tools::elf_image::Image;
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("entry.s", ".globl _start\n_start: ret\n");
    let mut member = |name: &str, body: &str, id: u8| {
        t.object(
            &format!("{name}.s"),
            &format!(
                ".globl {name}\n.type {name},@function\n{name}:\n{body}ret\n.section .members,\"a\"\n.byte {id}\n"
            ),
        )
    };
    let first = member("first", ".globl third, second\ncall third@PLT\ncall second@PLT\n", 1);
    let second = member("second", "", 2);
    let third = member("third", "", 3);
    let archive = t.archive("providers.a", &[&first, &second, &third], "crs");
    let strong = t.object("strong.s", ".data\n.quad first\n");
    let weak = t.object("weak.s", ".weak first\n.data\n.quad first\n");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let shared = t.path("lib.so");
    let output = t.path("image");
    for style in ["--hash-style=gnu", "--hash-style=sysv"] {
        for (reference, definition, before, plan) in [
            (&strong, None, true, true),
            (&strong, None, false, false),
            (&weak, None, true, false),
            // The first member also references a definition read at the
            // very same time. Its position in .dynsym can decide the load.
            (&strong, Some(&second), true, true),
        ] {
            uncached(&linker)
                .args(["--no-fork", "-shared", style])
                .arg(reference)
                .args(definition)
                .arg("-o")
                .arg(&shared)
                .checked_output();
            let inputs = if before { [&archive, &shared] } else { [&shared, &archive] };
            for flags in [
                ["--threads=1", "--as-needed", "--allow-shlib-undefined"],
                ["--threads=4", "--no-as-needed", "--no-allow-shlib-undefined"],
            ] {
                let link = || {
                    let mut command = uncached(&linker);
                    command
                        .args(["--no-fork", "--no-incremental"])
                        .args(flags)
                        .arg(&entry)
                        .args(inputs)
                        .arg("-o")
                        .arg(&output);
                    command
                };
                link().checked_output();
                let bytes = std::fs::read(&output).unwrap();
                if plan {
                    let image = Image::read(&output);
                    assert_eq!(image.contents(image.expect(".members")), &[1, 3, 2]);
                }
                let checked = link().env("BALD_INTERNAL_VERIFY_ONEPASS", "1").checked_output();
                let diag = String::from_utf8_lossy(&checked.stderr);
                assert_eq!(
                    diag.contains("verified one-pass extraction"),
                    plan,
                    "{reference:?} {inputs:?} {flags:?} {diag}"
                );
                assert!(bytes == std::fs::read(&output).unwrap(), "{reference:?} {inputs:?} {flags:?}");
            }
        }
    }
}

/// Swapping a library's only reference and only definition preserves
/// both lists in isolation. The member pulled in for the reference sees
/// the library's definition only if it was read first.
#[test]
fn cached_selection_preserves_the_interleaving_in_dynsym() {
    use bald_test_support_host_tools::elf_image::Image;
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("entry.s", ".globl _start\n_start: ret\n");
    let caller =
        t.object("caller.s", ".globl caller\ncaller: call callee@PLT\nret\n.section .members,\"a\"\n.byte 1\n");
    let callee = t.object("callee.s", ".globl callee\ncallee: ret\n.section .members,\"a\"\n.byte 2\n");
    let library = t.archive("providers.a", &[&caller, &callee], "crs");
    let reference = t.object("ref.s", ".data\n.quad caller\n");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let shared = t.path("lib.so");
    let output = t.path("image");
    let cache = t.path("cache");
    for (objects, expected) in
        [([&reference, &callee], &[1u8, 2][..]), ([&callee, &reference], &[1]), ([&reference, &callee], &[1, 2])]
    {
        uncached(&linker)
            .args(["--no-fork", "-shared", "--hash-style=sysv"])
            .args(objects)
            .arg("-o")
            .arg(&shared)
            .checked_output();
        for cached in [true, false] {
            let mut command = uncached(&linker);
            if cached {
                command.env("BALD_CACHE", &cache);
            }
            command
                .args(["--no-fork", "--no-incremental"])
                .args([&entry, &library, &shared])
                .arg("-o")
                .arg(&output)
                .checked_output();
            let image = Image::read(&output);
            assert_eq!(image.contents(image.expect(".members")), expected, "{objects:?}, cache {cached}");
        }
    }
}

/// A member needed only for -e joins after the last input. A forced
/// symbol is already pending when its archive is reached.
#[test]
fn entry_and_forced_symbol_load_the_same_member_at_different_positions() {
    use bald_test_support_host_tools::elf_image::Image;
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("late.s", ".globl late\nlate: ret\n.section .members,\"a\"\n.byte 5\n");
    let archive = t.archive("late.a", &[&entry], "crs");
    let other = t.object("other.s", ".section .members,\"a\"\n.byte 3\n");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let output = t.path("output");
    for (flags, expected) in [(&["-e", "late"][..], [3, 5]), (&["-e", "late", "-u", "late"], [5, 3])] {
        for verify in [false, true] {
            let result = uncached(&linker)
                .args(["--no-fork", "--no-incremental"])
                .env("BALD_INTERNAL_VERIFY_ONEPASS", if verify { "1" } else { "0" })
                .args(flags)
                .args([&archive, &other])
                .arg("-o")
                .arg(&output)
                .checked_output();
            if verify {
                assert!(String::from_utf8_lossy(&result.stderr).contains("verified one-pass extraction"));
            }
            let image = Image::read(&output);
            assert_eq!(image.contents(image.expect(".members")), expected, "{flags:?}, verify {verify}");
        }
    }
}

#[test]
fn archive_roots_keep_their_order_across_blocks_and_files() {
    use bald_test_support_host_tools::elf_image::Image;
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut entry = ".globl _start\n_start: ret\n.data\n".to_string();
    let mut first = ".data\n.quad third, second\n".to_string();
    for i in 0..1024 {
        writeln!(entry, ".quad fill{i}").unwrap();
        writeln!(first, ".globl fill{i}\n.set fill{i},first").unwrap();
    }
    // Only the second block refers to fourth. The first member also
    // brings in third before second, which share a weak definition.
    entry.push_str(".quad fourth, second, third\n");
    let entry = t.object("entry.s", &entry);
    let later = t.object("later.s", ".data\n.quad fifth\n");
    let mut member = |name: &str, id: u8, body: &str| {
        t.object(&format!("{name}.s"), &format!(
            ".text\n.globl {name}\n{name}: ret\n.section .members,\"a\"\n.byte {id}\n.weak preference\n.set preference,{id}\n{body}"
        ))
    };
    let first = member("first", 1, &first);
    let second = member("second", 2, "");
    let third = member("third", 3, "");
    let fourth = member("fourth", 4, "");
    let fifth = member("fifth", 5, "");
    let sixth = member("sixth", 6, "");
    let archive = t.archive("providers.a", &[&third, &second, &sixth, &first, &fifth, &fourth], "crs");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let output = t.path("image");
    for (objects, order) in [([&entry, &later], [6, 1, 3, 2, 4, 5]), ([&later, &entry], [6, 5, 1, 3, 2, 4])] {
        let link = || {
            let mut command = uncached(&linker);
            command
                .args(["--no-fork", "--no-incremental", "--threads=4", "-u", "sixth"])
                .arg(&archive)
                .args(objects)
                .arg("-o")
                .arg(&output);
            command
        };
        link().checked_output();
        let image = Image::read(&output);
        assert_eq!(image.contents(image.expect(".members")), order);
        let bytes = std::fs::read(&output).unwrap();
        let checked = link().env("BALD_INTERNAL_VERIFY_ONEPASS", "1").checked_output();
        assert!(String::from_utf8_lossy(&checked.stderr).contains("verified one-pass extraction"));
        assert!(bytes == std::fs::read(&output).unwrap());
    }
}

#[test]
fn member_references_with_competing_definitions_are_all_reconsidered() {
    let Some(mut t) = TestDir::x86_64() else { return };
    let mut first = ".globl provider\nprovider: ret\n.data\n.quad cycle\n".to_string();
    let mut other = ".globl other\nother: ret\n".to_string();
    for i in 0..1025 {
        writeln!(first, ".globl need{i}\n.set need{i},11").unwrap();
        writeln!(other, ".weak need{i}\n.set need{i},42").unwrap();
    }
    let first = t.object("first.s", &first);
    let other = t.object("other.s", &other);
    let indirect = t.object("indirect.s", ".globl indirect\nindirect: jmp other\n");
    let cycle = t.object("cycle.s", ".globl cycle\ncycle: jmp provider\n");
    let root = t.object("root.s", ".globl root\nroot: jmp indirect\n");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let image = t.path("image");
    for count in [1, 1024, 1025] {
        let mut query = ".data\n.globl demand\ndemand:\n".to_string();
        for i in 0..count {
            writeln!(query, ".quad need{i}").unwrap();
        }
        let query = t.object(&format!("query{count}.s"), &query);
        let archive = t.archive(&format!("chain{count}.a"), &[&first, &other, &indirect, &cycle, &root, &query], "crs");
        // When the entry also requests root, the longer chain reaches other
        // before query is read. Otherwise the first provider and its cycle load.
        for (next, exit, live) in [("", 11, 4), (".quad root\n", 42, 5)] {
            let entry = t.object(
                &format!("entry{count}_{exit}.s"),
                &format!(".globl _start\n_start: mov demand(%rip),%edi\n mov $60,%eax\n syscall\n.data\n{next}"),
            );
            for threads in [1, 4] {
                let link = || {
                    let mut cmd = uncached(&linker);
                    cmd.args(["--no-fork", "--no-incremental"])
                        .arg(format!("--threads={threads}"))
                        .arg(&entry)
                        .arg(&archive)
                        .arg("-o")
                        .arg(&image);
                    cmd
                };
                link().checked_output();
                assert_eq!(Command::new(&image).status().unwrap().code(), Some(exit));
                let out = link().env("BALD_INTERNAL_VERIFY_ONEPASS", "1").checked_output();
                let text = String::from_utf8_lossy(&out.stderr);
                assert!(text.contains(&format!("verified one-pass extraction: {live} inputs live")), "{text}");
            }
        }
    }
}

#[test]
fn strong_member_dependencies_contribute_sections_in_reference_order() {
    use bald_test_support_host_tools::elf_image::Image;
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("entry.s", ".globl _start\n_start: call third\n");
    let mut member = |name: &str, id: u8, body: &str| {
        t.object(
            &format!("{name}.s"),
            &format!(".globl {name}\n{name}: ret\n.section .members,\"a\"\n.byte {id}\n{body}"),
        )
    };
    let first = member("first", 1, "");
    let second = member("second", 2, "");
    let third = member("third", 3, ".data\n.quad first, second\n");
    // All three load when the linker reaches third. Reading them in
    // archive order would produce [1, 2, 3] with the same live set.
    let archive = t.archive("providers.a", &[&first, &second, &third], "crs");
    let linker = bald_as(t.dir.path(), "ld.lld");
    let output = t.path("image");
    for flag in ["--threads=1", "--threads=4"] {
        let link = || {
            let mut command = uncached(&linker);
            command.args(["--no-fork", "--no-incremental", flag]).arg(&entry).arg(&archive).arg("-o").arg(&output);
            command
        };
        link().checked_output();
        let image = Image::read(&output);
        assert_eq!(image.contents(image.expect(".members")), &[3, 1, 2]);
        let bytes = std::fs::read(&output).unwrap();
        let checked = link().env("BALD_INTERNAL_VERIFY_ONEPASS", "1").checked_output();
        assert!(String::from_utf8_lossy(&checked.stderr).contains("verified one-pass extraction"));
        assert!(bytes == std::fs::read(&output).unwrap());
    }
}

/// Every name has a strong definition in one archive and a weak one in
/// another, and every member refers on to both. Each member is then first
/// reached late, and again and again at earlier points, along the whole chain:
/// passing on all of those times took a time quadratic in the members.
#[test]
fn load_times_that_keep_falling_along_a_chain_are_settled_in_read_order() {
    const MEMBERS: usize = 80;
    let Some(mut t) = TestDir::x86_64() else { return };
    let entry = t.object("entry.s", ".globl _start\n_start: call m0\n");
    let mut archive = |which: &str| {
        let members: Vec<_> = (0..MEMBERS)
            .map(|i| {
                let (next, far) = ((i + 1) % MEMBERS, i * 3 % MEMBERS);
                let weak = if which == "q" { format!(".weak m{i}\nm{i}: ret\n") } else { String::new() };
                let source = format!(".globl {which}{i}\n{which}{i}: ret\n{weak}.data\n.quad m{next}, q{far}\n");
                t.object(&format!("{which}{i}.s"), &source)
            })
            .collect();
        t.archive(&format!("{which}.a"), &members.iter().map(PathBuf::as_path).collect::<Vec<_>>(), "crs")
    };
    let archives = [archive("m"), archive("q")];
    let linker = bald_as(t.dir.path(), "ld.lld");
    let link = |name: &str, settings: &[(&str, &str)]| {
        let output = t.path(name);
        let mut command = uncached(&linker);
        command.args(["--no-fork", "--no-incremental"]).arg(&entry).args(&archives).arg("-o").arg(&output);
        let stderr = command.envs(settings.iter().copied()).checked_output().stderr;
        (std::fs::read(output).unwrap(), String::from_utf8_lossy(&stderr).into_owned())
    };
    let (ordered, _) = link("ordered", &[("BALD_INTERNAL_NO_ONEPASS", "1")]);
    let (planned, _) = link("planned", &[]);
    assert!(planned == ordered, "the two engines load members in different orders");
    let (_, verified) = link("verified", &[("BALD_INTERNAL_VERIFY_ONEPASS", "1")]);
    assert!(verified.contains("verified one-pass extraction"), "{verified}");
}
