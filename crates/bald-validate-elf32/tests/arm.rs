//! Exercise A32 and T32 entry, bridge and C code independently.
//! Every image must execute and reject state, target and ABI mutations.
#![cfg(all(target_os = "linux", not(kani)))]
#![forbid(unsafe_code)]
use bald_validate_elf::ReadError;
use bald_validate_elf32::{validate_arm, validate_i386};
use object::read::elf::{FileHeader, ProgramHeader, SectionHeader};
use object::{LittleEndian as Le, elf};
use std::fs;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::Command;

fn run(command: &mut Command) {
    let result = command.output().unwrap();
    assert!(result.status.success(), "{command:?} {result:?}");
}

fn section(data: &[u8], name: &[u8]) -> usize {
    let h = elf::FileHeader32::<Le>::parse(data).unwrap();
    h.sections(Le, data).unwrap().section_by_name(Le, name).unwrap().1.sh_offset(Le) as usize
}

fn function(data: &[u8], address: u32) -> usize {
    let h = elf::FileHeader32::<Le>::parse(data).unwrap();
    let symbols = h.sections(Le, data).unwrap().section_by_name(Le, b".symtab").unwrap().1.data(Le, data).unwrap();
    let row =
        symbols.as_chunks::<16>().0.iter().position(|s| s[4..8] == address.to_le_bytes() && s[12] == 0x12).unwrap();
    section(data, b".symtab") + 16 * row + 4
}

fn controls(inputs: &[&[u8]; 3], image: &[u8], states: [bool; 3]) {
    let [start, bridge, body] = states;
    let h = elf::FileHeader32::<Le>::parse(image).unwrap();
    let text = section(image, b".text");
    let data = section(image, b".data");
    let idx = section(image, b".ARM.exidx");
    let attrs = section(image, b".ARM.attributes");
    let exidx =
        52 + 32 * h.program_headers(Le, image).unwrap().iter().position(|p| p.p_type(Le) == elf::PT_ARM_EXIDX).unwrap();
    let invoke = text + if start { 8 } else { 12 };
    let compute = invoke + if bridge { 8 } else { 12 };
    let call = invoke + if bridge { 2 } else { 4 };
    assert_eq!(h.e_entry(Le) & 1, u32::from(start));
    assert_eq!(image[data] & 1, u8::from(body));
    assert_eq!(image[data + 4] & 1, u8::from(bridge));
    let reject = |at: usize, mask: u8, reason: &str| {
        let mut bad = image.to_vec();
        bad[at] ^= mask;
        let result = validate_arm(inputs, &bad);
        assert!(
            matches!(&result,Err(ReadError::Malformed(msg))if msg.contains(reason)),
            "{states:?} {at:#x}: {reason} {result:?}"
        );
    };
    reject(24, 1, "entry");
    reject(function(image, h.e_entry(Le)), 1, "symbol binding");
    reject(data, 1, "Thumb bit");
    reject(data + 4, 1, "Thumb bit");
    reject(data + 12, 4, "pointer");
    for (at, thumb) in [(text, start), (call, bridge)] {
        reject(at + 3, 0x10, "BL/BLX state");
        reject(at + if thumb { 2 } else { 0 }, 2, "call target");
    }
    reject(compute + if body { 2 } else { 0 }, 4, "MOVW/MOVT address");
    reject(compute + if body { 3 } else { 1 }, if body { 1 } else { 16 }, "register or opcode");
    reject(compute + if body { 10 } else { 8 }, 1, "MOVW/MOVT address");
    reject(compute + 20, 4, "ordinary ELF32 bytes");
    reject(idx, 4, "index bounds");
    reject(idx + 8, 4, "index bounds");
    reject(idx + 12, 1, "CANTUNWIND");
    reject(exidx + 24, 2, "PT_ARM_EXIDX");
    reject(attrs + 17, 1, "attributes");

    // Reverse the invoke symbol's Thumb state and agree with it in
    // both the caller and the callback. The call and destination are
    // word aligned, so switching BL/BLX preserves the displacement.
    let address = u32::from_le_bytes(image[data + 4..data + 8].try_into().unwrap());
    assert_eq!(address & 2, 0);
    assert_eq!(h.e_entry(Le) & 2, 0);
    let mut changed = image.to_vec();
    changed[function(image, address)] ^= 1;
    changed[data + 4] ^= 1;
    if start {
        changed[text + 3] ^= 0x10;
    } else {
        changed[text + 3] = if bridge { 0xeb } else { 0xfa };
    }
    let result = validate_arm(inputs, &changed);
    assert!(matches!(&result, Err(ReadError::Malformed(s)) if s.contains("symbol binding")), "{states:?} {result:?}");

    let bad_input = |object: usize, at: usize, reason: &str| {
        let mut changed = inputs[object].to_vec();
        changed[at] ^= 1;
        let mut files = inputs.to_vec();
        files[object] = &changed;
        let result = validate_arm(&files, image);
        assert!(
            matches!(&result,Err(ReadError::Unsupported(msg))if msg.contains(reason)),
            "{states:?} {reason} {result:?}"
        );
    };
    bad_input(0, section(inputs[0], b".text"), "noncanonical ARM call");
    bad_input(1, function(inputs[1], u32::from(bridge)), "function state");
    bad_input(2, section(inputs[2], b".rel.ARM.exidx") + 4, "PREL31");
    bad_input(2, section(inputs[2], b".ARM.exidx") + 4, "PREL31");
}

#[test]
#[ignore = "requires Clang ARMv7, ld.lld, qemu-arm and BALD_INTERNAL_TEST_GC_LINKER"]
fn arm_and_thumb_interworking() {
    let linker = fs::canonicalize(std::env::var_os("BALD_INTERNAL_TEST_GC_LINKER").unwrap()).unwrap();
    let fixtures = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/arm");
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    for thumb in [false, true] {
        let mode = if thumb { "-mthumb" } else { "-marm" };
        for source in ["start.S", "bridge.S", "compute.c"] {
            run(Command::new("clang")
                .current_dir(dir)
                .args([
                    "--target=armv7-linux-gnueabi",
                    mode,
                    "-O2",
                    "-ffreestanding",
                    "-fno-pic",
                    "-fno-stack-protector",
                    "-fno-unwind-tables",
                    "-fno-asynchronous-unwind-tables",
                    "-c",
                ])
                .arg(fixtures.join(source))
                .arg("-o")
                .arg(format!("{source}{thumb}.o")));
        }
    }
    for mask in 0..8 {
        let states = [1, 2, 4].map(|bit| mask & bit != 0);
        let names = ["start.S", "bridge.S", "compute.c"];
        let objects = [0, 1, 2].map(|i| format!("{}{}.o", names[i], states[i]));
        let data = objects.each_ref().map(|name| fs::read(dir.join(name)).unwrap());
        let inputs = data.each_ref().map(Vec::as_slice);
        for reference in [false, true] {
            let mut cmd = if reference { Command::new("ld.lld") } else { Command::new(&linker) };
            if !reference {
                cmd.arg0("ld.lld").args(["--no-fork", "--no-incremental"]);
            }
            run(cmd
                .current_dir(dir)
                .args(["--build-id=none", "-m", "armelf_linux_eabi", "-static", "-e", "_start", "-o", "out"])
                .args(&objects));
            let out = dir.join("out");
            let image = fs::read(&out).unwrap();
            let report = validate_arm(&inputs, &image).unwrap();
            assert_eq!((report.sections, report.fields), (6, 9));
            assert!(validate_i386(&inputs, &image).is_err());
            assert_eq!(Command::new("qemu-arm").arg(&out).status().unwrap().code(), Some(42));
            controls(&inputs, &image, states);
            if mask == 0 && !reference {
                for end in 0..image.len() {
                    assert!(validate_arm(&inputs, &image[..end]).is_err(), "accepted ARM prefix {end}");
                }
                for end in 0..inputs[2].len() {
                    let truncated = [inputs[0], inputs[1], &inputs[2][..end]];
                    assert!(validate_arm(&truncated, &image).is_err(), "accepted C input prefix {end}");
                }
            }
        }
    }
}
