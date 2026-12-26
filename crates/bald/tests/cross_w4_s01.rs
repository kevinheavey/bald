//! SPARC scratch registers are identified by st_name == 0, even when a
//! nonzero string offset would display as the same empty name.
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::bald_ok;
use bald_test_support_host_tools::elf_image::Image;
use std::process::Command;

fn merged(mode: &str) -> Option<Image> {
    let t = TestDir::with_tools(&["yaml2obj"])?;
    let yaml = t.write(
        "regs.yaml",
        "--- !ELF
FileHeader:
  Class: ELFCLASS64
  Data: ELFDATA2MSB
  Type: ET_REL
  Machine: EM_SPARCV9
Symbols:
  - { Name: '', Type: 0xd, Binding: STB_GLOBAL, Value: 2 }
  - { Name: state, Type: 0xd, Binding: STB_GLOBAL, Value: 6 }
",
    );
    let object = t.path("regs.o");
    output_ok(Command::new("yaml2obj").arg(yaml).arg("-o").arg(&object), "yaml2obj");
    let out = t.path("out");
    bald_ok(&out, &[mode], &[&object, &object]);
    Some(Image::read(&out))
}

fn check_registers(image: &Image, table: &str) -> Vec<u64> {
    let symbols = image.expect(table);
    let strings = image.contents(&image.sections[symbols.link as usize]);
    let mut indices = Vec::new();
    let mut registers = Vec::new();
    for (index, entry) in image.contents(symbols).as_chunks::<24>().0.iter().enumerate() {
        if entry[4] & 15 != 13 {
            continue;
        }
        assert_eq!(&entry[4..8], &[0x1d, 0, 0, 0]);
        let name = u32::from_be_bytes(entry[..4].try_into().unwrap()) as usize;
        let register = u64::from_be_bytes(entry[8..16].try_into().unwrap());
        match register {
            2 => assert_eq!(name, 0, "scratch register has a name offset"),
            6 => assert!(strings[name..].starts_with(b"state\0")),
            _ => panic!("unexpected register {register}"),
        }
        registers.push(register);
        indices.push(index as u64);
    }
    registers.sort_unstable();
    assert_eq!(registers, [2, 6]);
    indices
}

#[test]
fn partial_link_keeps_scratch_unnamed() {
    let Some(image) = merged("-r") else { return };
    check_registers(&image, ".symtab");
}

#[test]
fn dynamic_tags_point_to_merged_registers() {
    let Some(image) = merged("-shared") else { return };
    let indices = check_registers(&image, ".dynsym");
    let mut tags: Vec<_> = image
        .contents(image.expect(".dynamic"))
        .as_chunks::<16>()
        .0
        .iter()
        .filter(|entry| entry[..8] == 0x7000_0001_u64.to_be_bytes())
        .map(|entry| u64::from_be_bytes(entry[8..].try_into().unwrap()))
        .collect();
    tags.sort_unstable();
    assert_eq!(tags, indices);
}
