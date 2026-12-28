//! A nonzero offset to an empty string prints like #scratch but loses the ABI marker.
use bald_test_support_base::elf_core::{TestDir, output_ok};
use bald_test_support_base::elf_tools::bald_ok;
use bald_test_support_host_tools::elf_image::Image;
use std::process::Command;

#[test]
fn final_symtab_distinguishes_scratch_and_named_registers() {
    let Some(t) = TestDir::with_tools(&["yaml2obj"]) else { return };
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
    for flavor in ["ld.bfd", "ld.lld"] {
        let out = t.path("out");
        bald_ok(&out, &["-flavor", flavor, "-shared"], &[&object]);
        let image = Image::read(&out);
        let table = image.expect(".symtab");
        let strings = image.contents(&image.sections[table.link as usize]);
        let mut registers = Vec::new();
        for entry in image.contents(table).as_chunks::<24>().0 {
            if entry[4] != 0x1d {
                continue;
            }
            let register = u64::from_be_bytes(entry[8..16].try_into().unwrap());
            let name = u32::from_be_bytes(entry[..4].try_into().unwrap()) as usize;
            match register {
                2 => assert_eq!(name, 0, "{flavor}: scratch register has a name offset"),
                6 => assert!(strings[name..].starts_with(b"state\0")),
                _ => panic!("unexpected register {register}"),
            }
            registers.push(register);
        }
        registers.sort_unstable();
        assert_eq!(registers, [2, 6]);
    }
}
