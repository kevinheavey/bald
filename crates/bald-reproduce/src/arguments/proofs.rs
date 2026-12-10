use super::{Group, ResponseSyntax};
use bald_driver_options::Driver;

fn check_output_operand(driver: Driver) {
    let grammar = ResponseSyntax::Linker { driver, coff_output: false };
    let choices = ["--", "--reproduce", "-L", "-filelist", "--rsp-quoting", "-o", ""];
    let operand = choices[usize::from(kani::any::<u8>()) % choices.len()];
    let name = choices[usize::from(kani::any::<u8>()) % choices.len()];
    let words = ["-o", operand, "-L", name];
    let mut groups = grammar.groups(&words);
    let Some(Group::Words { head, values }) = groups.next() else { unreachable!() };
    assert_eq!(head, "-o");
    assert_eq!(values.len(), 1);
    assert!(std::ptr::eq(values[0], operand));
    let Some(Group::Words { head, values }) = groups.next() else { unreachable!() };
    assert_eq!(head, "-L");
    assert_eq!(values.len(), 1);
    assert!(std::ptr::eq(values[0], name));
    assert!(groups.next().is_none());
    kani::cover!(operand == "--" && name == "-filelist");
}

#[kani::proof]
#[kani::unwind(16)]
fn elf_capture_consumes_the_output_operand() {
    check_output_operand(Driver::Elf);
}

#[kani::proof]
#[kani::unwind(16)]
fn gnu_elf_capture_consumes_the_output_operand() {
    check_output_operand(Driver::Gnu);
}

#[kani::proof]
#[kani::unwind(16)]
fn gnu_pe_capture_consumes_the_output_operand() {
    check_output_operand(Driver::GnuPe);
}

#[kani::proof]
#[kani::unwind(16)]
fn macho_capture_consumes_the_output_operand() {
    check_output_operand(Driver::Macho);
}

#[kani::proof]
#[kani::unwind(16)]
fn mingw_capture_consumes_the_output_operand() {
    check_output_operand(Driver::Mingw);
}

#[kani::proof]
#[kani::unwind(20)]
fn wasm_capture_preserves_claimed_delimiter_and_entire_literal_tail() {
    let choices = ["--", "--reproduce", "--rsp-quoting", "-L", "-o", "file"];
    let operand = choices[usize::from(kani::any::<u8>()) % choices.len()];
    let file = choices[usize::from(kani::any::<u8>()) % choices.len()];
    let words = ["--export-if-defined", operand, "--", file, "--reproduce"];
    let mut groups = ResponseSyntax::Wasm.groups(&words);
    let Some(Group::Words { head, values }) = groups.next() else { unreachable!() };
    assert_eq!(head, "--export-if-defined");
    assert_eq!(values.len(), 1);
    assert!(std::ptr::eq(values[0], operand));
    let Some(Group::LiteralTail(paths)) = groups.next() else { unreachable!() };
    assert!(std::ptr::eq(paths, &words[3..]));
    assert!(groups.next().is_none());
    kani::cover!(operand == "--" && file == "--reproduce");
}

#[kani::proof]
#[kani::unwind(24)]
fn macho_compound_operands_relocate_only_the_section_input_file() {
    use super::MachOOperands;

    // Expected roles are keyed by the operand position in the command line.
    let options = [
        ("-sectcreate", 3, true),
        ("-sectorder", 3, true),
        ("-segcreate", 3, true),
        ("-add_empty_section", 2, false),
        ("-alias", 2, false),
        ("-move_to_ro_segment", 2, false),
        ("-move_to_rw_segment", 2, false),
        ("-platform_version", 3, false),
        ("-rename_section", 4, false),
        ("-rename_segment", 2, false),
        ("-sectalign", 3, false),
        ("-section_order", 2, false),
        ("-sectobjectsymbols", 2, false),
        ("-seg_page_size", 2, false),
        ("-segaddr", 2, false),
        ("-segprot", 3, false),
    ];
    let (head, arity, has_file) = options[usize::from(kani::any::<u8>() & 15)];
    let index = usize::from(kani::any::<u8>() & 3);
    kani::assume(index < arity);
    let words = ["input.o", "-L", "--", ""];
    let word = words[usize::from(kani::any::<u8>() & 3)];
    let exists: bool = kani::any();
    let archived = "archived";
    let policy = MachOOperands::for_option(head).unwrap();
    let mut probed = false;
    let actual = policy.replay(index, word, |name| {
        assert!(std::ptr::eq(name, word));
        probed = true;
        if exists { archived } else { name }
    });
    assert_eq!(probed, has_file && index == 2);
    assert!(std::ptr::eq(actual, if has_file && index == 2 && exists { archived } else { word }));
    kani::cover!(has_file && index == 1 && exists && word == "input.o");
    kani::cover!(index == 3 && exists && !probed);
}
