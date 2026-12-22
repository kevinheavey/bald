use bald_elf_abi::Sym;
use bald_elf_types::Arch;
use bald_output_dyn_symbols::write_symbol_payloads;
use bald_parallel_write::image::ImageMut;
use bytemuck::Zeroable;

#[test]
fn narrowing_and_table_size_errors_precede_all_writes() {
    let mut wide = Sym::zeroed();
    wide.st_value = 1 << 32;
    // Failure in the last row, or a validated range one record too short.
    for (last, end) in [(wide, 40), (Sym::zeroed(), 24)] {
        let mut image = [0xa5; 40];
        let result = write_symbol_payloads(
            &mut ImageMut::new(&mut image),
            Arch::X86,
            Some((0..3, "/ld")),
            (4..7, b"\0A\0"),
            (8..end, &[Sym::zeroed(), last]),
            <[u8]>::copy_from_slice,
        );
        assert!(result.is_err());
        assert_eq!(image, [0xa5; 40]);
    }
}

#[test]
fn empty_table_ranges_leave_only_interpreter_bytes() {
    let mut image = [0; 8];
    write_symbol_payloads(
        &mut ImageMut::new(&mut image),
        Arch::X86_64,
        Some((1..4, "/ld")),
        (0..0, b"\0A\0"),
        (0..0, &[Sym::zeroed()]),
        <[u8]>::copy_from_slice,
    )
    .unwrap();
    assert_eq!(&image, b"\0/ld\0\0\0\0");
}
