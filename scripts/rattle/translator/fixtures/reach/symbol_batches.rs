use bald_elf_abi::Sym;
use bald_output_symbols64::{Batch, copy_name};
use bytemuck::Zeroable;

fn main() {
    // Include every endpoint at which the overlapping copies change width.
    let mut names = Vec::new();
    for len in 0..258 {
        let name: Vec<u8> = (0..len).map(|i| ((i * 13 + len) % 255 + 1) as u8).collect();
        let mut bytes = vec![153u8; len + 2];
        copy_name(&name, &mut bytes[1..len + 1]);
        assert_eq!(bytes[0], 153);
        assert_eq!(bytes[len + 1], 153);
        assert_eq!(&bytes[1..len + 1], name.as_slice());
        names.push(name);
    }
    let mut entries = Vec::new();
    let mut expected = Vec::new();
    for (i, name) in names.iter().enumerate() {
        let mut sym = Sym::zeroed();
        sym.st_name = 0x7fff;
        sym.st_info = 3;
        sym.st_shndx = 7;
        sym.st_value = 33 * i as u64;
        entries.push((sym, name.as_slice()));
        expected.extend_from_slice(name);
        expected.push(0);
    }
    for unnamed in [false, true] {
        let mut strings = vec![0xcc; expected.len() + 2];
        let mut symbols = vec![Sym::zeroed(); entries.len()];
        let mut separate = vec![Sym::zeroed(); entries.len()];
        let combined = Batch::new(&entries, bytemuck::cast_slice_mut(&mut symbols));
        let staged = Batch::new(&entries, bytemuck::cast_slice_mut(&mut separate));
        let output = &mut strings[1..expected.len() + 1];
        if unnamed {
            combined.write::<true>(output, 17);
            staged.write_entries::<true>(17);
        } else {
            combined.write::<false>(output, 17);
            staged.write_entries::<false>(17);
        }
        assert_eq!(&strings[1..expected.len() + 1], expected.as_slice());
        assert_eq!(strings[0], 0xcc);
        assert_eq!(strings[expected.len() + 1], 0xcc);
        let mut offset = 17;
        for (i, &(mut sym, name)) in entries.iter().enumerate() {
            sym.st_name = if unnamed { 0 } else { offset };
            assert_eq!(bytemuck::bytes_of(&symbols[i]), bytemuck::bytes_of(&sym));
            assert_eq!(bytemuck::bytes_of(&separate[i]), bytemuck::bytes_of(&sym));
            offset += name.len() as u32 + 1;
        }
    }
    println!("entries {} bytes {}", entries.len(), expected.len());
}
