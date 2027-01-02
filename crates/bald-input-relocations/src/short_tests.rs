use super::{RelaTables, parse};
use bald_elf_abi::{Rela, Shdr};
use bald_elf_types::{SHF_ALLOC, SHT_CREL, SHT_PROGBITS, SHT_RELA, SHT_SYMTAB};
use bald_input_storage::LinkStorage;

fn object() -> (Vec<u8>, Vec<Shdr>) {
    let mut headers: Vec<Shdr> = vec![bytemuck::Zeroable::zeroed(); 2];
    headers[1].sh_type = SHT_SYMTAB;
    (vec![0; 33], headers)
}

fn add((bytes, headers): &mut (Vec<u8>, Vec<Shdr>), kind: u32, table: &[u8]) -> usize {
    let index = headers.len();
    let mut target: Shdr = bytemuck::Zeroable::zeroed();
    target.sh_type = SHT_PROGBITS;
    target.sh_flags = SHF_ALLOC;
    target.sh_size = 512;
    headers.push(target);
    let mut header: Shdr = bytemuck::Zeroable::zeroed();
    header.sh_link = 1;
    header.sh_type = kind;
    header.sh_info = index as u32;
    header.sh_entsize = size_of::<Rela>() as u64;
    header.sh_offset = bytes.len() as u64;
    header.sh_size = table.len() as u64;
    bytes.extend_from_slice(table);
    headers.push(header);
    index
}

fn read<'link>(
    par: &bald_par::Par,
    storage: &'link LinkStorage,
    (data, sections): &'link (Vec<u8>, Vec<Shdr>),
) -> RelaTables<'link> {
    parse(par, storage, "slots.o", data, sections, (1, Some(1)), (sections.len() - 2) / 2).unwrap().relas
}

#[test]
fn short_tables_survive_a_full_width_decode_and_an_edit() {
    bald_test_support_par::par(|par| {
        let storage = LinkStorage::new();
        let mut obj = object();
        let first = add(&mut obj, SHT_CREL, &[20, 8, 16]);
        // The second row's relocation type (1024) cannot fit the compact representation.
        let wide = add(&mut obj, SHT_CREL, &[20, 8, 10, 128, 8]);
        let last = add(&mut obj, SHT_CREL, &[12, 32]);
        let rows = [Rela { r_offset: 7, r_info: 2, r_addend: -77 }];
        let ordinary = add(&mut obj, SHT_RELA, bytemuck::cast_slice(&rows));
        let before = read(par, &storage, &obj);
        assert!(before.get(first).is_compact());
        assert!(!before.get(wide).is_compact());
        assert!(before.get(last).is_compact());
        assert_eq!(before.compact.len(), 3);
        assert_eq!(before.tables.len(), 2);
        assert!(before.get(usize::MAX).is_empty());
        let edited = before.replaced(&storage, obj.1.len(), first, &rows);
        for tables in [before, edited] {
            let item = tables.get(wide).at(1);
            assert_eq!((item.r_offset, item.r_info), (2, 1024));
            assert_eq!({ tables.get(last).at(0).r_offset }, 4);
            let name = tables.get(ordinary).at(0);
            assert_eq!((name.r_offset, name.r_addend), (7, -77));
        }
        assert_eq!({ before.get(first).at(1).r_offset }, 3);
        assert_eq!({ edited.get(first).at(0).r_offset }, 7);
        assert!(!before.get(first).same_storage(edited.get(first)));
        assert!(before.get(last).same_storage(edited.get(last)));
    });
}

#[test]
fn the_largest_count_shares_rows_and_the_next_count_uses_a_table() {
    bald_test_support_par::par(|par| {
        let storage = LinkStorage::new();
        let mut obj = object();
        // ULEB128 headers with explicit addends, followed by unit offset steps.
        let mut small = vec![0xfc, 0x0f];
        small.extend([8; 255]);
        let mut large = vec![0x84, 0x10];
        large.extend([8; 256]);
        let empty = add(&mut obj, SHT_CREL, &[4]);
        let first = add(&mut obj, SHT_CREL, &small);
        let full = add(&mut obj, SHT_CREL, &large);
        let cold = add(&mut obj, SHT_CREL, &small);
        obj.1[cold].sh_flags = 0;
        let last = add(&mut obj, SHT_CREL, &small);
        let parsed = parse(par, &storage, "slots.o", &obj.0, &obj.1, (1, Some(1)), 5).unwrap();
        let tables = parsed.relas;
        assert_eq!(parsed.alloc_rela_count, 766);
        assert!(tables.get(cold).is_empty());
        assert_eq!(parsed.lazy.len(), 1);
        assert_eq!(parsed.lazy[0].target() as usize, cold);
        let lazy = parsed.lazy[0].decoded().unwrap();
        assert_eq!(lazy.len(), 255);
        assert_eq!({ lazy.at(254).r_offset }, 255);
        assert!(tables.get(empty).is_empty());
        assert_eq!(tables.slots[first], 0xff00_0000);
        assert_eq!(tables.slots[last], 0xff00_00ff);
        assert_eq!(tables.compact.len(), 510);
        assert_eq!(tables.tables.len(), 3);
        for (index, count) in [(first, 255), (full, 256), (last, 255)] {
            let rows = tables.get(index);
            assert_eq!(rows.len(), count);
            assert_eq!({ rows.at(count - 1).r_offset }, count as u64);
        }
    });
}

#[test]
fn a_packed_slot_cannot_be_replaced_by_a_second_input_table() {
    bald_test_support_par::par(|par| {
        let storage = LinkStorage::new();
        let mut obj = object();
        let first = add(&mut obj, SHT_CREL, &[12, 8]);
        let second = add(&mut obj, SHT_CREL, &[12, 8]);
        obj.1[second + 1].sh_info = first as u32;
        let err = parse(par, &storage, "slots.o", &obj.0, &obj.1, (1, Some(1)), 2).err().unwrap();
        assert!(err.to_string().contains("multiple relocation sections for target section 2"), "{err}");
    });
}
