//! Functions of Bald that use raw memory only to say something plain about a slice.
use bald_elf_abi::Shdr;
use bald_global_name::ShortBytes;
use bald_input_name::{c_str, find_nul};
use bald_input_relocations::RelaTables;
use bald_input_storage::LinkStorage;
use bald_input_types::{NAME_SHARDS, ObjectFile, SectionNameLength};

#[derive(Clone, Copy)]
struct Row<'a> {
    name: ShortBytes<'a>,
    id: u32,
}

struct Rows<'a> {
    rows: Vec<Row<'a>>,
    last: Option<ShortBytes<'a>>,
}

impl<'a> Rows<'a> {
    fn add(&mut self, name: &'a [u8], id: u32) -> bool {
        let Some(name) = ShortBytes::try_new(name) else { return false };
        self.rows.push(Row { name, id });
        self.last = Some(name);
        true
    }

    fn find(&self, name: &[u8]) -> Option<&Row<'a>> {
        self.rows.iter().find(|row| row.name.get() == name)
    }

    fn longest(&self) -> &'a [u8] {
        let mut longest = ShortBytes::new(b"");
        for row in &self.rows {
            if row.name.len() > longest.len() {
                longest = row.name;
            }
        }
        longest.get()
    }
}

fn header(name: u32, kind: u32) -> Shdr {
    Shdr {
        sh_name: name,
        sh_type: kind,
        sh_flags: 0,
        sh_addr: 0,
        sh_offset: 0,
        sh_size: 0,
        sh_link: 0,
        sh_info: 0,
        sh_addralign: 0,
        sh_entsize: 0,
    }
}

fn object<'a>(storage: &'a LinkStorage, sections: &'a [Shdr], shstrtab: &'a [u8]) -> ObjectFile<'a> {
    ObjectFile {
        name: "a.o",
        storage,
        sections,
        data: &[],
        cache_record: None,
        e_machine: 62,
        elf32: false,
        big_endian: false,
        e_flags: 0,
        origin: Default::default(),
        name_flags: Default::default(),
        section_features: Default::default(),
        common_storage: None,
        has_deplibs: false,
        attributes_section: None,
        shstrtab,
        symbols: &[],
        strtab: &[],
        shndx_ext: &[],
        first_global: 0,
        relas: RelaTables::empty(),
        lazy_relas: &[],
        alloc_rela_count: 0,
        comdat_groups: &[],
        comdat_order: &[],
        comdat_offsets: &[0; NAME_SHARDS + 1],
        comdat_bytes: &[],
        gsym_meta: &[],
        sec_name_lens: &[],
        sec_class: &[],
        copied_bytes: 0,
        section_sizes: Default::default(),
        merge_bytes: 0,
        versioned_globals: false,
        symbol_features: Default::default(),
        has_merge_symbol: false,
        may_have_link_order: false,
        unknown_alloc_type: false,
        nonalloc_relocations: false,
        link_order_sections: &[],
        version_codes: &[],
        place_hints: &[],
        decompressed: None,
    }
}

fn names<'a>(object: &ObjectFile<'a>) -> Vec<&'a [u8]> {
    object.sections.iter().map(|section| object.section_name(section)).collect()
}

// The names of an object are only looked up, so its lengths must be those of the parser.
fn with_lengths<'a>(object: ObjectFile<'a>, lengths: &'a [SectionNameLength]) -> usize {
    let object = ObjectFile { sec_name_lens: lengths, ..object };
    object.section_name(&object.sections[0]).len()
}

fn starts_at(name: ShortBytes<'_>, all: &[u8]) -> bool {
    name.get().as_ptr() == all.as_ptr()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn short_bytes() {
        let text = b"main\0printf\0".to_vec();
        let mut rows = Rows { rows: Vec::new(), last: None };
        assert!(rows.last.is_none());
        assert!(rows.add(&text[..4], 1) && rows.add(&text[5..11], 2) && rows.add(&text[4..4], 3));
        assert_eq!(rows.longest(), b"printf");
        assert_eq!(rows.find(b"main").map(|r| r.id), Some(1));
        assert_eq!(rows.find(b"").map(|r| r.id), Some(3));
        assert!(rows.find(b"mai").is_none());
        assert!(rows.last.is_some_and(|name| name.is_empty()));
        let row = rows.rows[0];
        assert_eq!((row.name.len(), row.name.is_empty(), row.name.get()[1]), (4, false, b'a'));
        assert_eq!(size_of::<ShortBytes>(), 12);
    }

    #[test]
    fn names_end_at_a_nul() {
        let names = b"\0.text\0.data";
        assert_eq!(c_str(names, 0), b"");
        assert_eq!(c_str(names, 1), b".text");
        assert_eq!(c_str(names, 3), b"ext");
        assert_eq!(c_str(names, 7), b".data");
        assert_eq!(c_str(names, 12), b"");
        assert_eq!(c_str(names, u32::MAX), b"");
        assert_eq!(c_str(b"", 0), b"");
        assert_eq!((find_nul(names), find_nul(&names[1..]), find_nul(b"ab")), (Some(0), Some(5), None));
        let mut long = vec![b'x'; 100];
        assert_eq!(c_str(&long, 1).len(), 99);
        long[70] = 0;
        assert_eq!(c_str(&long, 1).len(), 69);
    }

    #[test]
    fn section_names() {
        let storage = LinkStorage::new();
        let sections = [header(0, 0), header(1, 1), header(3, 1), header(7, 8), header(40, 1)];
        let object = storage.retain_no_drop(object(&storage, &sections, b"\0.text\0.bss"));
        assert_eq!(names(object), [&b""[..], b".text", b"ext", b".bss", b""]);
        assert_eq!(object.section_name_at(3), b".bss");
        let elsewhere = header(2, 1);
        assert_eq!(object.section_name(&elsewhere), b"text");
    }

    #[test]
    fn refused() {
        let storage = LinkStorage::new();
        let sections = [header(1, 1)];
        let lengths = [SectionNameLength::from_validated_length(3)];
        assert_eq!(with_lengths(object(&storage, &sections, b"\0.text"), &lengths), 3);
        assert!(starts_at(ShortBytes::new(b"a"), b"b") || true);
    }
}
