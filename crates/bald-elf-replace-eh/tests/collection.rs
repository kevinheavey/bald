use bald_elf_replace_eh::select;
use bald_elf_replace_elf::Rela;

#[derive(Default)]
struct Section {
    bytes: Vec<u8>,
    relas: Vec<Rela>,
}

impl Section {
    fn cie(&mut self, id: usize) -> usize {
        let at = self.bytes.len();
        // zPLR: indirect PC-relative personality, LSDA, and PC.
        self.bytes.extend_from_slice(&[24, 0, 0, 0, 0, 0, 0, 0, 1, b'z', b'P', b'L', b'R', 0, 1, 0x78, 16, 7]);
        self.bytes.extend_from_slice(&[0x9b, 0, 0, 0, 0, 0x1b, 0x1b, 0, 0, 0]);
        self.rela(at + 19, 10 + id);
        at
    }

    fn fde(&mut self, function: usize, cie: usize) {
        let at = self.bytes.len();
        self.bytes.extend_from_slice(&20u32.to_le_bytes());
        self.bytes.extend_from_slice(&((at + 4 - cie) as u32).to_le_bytes());
        self.bytes.extend_from_slice(&[0, 0, 0, 0, 8, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0]);
        self.rela(at + 8, function);
        self.rela(at + 17, 4 + function);
    }

    fn rela(&mut self, at: usize, sym: usize) {
        self.relas.push(Rela { offset: at as u64, sym: sym as u32, kind: 2, addend: -(sym as i64) });
    }
}

/// Start with both CIEs up front. A fresh stream emits each live CIE at
/// first use, including its personality relocation at the new offset.
#[test]
fn collected_records_match_fresh_emission_for_every_owner_and_liveness_assignment() {
    for ownership in 0..8 {
        let owner = |function: usize| (ownership >> function) & 1usize;
        let mut input = Section::default();
        let cies = [input.cie(0), input.cie(1)];
        for function in 0..3 {
            input.fde(function, cies[owner(function)]);
        }
        input.relas.reverse();
        for revision in 0..27usize {
            // 0 = no owning section, 1 = discarded by GC, 2 = live.
            let state = |function: usize| (revision / 3usize.pow(function as u32)) % 3;
            let section_of = |r: &Rela| {
                let sym = r.sym as usize;
                (sym >= 3 || state(sym) != 0).then_some(sym)
            };
            let selected = select(&input.bytes, &input.relas, &section_of, &|sym| state(sym) == 2, true).unwrap();
            let functions: Vec<_> = (0..3).filter(|&i| state(i) == 2).collect();
            let mut fresh = Section::default();
            let mut placed = [None; 2];
            for &function in &functions {
                let id = owner(function);
                let cie = *placed[id].get_or_insert_with(|| fresh.cie(id));
                fresh.fde(function, cie);
            }
            assert_eq!(selected.bytes, fresh.bytes);
            assert_eq!(selected.relocations, fresh.relas);
            assert_eq!(selected.lsdas, functions.iter().map(|f| f + 4).collect::<Vec<_>>());
            assert_eq!(selected.functions, functions);
        }
    }
}
