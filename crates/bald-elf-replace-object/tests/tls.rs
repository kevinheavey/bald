use bald_elf_replace_elf::{RELA_SIZE, Rela, Section, TlsCalls};
use bald_elf_replace_object::{Object, empty};
use bald_elf_types::{R_X86_64_PLT32, R_X86_64_TLSGD, R_X86_64_TLSLD, SHT_PROGBITS, SHT_RELA};

#[test]
fn overlapping_replacements_choose_their_own_tls_call_relocations() {
    // A general-dynamic pair, a local-dynamic pair and an ordinary call.
    let relocations =
        [(0, R_X86_64_TLSGD), (8, R_X86_64_PLT32), (16, R_X86_64_TLSLD), (21, R_X86_64_PLT32), (29, R_X86_64_PLT32)];
    let mut data = empty().to_vec();
    let offset = (data.len() + 2 * 64) as u64;
    data[60..62].copy_from_slice(&6u16.to_le_bytes());
    data.extend(Section { kind: SHT_PROGBITS, size: 40, offset, ..Section::default() }.encode());
    data.extend(
        Section {
            kind: SHT_RELA,
            link: 1,
            info: 4,
            offset: offset + 40,
            size: (RELA_SIZE * relocations.len()) as u64,
            entsize: RELA_SIZE as u64,
            ..Section::default()
        }
        .encode(),
    );
    data.extend([0; 40]);
    for (offset, kind) in relocations {
        data.extend(Rela { offset, kind, sym: 0, addend: -4 }.encode());
    }
    bald_test_support_par::par(|par| {
        let input = Object::parse(par, &data).unwrap();
        let offsets = |par: &bald_par::Par, policy| {
            input.applied_relocations_of(par, 4, policy).into_iter().map(|r| r.offset).collect::<Vec<_>>()
        };
        let (executable, shared) = par.join(|par| offsets(par, TlsCalls::Relax), |par| offsets(par, TlsCalls::Keep));
        assert_eq!(executable, [0, 16, 29]);
        assert_eq!(shared, [0, 8, 16, 21, 29]);
    });
}
