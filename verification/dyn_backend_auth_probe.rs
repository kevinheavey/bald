use bald_aarch64_auth_relr::State;
use bald_elf_abi::Rela;
use bald_input_types::{DynamicSymbolId, GlobalId, InputSymbolId};
use bald_layout_types::DynsymMap;
use bald_pauth_data::{CanonicalIfuncs, Kind, Record};

fn main() {
    let mut syms = DynsymMap::default();
    let global = GlobalId::from_usize_unchecked(0);
    syms.insert(global, DynamicSymbolId::from_u32(7));
    let ifunc = InputSymbolId::from_usize_unchecked(0, 1);
    let mut bytes = Vec::new();
    for k in [Kind::Relative, Kind::Symbolic(global), Kind::Absolute, Kind::Ifunc(ifunc), Kind::Null] {
        for addr in [4096, 4097, 4098] {
            for align in [0, 1, 2, 8] {
                for x in [
                    0,
                    1,
                    -1,
                    i32::MIN as i64,
                    i32::MAX as i64,
                    i32::MIN as i64 - 1,
                    i32::MAX as i64 + 1,
                    i64::MIN,
                    i64::MAX,
                ] {
                    for active in [false, true] {
                        let rec = Record::placed(k, addr, 0, x as u64, 0xa123456789abcdef, align);
                        let row = rec.remaining_relocation(&syms, active).unwrap();
                        let info = row
                            .map(|r| {
                                let Rela { r_offset, r_info, r_addend } = r;
                                assert_eq!((r_offset, r_addend), (addr, x));
                                r_info
                            })
                            .unwrap_or(0);
                        bytes.extend_from_slice(&info.to_le_bytes());
                        let got = rec
                            .relocation(&syms)
                            .unwrap()
                            .is_some_and(|r| bald_aarch64_pauth_got::packed(active && align != 0, r));
                        bytes.push(u8::from(got));
                    }
                }
            }
        }
    }
    for fallback in [false, true] {
        for packed in 0..5 {
            let state = State { packed, fallback, ..State::default() };
            for n in 0..5 {
                for available in [0, 8, 16, 24, 32] {
                    let (h, ok) = state.next_hints(available, n * 8, n);
                    bytes.extend_from_slice(&[h.bytes as u8, h.packed as u8, u8::from(h.fallback), u8::from(ok)]);
                }
            }
        }
    }
    for mask in 0..16 {
        let input = [(7, 17), (7, 17), (7, 20), (5, 4)];
        let table = CanonicalIfuncs::new(
            input.into_iter().enumerate().filter_map(|(i, p)| (mask & (1 << i) != 0).then_some(p)),
        );
        bytes.push(table.pointer(7).unwrap_or(0) as u8);
    }
    std::io::Write::write_all(&mut std::io::stdout(), &bytes).unwrap();
}
