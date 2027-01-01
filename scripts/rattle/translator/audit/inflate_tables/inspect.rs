pub fn inspect(kind: u8, bits: usize, lens: &[u16], out: &mut Vec<u8>) {
    let code = Code { op: 225, bits: 50, val: 0xabbc };
    let mut work = [0x4567u16; 288];
    let mut table = vec![code; if kind == 2 { crate::ENOUGH_DISTS } else { crate::ENOUGH_LENS }];
    let status = match kind {
        3 => {
            table[..512].copy_from_slice(&inffixed_tbl::LENFIX);
            InflateTable::Success { root: 9, used: 512 }
        }
        4 => {
            table[..32].copy_from_slice(&inffixed_tbl::DISTFIX);
            InflateTable::Success { root: 5, used: 32 }
        }
        _ => {
            let ty = match kind {
                0 => CodeType::Codes,
                1 => CodeType::Lens,
                2 => CodeType::Dists,
                _ => panic!("unknown code type"),
            };
            inflate_table(ty, lens, &mut table, bits, &mut work)
        }
    };
    let (rc, root, used) = match status {
        InflateTable::Success { root, used } => (0, root, used),
        InflateTable::InvalidCode => (255, 0, 0),
        InflateTable::EnoughIsNotEnough => (1, 0, 0),
    };
    out.push(rc);
    out.push(root as u8);
    out.extend_from_slice(&(used as u16).to_le_bytes());
    for entry in &table {
        out.push(entry.op);
        out.push(entry.bits);
        out.extend_from_slice(&entry.val.to_le_bytes());
    }
    for sym in &work {
        out.extend_from_slice(&sym.to_le_bytes());
    }
}
