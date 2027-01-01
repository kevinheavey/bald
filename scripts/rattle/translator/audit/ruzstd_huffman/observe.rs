
// Test-only view of the private table fields. Keep both clients read-only.
pub fn snapshot(t: &HuffmanTable, out: &mut Vec<u8>) {
    fn count(out: &mut Vec<u8>, n: usize) {
        out.extend_from_slice(&(n as u32).to_le_bytes());
    }

    out.push(t.max_num_bits);
    for values in [&t.weights, &t.bits] {
        count(out, values.len());
        out.extend_from_slice(values);
    }
    count(out, t.bit_ranks.len());
    for &rank in &t.bit_ranks {
        out.extend_from_slice(&rank.to_le_bytes());
    }
    count(out, t.rank_indexes.len());
    for &index in &t.rank_indexes {
        count(out, index);
    }
    count(out, t.decode.len());
    for e in &t.decode {
        out.push(e.symbol);
        out.push(e.num_bits);
    }
    let f = &t.fse_table;
    out.push(f.accuracy_log);
    count(out, f.symbol_probabilities.len());
    for &p in &f.symbol_probabilities {
        out.extend_from_slice(&p.to_le_bytes());
    }
    count(out, f.decode.len());
    for e in &f.decode {
        out.push(e.symbol);
        out.push(e.num_bits);
        out.extend_from_slice(&e.base_line.to_le_bytes());
    }
}
