/// Test-only access to the reader's private window. No decoder calls this.
pub fn exercise(source: &[u8], widths: &[u8], steps: &[u8], answers: &mut Vec<u8>) {
    assert!(source.len() < (1 << 60) && widths.len() <= (1 << 40) && widths.len() % 3 == 0);
    assert!(steps.len() % 4 == 0);
    let mut r = BitReaderReversed::new(source);
    for step in steps.chunks_exact(4) {
        let (n, m, k) = (step[1], step[2], step[3]);
        assert!(m <= 56 && k <= 56 && (n <= 56 || step[0] == 4));
        let (a, b, c) = match step[0] {
            0 => {
                r.refill();
                (0, 0, 0)
            }
            1 => (r.get_bits(n), 0, 0),
            2 => r.get_bits_triple(n, m, k),
            3 => {
                assert!(n + r.bits_consumed <= 64);
                (r.peek_bits(n), 0, 0)
            }
            4 => {
                assert!(n <= 64 && n + r.bits_consumed <= 64);
                r.consume(n);
                (0, 0, 0)
            }
            5 => {
                let sum = n + m + k;
                assert!(sum <= 56 && sum + r.bits_consumed <= 64);
                r.peek_bits_triple(sum, n, m, k)
            }
            _ => unreachable!(),
        };
        answers.extend_from_slice(&a.to_le_bytes());
        answers.extend_from_slice(&b.to_le_bytes());
        answers.extend_from_slice(&c.to_le_bytes());
        answers.extend_from_slice(&r.bits_remaining().to_le_bytes());
        answers.extend_from_slice(&r.index.to_le_bytes());
        answers.push(r.bits_consumed);
        answers.extend_from_slice(&r.extra_bits.to_le_bytes());
        answers.extend_from_slice(&r.bit_container.to_le_bytes());
    }
    let mut seen = 0;
    while seen < widths.len() {
        assert!(widths[seen] <= 56);
        seen += 1;
    }
    let mut out = vec![0xd7d7d7d7d7d7d7d7; widths.len()];
    let left = sweep(source, widths, &mut out);
    answers.extend_from_slice(&left.to_le_bytes());
    for x in out {
        answers.extend_from_slice(&x.to_le_bytes());
    }
}
