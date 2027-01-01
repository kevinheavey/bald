// The raw reader and writer own disjoint, fully initialized backing memory.
// Dump the entire destination, including bytes outside Writer::filled().
pub fn exercise(
    bytes: Vec<u8>,
    filled: usize,
    mut history: Vec<u8>,
    pad: usize,
    steps: &[(u8, u8, usize, usize)],
    answers: &mut Vec<u8>,
) {
    let cap = bytes.len();
    assert!(filled <= cap && history.len() >= 64 && pad < 32);
    let size = history.len() - 64;
    let mut guarded = vec![0x7a; 64 + pad];
    guarded.extend_from_slice(&bytes);
    guarded.extend_from_slice(&[0x35; 64]);
    let out = &mut guarded[64 + pad..64 + pad + cap];
    let mut writer = unsafe { Writer::new_uninit_raw(out.as_mut_ptr(), filled, cap) };
    let mut window = unsafe { super::window::Window::from_padded_raw_parts(history.as_mut_ptr(), history.len(), size) };
    unsafe { window.set_have(size) };
    assert!(crate::cpu_features::is_enabled_avx2_and_bmi2());

    for &(op, width, arg, len) in steps {
        let offset = writer.len();
        assert!(len <= writer.remaining());
        match op {
            0 => {
                assert!(len == 1);
                writer.push(arg as u8);
            }
            1 => {
                assert!(arg <= size && len <= size - arg);
                writer.extend(&window.as_slice()[arg..arg + len]);
            }
            2 => {
                assert!(0 < arg && arg <= offset);
                match width {
                    0 => writer.copy_match_back(arg, len),
                    8 => writer.copy_match_help::<8>(arg, len),
                    16 => writer.copy_match_help::<16>(arg, len),
                    32 => writer.copy_match_help::<32>(arg, len),
                    1 => writer.copy_match(arg, len),
                    2 => writer.copy_match_with_features::<{ CpuFeatures::AVX2 }>(arg, len),
                    _ => unreachable!(),
                }
            }
            3 => {
                assert!(arg <= size && len <= size - arg);
                let range = arg..arg + len;
                match width {
                    0 => writer.extend_from_window_back(&window, range),
                    8 => writer.extend_from_window_help::<8>(&window, range),
                    16 => writer.extend_from_window_help::<16>(&window, range),
                    32 => writer.extend_from_window_help::<32>(&window, range),
                    1 => writer.extend_from_window(&window, range),
                    2 => writer.extend_from_window_with_features::<{ CpuFeatures::AVX2 }>(&window, range),
                    _ => unreachable!(),
                }
            }
            _ => unreachable!(),
        }
        assert_eq!(writer.len(), offset + len);
        assert_eq!(writer.filled().len(), offset + len);
        assert_eq!(writer.capacity(), cap);
        answers.extend_from_slice(&(writer.len() as u32).to_le_bytes());
        answers.extend_from_slice(&(writer.remaining() as u32).to_le_bytes());
        answers.push(writer.is_full() as u8);
    }
    let total = writer.len();
    assert_eq!(writer.filled(), &out[..total]);
    answers.extend_from_slice(out);
    assert!(guarded[..64 + pad].iter().all(|&b| b == 0x7a));
    assert_eq!(&guarded[64 + pad + cap..], &[0x35; 64]);
}
