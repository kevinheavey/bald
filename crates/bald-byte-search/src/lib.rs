/// Find the first matching byte without scanning beyond the supplied slice.
/// On GNU x86-64 Linux, libc already selected its CPU/OS-supported implementation
/// before main. Reuse it rather than initializing a second feature detector.
#[inline]
pub fn find(needle: u8, bytes: &[u8]) -> Option<usize> {
    #[cfg(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu"))]
    {
        if bytes.is_empty() {
            return None;
        }
        // SAFETY: bytes provides bytes.len() readable bytes. memchr returns
        // either null or a pointer to the first match within that range.
        let found = unsafe { libc::memchr(bytes.as_ptr().cast(), needle.into(), bytes.len()) };
        (!found.is_null()).then(|| found as usize - bytes.as_ptr() as usize)
    }
    #[cfg(not(all(target_arch = "x86_64", target_os = "linux", target_env = "gnu")))]
    {
        memchr::memchr(needle, bytes)
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn matches_scalar_search_across_alignments_and_lengths() {
        let bytes: Vec<u8> = (0..8192).map(|i| (i * 37 + i / 251) as u8).collect();
        for padding in 0..64 {
            for length in [0, 1, 7, 15, 16, 31, 32, 63, 64, 127, 128, 255, 1024, 4096] {
                let slice = &bytes[padding..padding + length];
                for needle in 0..=255 {
                    assert_eq!(super::find(needle, slice), slice.iter().position(|&b| b == needle));
                }
            }
        }
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn respects_guard_pages_and_first_match() {
        let mut pages = bald_test_support_base::guard_pages::GuardedPages::new(1);
        let bytes = pages.bytes();
        let page = bytes.len();
        for length in 0..=page {
            for start in [0, page - length] {
                let slice = &mut bytes[start..start + length];
                slice.fill(0xff);
                assert_eq!(super::find(0, slice), None);
                if length > 0 {
                    slice[length - 1] = 0;
                    assert_eq!(super::find(0, slice), Some(length - 1));
                    slice[0] = 0;
                    assert_eq!(super::find(0, slice), Some(0));
                }
            }
        }
    }
}
