use super::{Jobs, Requests, ThreadError};
use std::num::NonZeroU32;

#[kani::proof]
#[kani::unwind(8)]
fn octal_linker_counts_keep_decimal_thin_jobs() {
    let tens: u8 = kani::any();
    let ones: u8 = kani::any();
    kani::assume(tens <= 7 && ones <= 7 && (tens != 0 || ones != 0));
    let bytes = [b'0', b'0' + tens, b'0' + ones];
    let text = std::str::from_utf8(&bytes).unwrap();
    let explicit: bool = kani::any();
    let requests = Requests { threads: Some(text), jobs: explicit.then_some("0"), partitions: None };
    let linker = usize::from(tens) * 8 + usize::from(ones);
    let decimal = usize::from(tens) * 10 + usize::from(ones);
    let limit = kani::any();
    assert_eq!(
        requests.parse_linker_workers(|workers| workers > limit),
        if linker <= limit { Ok(Some(linker)) } else { Err(ThreadError::AboveLimit(text)) }
    );
    let selected = requests.thin_jobs().unwrap();
    assert_eq!(selected.workers(linker, || 1), if explicit { 0 } else { decimal });
    kani::cover!(!explicit && linker != decimal, "two different counts from one operand");
}

#[kani::proof]
#[kani::unwind(12)]
fn explicit_jobs_override_even_a_nondecimal_linker_operand() {
    let thread: Option<&str> = if kani::any() { Some("0x2") } else { None };
    let jobs =
        [None, Some(""), Some("00"), Some("all"), Some("03"), Some("bad"), Some("4294967295"), Some("4294967296")];
    let i: usize = kani::any();
    kani::assume(i < jobs.len());
    let req = Requests { threads: thread, jobs: jobs[i], partitions: None };
    assert_eq!(req.linker_workers::<4096>(), Ok(thread.map(|_| 2)));
    let expected = match i {
        0 => thread.map_or(Ok(Jobs::Inherit), Err),
        1 | 2 => Ok(Jobs::BackendDefault),
        3 => Ok(Jobs::All),
        4 => Ok(Jobs::Count(NonZeroU32::new(3).unwrap())),
        5 => Err("bad"),
        6 => Ok(Jobs::Count(NonZeroU32::MAX)),
        _ => Err("4294967296"),
    };
    assert_eq!(req.thin_jobs(), expected);
    if let Ok(jobs) = req.thin_jobs() {
        let inherited: usize = kani::any();
        let available: usize = kani::any();
        assert_eq!(
            jobs.workers(inherited, || available),
            match i {
                0 => inherited,
                1 | 2 => 0,
                3 => available,
                4 => 3,
                _ => u32::MAX as usize,
            }
        );
    }
}

#[kani::proof]
#[kani::unwind(4)]
fn narrowing_a_partition_operand_and_validating_the_backend() {
    let n: i64 = kani::any();
    let supplied = kani::any();
    let bad_jobs = kani::any();
    let low = ((n as u64) & 0xffff_ffff) as u32;
    let count = super::super::bounded_partitions(n);
    let req = Requests { jobs: Some(if bad_jobs { "+" } else { "1" }), ..Default::default() };
    let backend = req.backend(super::Partitions(if supplied { Some(count) } else { None }));
    let zero = supplied && low == 0;
    match backend {
        Ok(config) => {
            assert!(!zero && !bad_jobs);
            assert_eq!(config.partitions.map(NonZeroU32::get), supplied.then_some(if low > 1024 { 1024 } else { low }));
            assert_eq!(config.jobs, Jobs::Count(NonZeroU32::MIN));
        }
        Err(errors) => {
            assert!(zero || bad_jobs);
            assert_eq!(errors.zero_partitions(), zero);
            assert_eq!(errors.invalid_jobs(), bad_jobs.then_some("+"));
        }
    }
    kani::cover!(n != 0 && zero && bad_jobs, "narrowing to zero and an independent invalid job count");
}

/// Exercise the actual decimal reader on arbitrary short operands, including
/// punctuation, control characters, leading zeroes, and the keyword "all".
#[kani::proof]
#[kani::unwind(5)]
fn short_explicit_operands_override_a_hex_linker_count() {
    let bytes: [u8; 3] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= bytes.len());
    let bytes = &bytes[..len];
    let Ok(text) = std::str::from_utf8(bytes) else { return };
    let req = Requests { threads: Some("0x2"), jobs: Some(text), partitions: None };
    let actual = req.backend(super::Partitions::default());
    let mut decimal = 0u32;
    let mut digits = true;
    for &byte in bytes {
        if byte.is_ascii_digit() {
            decimal = decimal * 10 + u32::from(byte - b'0');
        } else {
            digits = false;
        }
    }
    let expected = if bytes == b"all" {
        Some(Jobs::All)
    } else if digits {
        Some(NonZeroU32::new(decimal).map_or(Jobs::BackendDefault, Jobs::Count))
    } else {
        None
    };
    match actual {
        Ok(backend) => assert_eq!(Some(backend.jobs), expected),
        Err(errors) => {
            assert!(expected.is_none());
            assert!(!errors.zero_partitions());
            assert_eq!(errors.invalid_jobs(), Some(text));
        }
    }
    kani::cover!(bytes == b"all", "the all-workers keyword overrides a nondecimal fallback");
    kani::cover!(len == 3 && decimal == 0 && digits, "an explicit zero requests the backend default");
}
