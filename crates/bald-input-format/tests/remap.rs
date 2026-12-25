use bald_args_common::{Input, InputKind};
use bald_binary_read::endian::{ByteOrder, Le};
use bald_input_format::{DetectFlags, Detection, Files, InputFormat, detect_with_remap};
use std::path::Path;

#[test]
fn remapping_precedes_serial_and_parallel_detection_and_chroot() {
    let dir = tempfile::tempdir().unwrap();
    let mut elf = [0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    Le::put_at(&mut elf, 18, 62u16);
    std::fs::write(dir.path().join("chosen.o"), elf).unwrap();
    let parsed = bald_test_support_par::par(|par| bald_args::parse(par, ["missing.o"].into_iter()))
        .unwrap()
        .continue_value()
        .unwrap();
    let input: Input<'_> = parsed.common.inputs[0].clone();
    for count in [1, 17, 160] {
        let mut inputs = vec![input.clone(); count];
        for input in &mut inputs[..count - 1] {
            input.kind = InputKind::Lib("ignored".into());
        }
        let remap = |path: &Path, position: usize| {
            (path == Path::new("missing.o") && position == count - 1).then(|| Path::new("/chosen.o").to_owned())
        };
        let (detection, _, _) = bald_test_support_par::par(|par| {
            detect_with_remap(
                par,
                Files { root: Some(dir.path()), memory: None },
                &inputs,
                &[],
                Some(&remap),
                DetectFlags { lld: true, open_target: false },
            )
        });
        assert!(matches!(detection, Detection::Recognized(InputFormat::Elf)));
    }
    std::fs::write(dir.path().join("missing.o"), b"contradictory text").unwrap();
    let remap = |_: &Path, position: usize| {
        assert_eq!(position, 0);
        Some(Path::new("/chosen.o").to_owned())
    };
    let inputs = [input];
    assert!(matches!(
        bald_test_support_par::par(|par| detect_with_remap(
            par,
            Files { root: Some(dir.path()), memory: None },
            &inputs,
            &[],
            Some(&remap),
            DetectFlags { lld: true, open_target: false }
        ))
        .0,
        Detection::Recognized(InputFormat::Elf)
    ));
}
