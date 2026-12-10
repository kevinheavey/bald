use super::wrapper_body;

fn operand(body: &mut &[u8], opcode: u8, expected: u32) {
    let (actual, rest) = body.split_first().unwrap();
    assert_eq!(*actual, opcode);
    *body = rest;
    let mut value = 0u64;
    for group in 0..5 {
        let (byte, rest) = body.split_first().unwrap();
        *body = rest;
        let payload = u64::from(byte & 0x7f);
        value |= payload << (group * 7);
        if byte & 0x80 == 0 {
            assert!(group == 0 || payload != 0);
            assert_eq!(value, u64::from(expected));
            return;
        }
    }
    panic!("unterminated function or local index")
}

// Each dispatch pattern has fixed instruction offsets. Separate arity harnesses
// keep independent Vec allocation histories out of each other's solver queries.
fn check_dispatchers<const PARAMS: u8>() {
    let target = kani::any::<u8>() & 127;
    let dispatchers: (bool, bool) = kani::any();
    kani::cover!(dispatchers == (true, true) && target == 127);
    kani::cover!(dispatchers == (false, false) && target == 0);
    match dispatchers {
        (true, true) => check_shape::<PARAMS, true, true>(target),
        (true, false) => check_shape::<PARAMS, true, false>(target),
        (false, true) => check_shape::<PARAMS, false, true>(target),
        (false, false) => check_shape::<PARAMS, false, false>(target),
    }
}

#[kani::proof]
#[kani::unwind(5)]
fn command_wrapper_with_no_arguments() {
    check_dispatchers::<0>();
}

#[kani::proof]
#[kani::unwind(5)]
fn command_wrapper_forwards_one_argument() {
    check_dispatchers::<1>();
}

#[kani::proof]
#[kani::unwind(5)]
fn command_wrapper_forwards_arguments_between_optional_dispatchers() {
    check_dispatchers::<2>();
}

#[kani::proof]
#[kani::unwind(5)]
fn command_wrapper_forwards_three_arguments() {
    check_dispatchers::<3>();
}

fn check_shape<const PARAMS: u8, const CTORS: bool, const DTORS: bool>(target: u8) {
    let ctors = CTORS.then_some(128);
    let dtors = DTORS.then_some(255);
    let params = PARAMS;
    let body = wrapper_body(ctors, u32::from(params), u32::from(target), dtors);

    assert_eq!(body[0], 0);
    let mut at = 1;
    if ctors.is_some() {
        assert_eq!(body[at..at + 3], [0x10, 0x80, 0x01]);
        at += 3;
    }
    for local in 0..params {
        assert_eq!(body[at..at + 2], [0x20, local]);
        at += 2;
    }
    assert_eq!(body[at..at + 2], [0x10, target]);
    at += 2;
    if dtors.is_some() {
        assert_eq!(body[at..at + 3], [0x10, 0xff, 0x01]);
        at += 3;
    }
    assert_eq!(body[at..], [0x0b]);
}

#[kani::proof]
#[kani::unwind(7)]
fn command_wrapper_encodes_every_target_function_index() {
    let target = kani::any();
    let body = wrapper_body(None, 0, target, None);
    let (locals, mut code) = body.split_first().unwrap();
    assert_eq!(*locals, 0);
    operand(&mut code, 0x10, target);
    assert_eq!(code, [0x0b]);
    kani::cover!(target == u32::MAX);
}
