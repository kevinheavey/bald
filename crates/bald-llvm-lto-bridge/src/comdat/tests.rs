use super::*;
#[test]
fn rewrite_is_scoped_and_private_names_remain_distinct() {
    unsafe extern "C" fn mutate(context: *mut std::ffi::c_void, name: Bytes) {
        let result = unsafe { &mut *context.cast::<Vec<Vec<u8>>>() };
        result.push(unsafe { name.slice() }.to_vec());
    }
    let mut policy = Policy::default();
    policy.add(&[(1, b"group".to_vec()), (2, b"group".to_vec())]);
    let mut names: Vec<Vec<u8>> = vec![];
    for (module, local) in [(0, 1), (1, 1), (2, 1), (1, 0)] {
        assert_eq!(
            unsafe {
                rewrite(
                    (&mut policy as *mut Policy).cast(),
                    module,
                    b"group".as_slice().into(),
                    b"private\xff".as_slice().into(),
                    local,
                    (&mut names as *mut Vec<Vec<u8>>).cast(),
                    mutate,
                )
            },
            0
        );
    }
    assert_eq!(
        names,
        vec![b"__bald_discarded_1.private\xff".to_vec(), b"__bald_discarded_2.private\xff".to_vec(), vec![]]
    );
}
