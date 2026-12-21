use bald_wasm_names::wrapping::WrapNames;

// Lean checks the byte sequence passed to the availability callback.
// Exercise the address of the borrowed buffer as well, across all the
// answers for this history, including an alias before its original.
#[test]
fn queries_borrow_the_request_and_only_use_earlier_selections() {
    let mut requests = WrapNames::default();
    let inputs = [
        "__real_x",
        "x",
        "__wrap_x",
        "__wrap___real_x",
        "",
        "__real_",
        "λ",
        "__wrap_λ",
        "__reaL_λ",
        "a\0b",
        "__real_a\0b",
    ];
    for request in inputs {
        requests.insert(request);
    }
    for availability in 0..(1u32 << inputs.len()) {
        let mut steps = requests.resolve();
        let mut selected = Vec::<String>::new();
        for (i, request) in requests.names().iter().enumerate() {
            let found = availability & (1u32 << i) != 0;
            let mut queried = false;
            assert!(steps.next(|query| {
                assert!(std::ptr::eq(query, request.as_str()));
                queried = true;
                found
            }));
            assert!(queried);
            if found
                || selected.iter().any(|old| request == &format!("__real_{old}") || request == &format!("__wrap_{old}"))
            {
                selected.push(request.clone());
            }
            assert_eq!(steps.names(), selected);
        }
        for _ in 0..2 {
            assert!(!steps.next(|_| panic!("the completed iterator was polled for a name")));
        }
        assert_eq!(steps.finish().names(), selected);
    }
}
