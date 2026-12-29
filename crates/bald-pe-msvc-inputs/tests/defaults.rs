#[test]
fn discovered_defaults_preserve_search_order_and_ignore_staged_inputs() {
    let log = b"    Searching C:\\VC\\MSVCRT.lib:\r\n    Searching 1.lib:\n    Searching C:\\VC\\msvcrt.LIB:\n    Searching C:\\libs\\other lib.lib:\n";
    assert_eq!(bald_pe_msvc_inputs::defaults(log).unwrap(), ["/defaultlib:MSVCRT.lib", "/defaultlib:other lib.lib"]);
    assert!(bald_pe_msvc_inputs::defaults(b"Searching one/a.lib:\nSearching two/A.lib:\n").is_err());
    assert!(bald_pe_msvc_inputs::defaults(br#"Searching C:\bad\injected".lib:"#).is_err());
}
