use std::ops::ControlFlow;
use std::path::PathBuf;

#[test]
fn gnu_joined_y_sets_the_default_search_path() {
    let ControlFlow::Continue(args) = crate::support::driver("ld", ["-Y/usr/lib", "a.o"]).unwrap() else {
        panic!("unexpected print request");
    };
    assert_eq!(args.common.lib_dirs, [PathBuf::from("/usr/lib")]);
}
