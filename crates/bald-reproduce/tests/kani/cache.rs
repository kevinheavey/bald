use super::{Group, ResponseSyntax};
use bald_driver_options::Driver;

fn operand() -> &'static str {
    let values = ["--", "--cache", "--cache=x", "-o", "--repro", "dir with spaces"];
    values[usize::from(kani::any::<u8>()) % values.len()]
}

fn check(group: &Group<'_, '_>, expected: &str, value: Option<&str>) {
    let Group::Words { head, values } = group else { unreachable!() };
    assert_eq!(*head, expected);
    assert_eq!(values.len(), usize::from(value.is_some()));
    if let Some(value) = value {
        assert!(std::ptr::eq(values[0], value));
    }
}

fn check_groups(words: &[&str], left: &str, right: &str, path: Option<&str>) {
    let syntax = ResponseSyntax::Linker { driver: Driver::Elf, coff_output: false };
    let mut groups = syntax.groups(words);
    let output = groups.next().unwrap();
    let cache = groups.next().unwrap();
    let library = groups.next().unwrap();
    assert!(groups.next().is_none());
    check(&output, "-o", Some(left));
    check(&cache, if path.is_some() { "--cache" } else { "--cache=x" }, path);
    check(&library, "-L", Some(right));
    assert!(output.for_response());
    assert!(!cache.for_response());
    assert!(library.for_response());
}

#[kani::proof]
#[kani::unwind(16)]
fn response_removes_the_cache_group_only() {
    let left = operand();
    let right = operand();
    let path = operand();
    let separate: bool = kani::any();
    if separate {
        check_groups(&["-o", left, "--cache", path, "-L", right], left, right, Some(path));
    } else {
        check_groups(&["-o", left, "--cache=x", "-L", right], left, right, None);
    }
    // Native syntax must preserve cache-shaped filenames after the delimiter.
    let syntax = ResponseSyntax::Linker { driver: Driver::Native, coff_output: false };
    let words = ["--cache", path, "--", "--cache=x", right];
    let mut groups = syntax.groups(&words);
    let option = groups.next().unwrap();
    check(&option, "--cache", Some(path));
    assert!(!option.for_response());
    let tail = groups.next().unwrap();
    assert!(matches!(tail, Group::LiteralTail(files) if std::ptr::eq(files, &words[3..])));
    assert!(groups.next().is_none());
    kani::cover!(separate && path == "--");
    kani::cover!(separate && path == "dir with spaces");
    kani::cover!(!separate && left == "--cache=x");
    kani::cover!(right == "--cache");
}
