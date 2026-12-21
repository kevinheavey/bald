use bald_args_gnu_clusters::{enqueue, expand, warn};

#[test]
fn silencing_starts_at_the_w() {
    for (arg, quiet, expected, offset, warning) in [
        ("-ss", false, vec!["-s", "-s"], None, false),
        ("-sw", false, vec!["-s", "-w"], None, true),
        ("-ws", false, vec!["-w", "-s"], None, false),
        ("-weλ", false, vec!["-w"], Some(2), false),
        ("-swLλ", false, vec!["-s", "-w"], Some(3), true),
        ("-ssLλ", true, vec!["-s", "-s"], Some(3), true),
        ("-sLfoo", true, vec!["-s"], Some(2), false),
        ("-si", false, vec!["-s", "-i"], None, true),
        ("-sr", false, vec!["-s", "-r"], None, true),
    ] {
        let (flags, tail) = expand(arg, quiet).unwrap().unwrap();
        assert_eq!((flags.as_slice(), tail), (expected.as_slice(), offset), "{arg}");
        assert_eq!(warn(&flags, tail.is_some()), warning, "{arg}");
    }
    for arg in ["-sLfoo", "-sLw"] {
        assert_eq!(
            expand(arg, false).unwrap_err().to_string(),
            format!("unable to disambiguate: {arg} (did you mean -{arg} ?)")
        );
    }
}

#[test]
fn long_names_unknown_bytes_and_nonfinal_i_or_r() {
    for quiet in [false, true] {
        for arg in ["-s", "--ss", "-sλ", "-rpath", "-rpath=lib", "-version"] {
            assert_eq!(expand(arg, quiet).unwrap(), None, "{arg}");
        }
        for arg in ["-sir", "-srs", "-wiλ", "-rpath,a"] {
            assert_eq!(expand(arg, quiet).unwrap_err().to_string(), format!("unrecognised option: {arg}"));
        }
    }
}

#[test]
fn a_valued_tail_keeps_its_source_and_precedes_pending_work() {
    let arg = "-swLλ";
    let (flags, tail) = expand(arg, false).unwrap().unwrap();
    let mut pending = vec![(None, "earlier")];
    let joined = tail.map(|i| format!("-{}", &arg[i..]));
    enqueue(&mut pending, flags, joined, "source alias");
    assert_eq!(pending.pop(), Some((None, "-s")));
    assert_eq!(pending.pop(), Some((None, "-w")));
    assert_eq!(pending.pop(), Some((Some("-Lλ".to_owned()), "source alias")));
    assert_eq!(pending.pop(), Some((None, "earlier")));
    assert!(pending.is_empty());
}
