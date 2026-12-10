#![cfg(all(kani, unix))]

use bald_args_common::side_output::SideOutput;
use std::borrow::Cow;
use std::ffi::OsStr;
use std::os::unix::ffi::OsStrExt;
use std::path::Path;

fn assert_name(path: &Path, named: Option<&[u8]>, base: &[u8], suffix: &[u8], index: usize) {
    let bytes = path.as_os_str().as_bytes();
    assert_eq!(bytes.len(), named.map_or(base.len() + suffix.len(), <[u8]>::len));
    if index < bytes.len() {
        let expected = match named {
            Some(name) => name[index],
            None if index < base.len() => base[index],
            None => suffix[index - base.len()],
        };
        assert_eq!(bytes[index], expected);
    }
}

#[kani::proof]
#[kani::unwind(24)]
fn trace_and_debug_requests_resolve_against_the_final_image_or_keep_the_named_path() {
    let mut request = SideOutput::default();
    let prior = kani::any::<u8>() % 3;
    match prior {
        1 => request.set_name(""),
        2 => request.set_name("old"),
        _ => {}
    }
    let ch: char = kani::any();
    let mut buffer = [0; 4];
    let name = ch.encode_utf8(&mut buffer);
    let operation = kani::any::<u8>() % 3;
    let named = match operation {
        0 => (prior == 2).then_some(&b"old"[..]),
        1 => {
            request.set_name("");
            None
        }
        _ => {
            request.set_name(name);
            Some(name.as_bytes())
        }
    };
    let image_bytes = [b'd', b'/', kani::any::<u8>(), b'.', b'o'];
    let which = kani::any::<u8>() & 3;
    let raw = match which {
        0 => &b"-"[..],
        1 => &b"./-"[..],
        2 => &b"d/-"[..],
        _ => &image_bytes[..],
    };
    let image = Path::new(OsStr::from_bytes(raw));
    let trace_base = if which == 0 { &b"out"[..] } else { raw };
    let enabled = prior != 0 || operation != 0;
    let index = usize::from(kani::any::<u8>());
    assert_eq!(request.enabled(), enabled);
    let borrowed = request.trace_path(image);
    assert_eq!(borrowed.is_some(), enabled);
    let pointer = borrowed.as_ref().and_then(|path| match path {
        Cow::Borrowed(p) => Some(p.as_os_str().as_bytes().as_ptr()),
        Cow::Owned(_) => None,
    });
    assert_eq!(pointer.is_some(), named.is_some());
    if let Some(path) = borrowed {
        assert_name(&path, named, trace_base, b".time-trace.json", index);
    }

    let trace: bool = kani::any();
    let mut rebased = false;
    let resolved = if trace { request.into_trace(image) } else { request.into_debug(image, |_| rebased = true) };
    assert_eq!(resolved.is_some(), enabled);
    assert_eq!(rebased, !trace && named.is_some());
    if let Some(path) = resolved {
        if trace {
            assert_name(&path, named, trace_base, b".time-trace.json", index);
        } else {
            assert_name(&path, named, raw, b".dbg", index);
        }
        if let Some(original) = pointer {
            assert_eq!(path.as_os_str().as_bytes().as_ptr(), original);
        }
    }
    kani::cover!(prior == 2 && operation == 1 && which == 0 && trace);
    kani::cover!(prior == 2 && operation == 1 && which == 3 && image_bytes[2] == 0xff && !trace);
}
