//! Follow a command-line or directive name all the way to the writer.
//! The public name, the alias and the target can have different owners.
use bald_pe_export_request::{ExportRequest, collect_exports, parse_export};

fn transfer(request: ExportRequest) {
    let public = request.name.as_ptr();
    let target = request.target_name().as_ptr();
    let table = request.table_name().as_ptr();
    assert_ne!(public, target);
    assert_eq!(table, request.export_as().map_or(public, |name| name.as_ptr()));
    assert!(request.import_name().is_none());
    let copied = collect_exports(&[], std::slice::from_ref(&request)).unwrap().pop().unwrap();
    assert_eq!(copied, request);
    assert_ne!(copied.table_name().as_ptr(), table);
    let a = copied.name.as_ptr();
    let b = copied.target_name().as_ptr();
    let (name, symbol) = copied.into_names();
    assert_eq!(name.as_ptr(), a);
    assert_eq!(symbol.as_ptr(), b);
    let forwarded = request.is_forwarder();
    let renamed = request.export_as().is_some();
    let ordinal = request.ordinal().unwrap_or(37);
    let assigned = request.assign(ordinal);
    assert_eq!(assigned.name.as_ptr(), public);
    assert_eq!(assigned.table_name().as_ptr(), table);
    assert_eq!(assigned.target_name().as_ptr(), target);
    let other = assigned.export_target();
    assert_eq!(other.name(), &symbol);
    assert_ne!(other.name().as_ptr(), target);
    let output = assigned.into_symbol();
    assert_eq!(output.ordinal, ordinal);
    assert_eq!(output.name.as_ptr(), public);
    assert_eq!(output.name, name);
    assert_eq!(output.export_as().is_some(), renamed);
    assert_eq!(output.export_as().map_or(public, |s| s.as_ptr()), table);
    assert_eq!(output.forwarder().is_some(), forwarded);
    assert_eq!(output.local_symbol().is_some(), !forwarded);
    assert_eq!(output.target.as_ref().unwrap().name().as_ptr(), target);
    println!("ok {output:?}");
}

fn check(bytes: &[u8]) -> bool {
    match parse_export(bytes, ".drectve") {
        Ok(request) => {
            transfer(request);
            true
        }
        Err(error) => {
            println!("error {bytes:?} {:?}", format!("{error:#}"));
            false
        }
    }
}

fn main() {
    for valid in [
        b"public".as_slice(),
        b"=internal",
        b"local.dot",
        b"n=x.y",
        b"f=mod.#7",
        b"arch=other.dll.name,@0x10,NONAME",
        b"n,DATA,",
        b"n,@010,private",
        b"name,@7,NONAME,@65535",
        b"n=alias,CoNsTaNt,eXpOrTaS,export@4",
        b"\xff,exportas,\xfe",
        b"n\0m=t\0data",
    ] {
        assert!(check(valid));
    }
    for invalid in [
        b"".as_slice(),
        b"x=",
        b"=.bad",
        b"n=.bad",
        b"n=dll.",
        b"x,NONAME",
        b"x,@0",
        b"x,@65536",
        b"x,@\x80",
        b"x,,DATA",
        b"x,exportas,a,b",
        b"x,==unsupported",
    ] {
        assert!(!check(invalid));
    }
    for x in 0..=255u8 {
        check(&[b'n', x, b'=', b't', x, b'.', b's']);
        assert_eq!(check(&[b'x', b',', b'@', x]), (b'1'..=b'9').contains(&x));
        let mut input = b"public=local,EXPORTAS,".to_vec();
        input.push(x);
        assert_eq!(check(&input), x != b',');
    }
}
