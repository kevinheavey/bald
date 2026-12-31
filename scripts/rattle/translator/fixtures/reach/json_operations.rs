use serde_core::{Serialize, Serializer, ser::SerializeStruct};

struct Record<'a> {
    note: &'a str,
    bytes: &'a [u8],
}

impl Serialize for Record<'_> {
    fn serialize<S: Serializer>(&self, s: S) -> Result<S::Ok, S::Error> {
        let mut item = s.serialize_struct("Record", 2)?;
        item.serialize_field("note", &self.note)?;
        item.serialize_field("bytes", &self.bytes)?;
        item.end()
    }
}
fn record() {
    let record = Record { note: "π\0\t", bytes: &[3, 4, 255] };
    let s = serde_json::to_string(&record).unwrap();
    let mut value = serde_json::to_value(&record).unwrap();
    assert_eq!(value["note"].as_str().unwrap(), record.note);
    assert_eq!(value["bytes"][2].as_u64(), Some(255));
    value["bytes"][1] = serde_json::json!(30);
    println!("{}", s);
    println!("{}", value);
}
fn document() {
    let data = r#"{"a":[1,true,null,"π\nq"],"b":-0.012}"#;
    let mut value: serde_json::Value = serde_json::from_str(data).unwrap();
    let current = value["a"][3].as_str().unwrap();
    assert_eq!(current, "π\nq");
    value["b"] = serde_json::json!({"names":["a","b"],"k":7});
    let out = serde_json::to_string(&value).unwrap();
    println!("{}", out);
    let input = r#""δx""#;
    let borrowed: &str = serde_json::from_str(input).unwrap();
    assert_eq!(borrowed, "δx");
    assert_eq!(borrowed.as_ptr(), input[1..].as_ptr());
    let broken = serde_json::from_str::<serde_json::Value>("{").unwrap_err();
    println!("{}", broken);
}
fn borrowed() {
    for quoted in [r#""""#, r#""abc""#, r#""漢字""#, r#""δ🙂""#] {
        let name: &str = serde_json::from_str(quoted).unwrap();
        assert_eq!(name, &quoted[1..quoted.len() - 1]);
        assert_eq!(name.as_ptr(), quoted[1..].as_ptr());
        let bytes: &[u8] = serde_json::from_slice(quoted.as_bytes()).unwrap();
        assert_eq!(bytes, name.as_bytes());
        assert_eq!(bytes.as_ptr(), name.as_ptr());
    }
    let escaped = r#""α\n\u0000\uD83D\uDE00""#;
    let owned: String = serde_json::from_str(escaped).unwrap();
    assert_eq!(owned, "α\n\0😀");
    assert!(serde_json::from_str::<&str>(escaped).is_err());
    let invalid = &[34u8, 0xff, 34];
    assert!(serde_json::from_slice::<&str>(invalid).is_err());
    let raw: &[u8] = serde_json::from_slice(invalid).unwrap();
    assert_eq!(raw, &invalid[1..2]);
    assert_eq!(raw.as_ptr(), invalid[1..].as_ptr());
}
fn errors() {
    use std::io::{Error, ErrorKind};
    let io = serde_json::Error::io(Error::from_raw_os_error(13));
    assert!(io.is_io());
    let moved: Error = io.into();
    assert_eq!(moved.raw_os_error(), Some(13));
    for s in ["{", "[1,", r#""bad"#] {
        let e = serde_json::from_str::<serde_json::Value>(s).unwrap_err();
        assert!(e.is_eof());
        let inner: Error = e.into();
        assert_eq!(inner.kind(), ErrorKind::UnexpectedEof);
    }
    for s in ["[1,]", r#""\uDE00""#, "foo"] {
        let e = serde_json::from_str::<serde_json::Value>(s).unwrap_err();
        assert!(e.is_syntax());
        let inner: Error = e.into();
        assert_eq!(inner.kind(), ErrorKind::InvalidData);
    }
}

pub fn run() {
    record();
    document();
    borrowed();
    errors();
    let mut value = serde_json::Value::Null;
    let missing = &value["absent"];
    assert!(missing.is_null());
    assert_eq!(missing, <&serde_json::Value>::default());
    value["π"] = serde_json::json!({"a":[1,2]});
    assert_eq!(value["π"]["a"][1], 2);
    value["π"]["a"][0] = serde_json::Value::Null;
    assert!(value["π"]["a"][0].is_null());
    println!("checked string and byte borrows, errors, and insertion");
}
