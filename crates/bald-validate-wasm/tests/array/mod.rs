//! Exercise a real signed address relocation into a read-only array.
use super::{compile, contradiction, link_for};
use bald_validate_wasm::{Coverage, Error, Runtime, validate};
use wasmparser::{KnownCustom, Linking, Operator, Parser, Payload, Validator};

const APP: &str = r#"
extern const unsigned char table[];
extern int consume(const unsigned char *);
int entry(void) {return consume(table);}
"#;
const LIB: &str = "int consume(const unsigned char *p) {return p[0]+p[4];}";
const ARRAY: &str = r#"const unsigned char table[]="AbCdEfGh";"#;

fn mutations(inputs: &[&[u8]], image: &[u8], gc: bool, runtime: Runtime) {
    let mut address = None;
    let mut segment = None;
    let mut end = None;
    for payload in Parser::new(0).parse_all(image) {
        let p = payload.unwrap();
        if let Payload::CodeSectionEntry(body) = p {
            let mut reader = body.get_operators_reader().unwrap();
            while !reader.eof() {
                let (op, at) = reader.read_with_offset().unwrap();
                if let Operator::I32Const { value } = op {
                    assert_eq!(value, if runtime == Runtime::Lld { 1024 } else { 65536 });
                    address = Some(at as usize + 1);
                }
            }
        } else if let Payload::DataSection(d) = p {
            let row = d.into_iter().next().unwrap().unwrap();
            // The profile uses memory index zero and a constant offset.
            segment = Some(row.range.start as usize + 2);
            end = Some(row.range.end as usize);
        }
    }
    let mut wrong = image.to_vec();
    wrong[end.unwrap() - 1] ^= 1; // Even the unused terminating zero.
    contradiction(inputs, &wrong, gc, runtime, "initialized array");
    wrong.copy_from_slice(image);
    let at = address.unwrap();
    // Same value in four bytes followed by a NOP. The signed LEB
    // must occupy every byte of the input relocation field.
    wrong[at + 3] = 0;
    wrong[at + 4] = 1;
    contradiction(inputs, &wrong, gc, runtime, "wrong address");
    wrong.copy_from_slice(image);
    wrong[at] += 1;
    contradiction(inputs, &wrong, gc, runtime, "wrong address");
    // Coordinate both mutations. Calls would now see the same bytes,
    // but neither address agrees with the requested layout.
    wrong[segment.unwrap()] += 1;
    contradiction(inputs, &wrong, gc, runtime, "array base");
}

fn wrong_inputs(app: &[u8], lib: &[u8], array: &[u8], image: &[u8]) {
    let reject = |inputs: &[&[u8]]| {
        for obj in inputs {
            Validator::new().validate_all(obj).unwrap();
        }
        assert!(matches!(validate(inputs, image, "entry", true, Runtime::Bald), Err(Error::Unsupported(_))));
    };
    reject(&[app, lib]);
    reject(&[app, lib, array, array]);
    let mut controls = 0;
    for payload in Parser::new(0).parse_all(array) {
        if let Payload::CustomSection(c) = payload.unwrap()
            && let KnownCustom::Linking(l) = c.as_known()
        {
            for part in l.subsections() {
                let mut bad = array.to_vec();
                let part = part.unwrap();
                if let Linking::SymbolTable(rows) = part {
                    bad[rows.range().end as usize - 1] -= 1; // symbol no longer covers the last byte
                } else if let Linking::SegmentInfo(rows) = part {
                    bad[rows.range().end as usize - 2] = 12; // alignment exceeds the profile
                } else {
                    panic!("unexpected linking subsection");
                }
                reject(&[app, lib, &bad]);
                controls += 1;
            }
        }
    }
    assert_eq!(controls, 2);
    let at = Parser::new(0)
        .parse_all(app)
        .find_map(|p| {
            if let Payload::CustomSection(c) = p.unwrap()
                && c.name() == "reloc.CODE"
            {
                Some(c.data_offset() as usize)
            } else {
                None
            }
        })
        .unwrap();
    // Code index, count and the first address relocation all fit in bytes.
    assert_eq!(&app[at + 1..at + 4], &[2, 4, 4]);
    // Shift the field, point the relocation at a function symbol,
    // or give the array an unsupported interior addend.
    for (field, new) in [(3, 5), (4, 0), (5, 1)] {
        let mut bad = app.to_vec();
        bad[at + field] = new;
        reject(&[&bad, lib, array]);
    }
}

#[test]
#[ignore = "requires clang --target=wasm32, Node, wasm-ld and Bald"]
fn initialized_array_and_address() {
    for runtime in [Runtime::Bald, Runtime::Lld, Runtime::BaldIncremental] {
        let temp = tempfile::tempdir().unwrap();
        let dir = temp.path();
        let app = compile(dir, "app", APP);
        let lib = compile(dir, "lib", LIB);
        let array = compile(dir, "array", ARRAY);
        let inputs = [app.as_slice(), lib.as_slice(), array.as_slice()];
        let publish = |inputs: &[&[u8]], gc, expected, size: usize| {
            let (image, log) = link_for(dir, runtime, gc, expected, &["array.o"]);
            let coverage = Coverage { functions: 2, fields: 2, bytes: 27 + size, discarded: 0 };
            let got = validate(inputs, &image, "entry", gc, runtime).unwrap();
            assert_eq!(got, coverage);
            (image, log)
        };
        for gc in [false, true] {
            let (image, _) = publish(&inputs, gc, 134, 9);
            mutations(&inputs, &image, gc, runtime);
            if gc && runtime == Runtime::Bald {
                wrong_inputs(&app, &lib, &array, &image);
            }
            if gc && runtime == Runtime::BaldIncremental {
                let changed = ARRAY.replace("AbCd", "FbCd");
                let array = compile(dir, "array", &changed);
                let current = [app.as_slice(), lib.as_slice(), array.as_slice()];
                let (patch, log) = publish(&current, true, 139, 9);
                assert!(log.contains("patch-link:"), "{log}");
                contradiction(&current, &image, gc, runtime, "initialized array");
                let large = compile(dir, "array", &changed.replace("[]", "[129]"));
                let larger = [app.as_slice(), lib.as_slice(), large.as_slice()];
                let (_, log) = publish(&larger, true, 139, 129);
                assert!(log.contains("wasm-inputs:"), "{log}");
                contradiction(&larger, &patch, gc, runtime, "initialized array");
            }
        }
    }
}
