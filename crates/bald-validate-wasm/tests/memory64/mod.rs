//! Function indices stay u32. Address-sized arguments, memory and
//! the optional synthetic stack-pointer global must agree on i64.
use super::{APP, LIB, compile, compile_for, link_for};
use bald_validate_wasm::{Coverage, Error, Runtime, validate, validate64};
use wasmparser::{Parser, Payload, Validator};

#[test]
#[ignore = "requires clang --target=wasm64, Node with memory64, Bald and wasm-ld"]
fn memory64_addresses_and_stack() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let app = compile_for(
        dir,
        "app",
        "int at(const unsigned char*); int entry(void){return at((const unsigned char*)1024)+9;}",
        "--target=wasm64",
    );
    let lib = compile_for(dir, "lib", "int at(const unsigned char *p){return p[3];}", "--target=wasm64");
    let inputs = [app.as_slice(), lib.as_slice()];
    for runtime in [Runtime::Bald, Runtime::BaldIncremental, Runtime::Lld] {
        for gc in [true, false] {
            let (image, _) = link_for(dir, runtime, gc, 9, &["-mwasm64"]);
            let coverage = Coverage { functions: 2, fields: 1, bytes: 21, discarded: 0 };
            assert_eq!(validate64(&inputs, &image, "entry", gc, runtime).unwrap(), coverage);
            assert!(matches!(validate(&inputs, &image, "entry", gc, runtime), Err(Error::Unsupported(_))));
            // The neighboring byte also reads as zero at runtime. The
            // pointer immediate still has to match the original object.
            let mut shifted = image.clone();
            let at = shifted.windows(4).position(|w| w == [0x42, 0x80, 8, 0x10]).unwrap();
            shifted[at + 1] = 0x81;
            Validator::new().validate_all(&shifted).unwrap();
            let result = validate64(&inputs, &shifted, "entry", gc, runtime);
            assert!(matches!(result, Err(Error::Contradiction(s)) if s.contains("ordinary")));
            if !gc || runtime == Runtime::Lld {
                let start = Parser::new(0)
                    .parse_all(&image)
                    .find_map(|p| {
                        if let Payload::GlobalSection(s) = p.unwrap() { Some(s.range().start as usize) } else { None }
                    })
                    .unwrap();
                // Re-encode the exact same address as i32, keeping the
                // initializer internally consistent with its global type.
                let mut bad = image.clone();
                assert_eq!(&bad[start..start + 4], &[1, 0x7e, 1, 0x42]);
                bad[start + 1] = 0x7f;
                bad[start + 3] = 0x41;
                Validator::new().validate_all(&bad).unwrap();
                let result = validate64(&inputs, &bad, "entry", gc, runtime);
                assert!(matches!(result, Err(Error::Contradiction(s)) if s.contains("stack")));
            }
        }
    }

    // Without a memory instruction, a wrong memory width stays type-correct.
    let app = compile_for(dir, "app", APP, "--target=wasm64");
    let lib = compile_for(dir, "lib", LIB, "--target=wasm64");
    let (mut image, _) = link_for(dir, Runtime::Bald, true, 21, &["-mwasm64"]);
    let inputs = [app.as_slice(), lib.as_slice()];
    validate64(&inputs, &image, "entry", true, Runtime::Bald).unwrap();
    let narrow = compile(dir, "lib", LIB);
    assert!(matches!(validate64(&[&app, &narrow], &image, "entry", true, Runtime::Bald), Err(Error::Unsupported(_))));
    let start = Parser::new(0)
        .parse_all(&image)
        .find_map(|p| if let Payload::MemorySection(s) = p.unwrap() { Some(s.range().start as usize) } else { None })
        .unwrap();
    assert_eq!(image[start + 1], 4);
    image[start + 1] = 0;
    Validator::new().validate_all(&image).unwrap();
    let result = validate64(&inputs, &image, "entry", true, Runtime::Bald);
    assert!(matches!(result, Err(Error::Contradiction(s)) if s.contains("memory")));
}
