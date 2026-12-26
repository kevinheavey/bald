use std::borrow::Cow;
use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fs;
use std::path::Path;
use std::process::Command;

use bald_llvm_lto::Session;
use bald_llvm_lto_adapter::adapter::{self, Backend, Options, Request};
use bald_llvm_lto_bridge::{Compiler, EncodedRequest};
use bald_llvm_lto_types::{Module, ModuleMetadata, Resolutions};
use bald_llvm_wasm_metadata::wasm_metadata::Reader;
use bald_test_support_lto::audit::Toolchain;

/// Runs `clang <args> <source> -o <output>` and requires success.
fn clang<S: AsRef<OsStr>>(clang: &OsStr, args: impl IntoIterator<Item = S>, source: &Path, output: &Path) {
    assert!(Command::new(clang).args(args).arg(source).arg("-o").arg(output).status().unwrap().success());
}

/// A two-thread, non-PIC adapter request with no skipped modules or LLVM args.
fn request<'a>(
    options: &'a Options,
    modules: &'a [Module<'a>],
    output: &'a Path,
    optimize: u8,
    cache: Option<&'a Path>,
) -> Request<'a> {
    Request { options, modules, skipped: &[], output, optimize, threads: 2, pic: false, cache, llvm_args: &[] }
}

fn file_name_starts_with(path: &Path, prefix: &str) -> bool {
    path.file_name().unwrap().to_str().unwrap().starts_with(prefix)
}

/// `llvmcache-*` objects and their modification times under `cache`.
fn cache_objects(cache: &Path) -> Vec<(std::path::PathBuf, std::time::SystemTime)> {
    let mut objects = Vec::new();
    if cache.is_dir() {
        for namespace in fs::read_dir(cache).unwrap() {
            let namespace = namespace.unwrap().path();
            if namespace.file_name() == Some(OsStr::new("llvmcache.timestamp")) {
                assert!(namespace.is_file());
                continue;
            }
            assert!(namespace.is_dir(), "unexpected cache entry {}", namespace.display());
            assert!(file_name_starts_with(&namespace, "bald-"));
            for entry in fs::read_dir(namespace).unwrap() {
                let path = entry.unwrap().path();
                if file_name_starts_with(&path, "llvmcache-") {
                    let modified = fs::metadata(&path).unwrap().modified().unwrap();
                    objects.push((path, modified));
                }
            }
        }
    }
    objects.sort();
    objects
}

fn fields<Name: AsRef<[u8]>>(metadata: &ModuleMetadata<Name>) -> BTreeMap<Vec<u8>, (u32, bool)> {
    metadata
        .symbols
        .iter()
        .filter(|(_, flags)| flags & 0x3800 != 0x800)
        .map(|(name, flags)| (name.as_ref().to_vec(), (flags & 0x700, flags & 0x3800 == 0x1000)))
        .collect()
}

#[test]
fn resolution_fields_match_liblto_reader() {
    let (library, helper, clang_path) = if let Some(directory) = std::env::var_os("BALD_TEST_WASM_METADATA_BACKEND") {
        let backend = Backend::discover(Some(Path::new(&directory)), false).unwrap().unwrap();
        let clang = std::env::var_os("BALD_TEST_CLANG").expect("matching Clang required");
        (backend.library, backend.helper, clang)
    } else {
        let Some(toolchain) = Toolchain::discover() else {
            return;
        };
        (toolchain.library, toolchain.helper, toolchain.clang.into_os_string())
    };
    let liblto = Session::open(&library).unwrap();
    let reader = Reader::open(&helper, liblto.runtime()).unwrap();
    for triple in [b"wasm32-unknown-emscripten".as_slice(), b"wasm64-unknown-emscripten"] {
        let symbols = reader.runtime_libcalls(triple, &[]).unwrap();
        assert!(symbols.iter().any(|name| name == "memcpy"));
        assert!(symbols.iter().any(|name| name == "__divti3"));
        assert!(symbols.iter().all(|name| !name.is_empty()));
    }
    let directory = tempfile::tempdir().unwrap();
    // Constrained floating-point operations disable speculative filtering.
    let constrained = directory.path().join("constrained.ll");
    fs::write(&constrained, r#"
        target triple = "wasm32-unknown-emscripten"
        declare double @llvm.experimental.constrained.fadd.f64(double, double, metadata, metadata)
        define double @strict_add(double %x, double %y) {
            %r = call double @llvm.experimental.constrained.fadd.f64(double %x, double %y, metadata !"round.dynamic", metadata !"fpexcept.strict")
            ret double %r
        }
    "#).unwrap();
    let constrained_bc = constrained.with_extension("bc");
    clang(&clang_path, ["--target=wasm32", "-emit-llvm", "-c"], &constrained, &constrained_bc);
    let constrained_bytes = fs::read(&constrained_bc).unwrap();
    assert_eq!(
        reader.runtime_libcalls(b"wasm32-unknown-emscripten", &[&constrained_bytes]).unwrap(),
        reader.runtime_libcalls(b"wasm32-unknown-emscripten", &[]).unwrap()
    );
    {
        let compiler = Compiler::open(&helper, liblto.runtime()).unwrap();
        let encode = |modules: &[Module<'_>]| {
            let records: Vec<_> = modules
                .iter()
                .map(|m| bald_lto_request::Module { identifier: Cow::Borrowed(m.identifier), symbols: &m.resolutions })
                .collect();
            bald_lto_request::encode(
                &bald_lto_request::Config { opt: 2, cgo: 2, threads: 2, partitions: 1, ..Default::default() },
                &records,
            )
            .unwrap()
        };
        let invalid =
            [Module { identifier: "bad.o", bytes: b"not bitcode", resolutions: Resolutions::Ordered(vec![]) }];
        let run_invalid = |modules: &[Module<'_>]| {
            let config = bald_lto_request::Config { opt: 2, cgo: 2, threads: 2, partitions: 1, ..Default::default() };
            compiler.run(EncodedRequest::new(&config, modules, |name| Ok(Cow::Borrowed(name))).unwrap())
        };
        assert!(run_invalid(&invalid).is_err());
        let source = directory.path().join("configured.c");
        let object = source.with_extension("o");
        fs::write(&source, "int result(void) { return 42; }").unwrap();
        let output = directory.path().join("configured.wasm");
        for width in [32, 64] {
            for mode in ["full", "thin"] {
                clang(
                    &clang_path,
                    [format!("--target=wasm{width}"), format!("-flto={mode}"), "-O2".into(), "-c".into()],
                    &source,
                    &object,
                );
                let bytes = fs::read(&object).unwrap();
                let metadata = reader.read(&bytes).unwrap().unwrap();
                let mut modules = [Module {
                    identifier: "configured.o",
                    bytes: &bytes,
                    resolutions: Resolutions::Ordered(vec![7; metadata.symbols.len()]),
                }];
                let opts = Options::default();
                let cache = directory.path().join(format!("cache-{width}-{mode}"));
                let cache_dir = (mode == "thin").then_some(cache.as_path());
                let run = |modules: &[Module<'_>]| {
                    adapter::compile(&compiler, request(&opts, modules, &output, 2, cache_dir)).unwrap()
                };
                let first = run(&modules);
                let initial_cache = cache_objects(&cache);

                // Repeated full/ThinLTO calls share this exact LLVM instance:
                // no leaked compiler graph, reparsed global flags or escaped buffers.
                assert_eq!(run(&modules), first);
                assert_eq!(run(&modules), first);
                if mode == "thin" {
                    assert!(!initial_cache.is_empty(), "missing ThinLTO cache objects");
                    assert_eq!(initial_cache, cache_objects(&cache), "warm compilation rewrote cache objects");
                    let list = directory.path().join(format!("linked-{width}.txt"));
                    let identifier = object.to_str().unwrap().to_owned();
                    let index_modules = [Module {
                        identifier: &identifier,
                        bytes: &bytes,
                        resolutions: Resolutions::Ordered(vec![7; metadata.symbols.len()]),
                    }];
                    let mut options = Options::default();
                    options.index_only.request(Some(&list));
                    let index_run = |options: &Options| {
                        adapter::compile(&compiler, request(options, &index_modules, &output, 2, None))
                    };
                    assert!(index_run(&options).unwrap().is_empty());
                    assert_eq!(fs::read(&list).unwrap(), format!("{identifier}\n").as_bytes());
                    let mut invalid = options;
                    invalid.index_only.request(Some(directory.path()));
                    assert!(index_run(&invalid).is_err());
                }
                let request = encode(&modules);
                for end in 0..request.len() {
                    assert!(bald_lto_request::decode::decode(&request[..end]).is_err());
                }
                for bits in [32, 255] {
                    let mut malformed = request.clone();
                    *malformed.last_mut().unwrap() = bits;
                    assert!(bald_lto_request::decode::decode(&malformed).is_err());
                }
                for values in [vec![], vec![7, 7]] {
                    modules[0].resolutions = Resolutions::Ordered(values);
                    assert!(run_invalid(&modules).is_err());
                }
            }
        }
    }
    // Alternate per-request optimization levels within one process.
    {
        let compiler = Compiler::open(&helper, liblto.runtime()).unwrap();
        let source = directory.path().join("repeated.c");
        let object = source.with_extension("bc");
        fs::write(&source, "int helper(int x){return x+1;} int result(void){return helper(41);}").unwrap();
        clang(
            &clang_path,
            ["--target=wasm32", "-flto", "-O0", "-Xclang", "-disable-O0-optnone", "-c"],
            &source,
            &object,
        );
        let bytes = fs::read(&object).unwrap();
        let metadata = reader.read(&bytes).unwrap().unwrap();
        let modules = [Module {
            identifier: "repeated.bc",
            bytes: &bytes,
            resolutions: Resolutions::Ordered(
                metadata.symbols.iter().map(|(name, _)| if name.as_ref() == b"result" { 7 } else { 5 }).collect(),
            ),
        }];
        let options = Options::default();
        let compile = |level| adapter::compile(&compiler, request(&options, &modules, &object, level, None)).unwrap();
        let optimized = compile(2);
        let unoptimized = compile(0);
        assert_ne!(optimized, unoptimized);
        assert_eq!(compile(2), optimized);
        assert_eq!(compile(0), unoptimized);
    }
    let source = directory.path().join("symbols.c");
    fs::write(
        &source,
        r#"
        extern int missing(int);
        extern int optional(int) __attribute__((weak));
        double sine(double x) { return __builtin_sin(x); }
        int common;
        __attribute__((weak)) int weak_data = 3;
        __attribute__((visibility("hidden"))) int hidden = 4;
        __attribute__((visibility("protected"))) int protected_data = 5;
        static int local(int x) { return x + 1; }
        int alias(int) __attribute__((weak,alias("local")));
        __attribute__((used)) static int kept(int x) { return x + 2; }
        __attribute__((constructor)) static void init(void) { common = 7; }
        __attribute__((export_name("answer"))) int result(int x) {
            return alias(x) + missing(x) + (optional ? optional(x) : 0)
                + common + weak_data + hidden + protected_data;
        }
    "#,
    )
    .unwrap();
    for width in [32, 64] {
        for mode in ["full", "thin"] {
            let mut matching = None;
            for mismatch in [false, true] {
                let object = directory.path().join("symbols.bc");
                let mut command = Command::new(&clang_path);
                command
                    .args([format!("--target=wasm{width}"), format!("-flto={mode}")])
                    .args(["-O1", "-ffast-math", "-fcommon", "-c"])
                    .arg(&source)
                    .arg("-o")
                    .arg(&object);
                // The override is scoped to the compiler child and exercises
                // LLVM's producer-mismatch upgrade fallback.
                if mismatch {
                    command.env("LLVM_OVERRIDE_PRODUCER", "deliberately-different-producer");
                }
                assert!(command.status().unwrap().success());
                let bytes = fs::read(object).unwrap();
                let old = liblto.metadata(&bytes).unwrap();
                let hints = reader.runtime_libcalls(&old.triple, &[&bytes]).unwrap();
                for required in ["memcpy", "memmove", "memset", "__divti3", "sin", "sinf", "fma"] {
                    assert!(hints.iter().any(|name| name == required), "{required}");
                }
                assert!(!hints.iter().any(|name| name == "cos" || name == "cosf"));
                assert_eq!(
                    reader.runtime_libcalls(&old.triple, &[&bytes[..8]]).unwrap(),
                    reader.runtime_libcalls(&old.triple, &[]).unwrap(),
                    "unreadable hints retain conservative speculation"
                );
                assert!(!old.adapter_symbols_ordered);
                let new = reader.read(&bytes).unwrap();
                assert_eq!(new.is_none(), mismatch, "producer routing");
                // What LLVM rebuilds for another's bitcode is what its own
                // has: the same symbols and flags, in the same order.
                let rebuilt = reader.rebuilt(&bytes).unwrap().unwrap();
                assert!(rebuilt.adapter_symbols_ordered);
                if let Some(metadata) = &new {
                    matching = Some(metadata.symbols.iter().map(|(n, f)| (n.to_vec(), *f)).collect::<Vec<_>>());
                }
                let symbols: Vec<_> = rebuilt.symbols.iter().map(|(n, f)| (n.to_vec(), *f)).collect();
                assert_eq!(Some(&symbols), matching.as_ref(), "wasm{width} {mode} mismatch={mismatch}");
                // The Rust block reader handles wrappers and concatenation.
                let mut wrapped = Vec::new();
                for word in [0x0b17c0deu32, 0, 20, bytes.len() as u32, 0] {
                    wrapped.extend_from_slice(&word.to_le_bytes());
                }
                wrapped.extend_from_slice(&bytes);
                wrapped.extend_from_slice(&[0xff; 16]);
                let wrapped_metadata = reader.read(&wrapped).unwrap();
                assert_eq!(wrapped_metadata.is_none(), mismatch);
                if let (Some(raw), Some(wrapped)) = (&new, wrapped_metadata) {
                    assert_eq!(fields(raw), fields(&wrapped));
                }
                let mut concatenated = bytes.clone();
                concatenated.extend_from_slice(&bytes[4..]);
                assert!(reader.read(&concatenated).unwrap().is_none());

                if let Some(metadata) = &new {
                    assert!(metadata.adapter_symbols_ordered);
                    assert!(metadata.symbols.iter().all(|(name, _)| matches!(name, Cow::Borrowed(_))));
                }
                let new = new.unwrap_or_else(|| liblto.metadata(&bytes).unwrap().map_names(Cow::Owned));
                assert_eq!(new.triple, old.triple);
                assert_eq!(fields(&new), fields(&old), "wasm{width} {mode} mismatch={mismatch}");
                // Truncation reports an error rather than yielding partial
                // metadata; the adapter retains no module between calls.
                assert!(!matches!(reader.read(&bytes[..8]), Ok(Some(_))));
                assert!(!matches!(reader.read(&bytes[..bytes.len() / 2]), Ok(Some(_))));
                let again = reader
                    .read(&bytes)
                    .unwrap()
                    .unwrap_or_else(|| liblto.metadata(&bytes).unwrap().map_names(Cow::Owned));
                assert_eq!(fields(&again), fields(&old));
            }
        }
    }
}

#[test]
fn same_shape_comdat_probes_keep_the_original_bitcode() {
    use bald_llvm_lto_types::NativeSymbols;
    let Some(tools) = Toolchain::discover() else { return };
    let session = Session::open(&tools.library).unwrap();
    let compiler = Compiler::open(&tools.helper, session.runtime()).unwrap();
    let directory = tempfile::tempdir().unwrap();
    // More modules than the two threads: probes still come in module order.
    let markers = ["member-A", "member-B", "member-C", "member-D", "member-E", "member-F"];
    let bitcode = markers.map(|marker| {
        let source = directory.path().join("input.ll");
        let object = source.with_extension("bc");
        fs::write(
            &source,
            format!("$sample = comdat any\n@sample = linkonce_odr constant [8 x i8] c\"{marker}\", comdat\n"),
        )
        .unwrap();
        clang(tools.clang.as_os_str(), ["--target=x86_64-pc-windows-msvc", "-emit-llvm", "-c"], &source, &object);
        fs::read(object).unwrap()
    });
    let modules = [0, 1, 2, 3, 4, 5].map(|i| Module {
        identifier: ["a.obj", "b.obj", "c.obj", "d.obj", "e.obj", "f.obj"][i],
        bytes: &bitcode[i],
        resolutions: Resolutions::Ordered(vec![]),
    });
    let mut seen = Vec::new();
    let objects = adapter::compile_native(
        &compiler,
        request(&Options::default(), &modules, &directory.path().join("output.obj"), 2, None),
        NativeSymbols { definitions: &["sample".into()], ..Default::default() },
        Some(&mut |probes| {
            for probe in probes {
                assert!(probe.comdats().any(|name| name == b"sample"));
                assert!(probe.bytes.windows(8).any(|window| window == markers[probe.module].as_bytes()));
                seen.push(probe.module);
            }
            probes[0].preserve_comdat(b"sample");
            Ok((1..6).map(|module| (module, b"sample".to_vec())).collect())
        }),
        None,
    )
    .unwrap()
    .unwrap();
    assert_eq!(seen, [0, 1, 2, 3, 4, 5]);
    assert!(objects.iter().any(|object| object.windows(8).any(|window| window == markers[0].as_bytes())));
}
