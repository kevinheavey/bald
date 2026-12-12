use bald_test_support_base::bald_executable;
use bald_test_support_drivers::write_fixture;
use bald_test_support_host_tools::skip_unless;
use bald_test_support_pe::pe::{P, has, run};
use std::path::Path;
use std::process::Command;

const GNU_PE_LD: &str = "/opt/bald-test/binutils-2.44-x86_64-w64-mingw32/bin/x86_64-w64-mingw32-ld";

/// The export directory's and the CodeView debug directory entry's
/// `TimeDateStamp`, as `objdump -p` and `llvm-readobj` print them.
fn stamps(image: &Path) -> (String, String) {
    let dump = run(Command::new("x86_64-w64-mingw32-objdump").arg("-p").arg(image));
    let export = dump
        .lines()
        .find_map(|line| line.strip_prefix("Time/Date stamp"))
        .map(|value| value.trim().to_owned())
        .unwrap_or_default();
    let debug = run(Command::new("llvm-readobj").arg("--coff-debug-directory").arg(image));
    let debug = debug
        .lines()
        .find_map(|line| line.trim().strip_prefix("TimeDateStamp:"))
        .map(|value| value.trim().to_owned())
        .unwrap_or_default();
    (export, debug)
}

/// GNU ld's `--insert-timestamp` (libtool/MSYS2-style reproducible builds pass
/// it with `SOURCE_DATE_EPOCH`) writes the image's stamp into the export
/// directory's `TimeDateStamp` as well as the COFF file header (pe-dll.c fills
/// `edata_d + 4` from `pe_data->timestamp`), and leaves the `--build-id`
/// CodeView debug directory entry's stamp at 0.
#[test]
fn insert_timestamp_stamps_the_export_directory_not_the_debug_directory() {
    skip_unless!(
        has("x86_64-w64-mingw32-gcc") && has("x86_64-w64-mingw32-objdump") && has("llvm-readobj"),
        "skipping: MinGW gcc/objdump or llvm-readobj unavailable"
    );
    let reference_ld = std::env::var_os("BALD_REFERENCE_MINGW_LD")
        .map_or_else(|| std::path::PathBuf::from(GNU_PE_LD), std::path::PathBuf::from);
    skip_unless!(reference_ld.exists(), "skipping: {GNU_PE_LD} unavailable");
    let t = P::new();
    let source = write_fixture(
        t.path("t.c"),
        "int __stdcall DllMainCRTStartup(void *h, unsigned r, void *p) { return 1; }\n\
         __declspec(dllexport) int answer(void) { return 42; }\n",
    );
    let object = t.path("t.o");
    run(Command::new("x86_64-w64-mingw32-gcc").args(["-O2", "-c"]).arg(&source).arg("-o").arg(&object));
    let link = |linker: &Path, out: &str| {
        let image = t.path(out);
        run(Command::new(linker)
            .args(["-m", "i386pep", "--shared", "--insert-timestamp", "--build-id", "-o"])
            .arg(&image)
            .arg(&object)
            .env("SOURCE_DATE_EPOCH", "1700000000")
            .env("BALD_CACHE", "0"));
        image
    };
    let reference = stamps(&link(&reference_ld, "ref.dll"));
    let bald = stamps(&link(&bald_executable(), "bald.dll"));
    assert_eq!(reference.0, "6553f100", "GNU ld export directory stamp: {reference:?}");
    assert_eq!(bald, reference, "(export directory stamp, debug directory stamp): bald vs GNU ld");
}
