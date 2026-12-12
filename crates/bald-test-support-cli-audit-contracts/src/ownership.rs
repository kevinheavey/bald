//! A switch-looking output name must survive both driver selection and
//! parsing, and a bare Mach-O `-y` or LLVM MinGW `-O` must leave the sole
//! object as an input.

use std::path::Path;

use bald_test_support_cli_audit_oracle::drivers::is_gnu;
use bald_test_support_cli_audit_oracle::text::contains;
use bald_test_support_cli_audit_runner::{Task, read_bytes, remove, transport, write};

use crate::magic;

pub fn run(task: &mut Task<'_>, root: &Path, obj: &Path) -> Result<(), String> {
    let driver = task.driver;
    let coff = driver.name == "coff";
    // BFD 2.44 pre-scans -m even inside -o's value. Use a diagnostic switch
    // for the parity link and check Bald's stricter contract below.
    let bfd = is_gnu(driver.name);
    let name = if bfd {
        "--fatal-warnings"
    } else if coff {
        "-mwasm32.exe"
    } else {
        "-mwasm32"
    };
    let output = root.join(name);
    let mut flags: Vec<String> = driver.flags.iter().map(|&flag| flag.to_owned()).collect();
    if coff {
        flags.push(format!("/out:{name}"));
    } else {
        flags.extend(["-o".to_owned(), name.to_owned()]);
    }
    let payload = b"bald ownership section payload";
    if driver.name == "macho" {
        write(&root.join("--fatal-warnings"), payload);
        flags.extend(["-sectcreate", "__DATA", "__ownership", "--fatal-warnings", "-y"].map(str::to_owned));
    }
    if driver.name == "mingw" {
        flags.push("-O".to_owned());
    }
    // Use a name without a recognized object suffix: option handling must
    // present it to the linker as an input, even when it looks numeric.
    std::fs::copy(obj, root.join("7")).map_err(|error| error.to_string())?;
    flags.push("7".to_owned());
    let magic = magic(driver.name);
    let starts = |path: &Path| read_bytes(path).unwrap_or_default().starts_with(magic);
    let replaced =
        |by: &str| flags.iter().map(|arg| if arg == name { by.to_owned() } else { arg.clone() }).collect::<Vec<_>>();
    for frontend in ["reference", "universal", "standalone"] {
        let command = if frontend == "reference" { task.reference() } else { task.bald(frontend, false) };
        for response in [false, true] {
            remove(&output);
            let result = task.invoke(command.clone().args(&flags), root, response);
            let case = format!("{frontend}/{}", transport(response));
            let data = read_bytes(&output).unwrap_or_default();
            task.health(&case, &result);
            task.check(
                result.ok() && data.starts_with(magic),
                "owned-output-and-independent-input",
                &case,
                &result,
                "",
            );
            if !coff {
                let literal = root.join("--");
                remove(&literal);
                let held = task.invoke(command.clone().args(replaced("--")), root, response);
                task.check(held.ok() && starts(&literal), "owned-terminator-is-output-name", &case, &held, "");
                remove(&output);
                let missing = task.invoke(command.clone().args(&flags).arg("-o"), root, response);
                task.health(&case, &missing);
                task.check(
                    missing.failed() && read_bytes(&output).is_none(),
                    "missing-final-output-value-is-rejected",
                    &case,
                    &missing,
                    "",
                );
            }
            if bfd && frontend != "reference" {
                let literal = root.join("-mwasm32");
                remove(&literal);
                let wasm = task.invoke(command.clone().args(replaced("-mwasm32")), root, response);
                task.check(wasm.ok() && starts(&literal), "gnu-output-name-cannot-select-wasm", &case, &wasm, "");
            }
            if driver.name == "macho" {
                task.check(
                    contains(&data, payload) && contains(&data, b"_entry\0"),
                    "macho-section-and-input-symbol-survive",
                    &case,
                    &result,
                    "",
                );
            }
        }
    }
    Ok(())
}
