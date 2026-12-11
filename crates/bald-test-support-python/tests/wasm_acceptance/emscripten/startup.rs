use std::fs;

use serde_json::json;

use super::super::{absolute, canonical_linkers, save};
use super::{Dynamic, Sdk, Width, expect_stdout, work_directory};

const LEAF: &str = r#"
static int value=20;
__attribute__((constructor)) static void init(void){value++;}
int leaf(void){return value*2;}
"#;

const PARENT: &str = "extern int leaf(void); int result(void){return leaf();}";

const MAIN: &str = r#"
#include <stdio.h>
extern int result(void);
int main(void){int n=result();printf("answer=%d\n",n);return n!=42;}
"#;

const LOCATE: &str = "Module['locateFile']=(path,prefix)=>prefix+(path==='libleaf.so'?'plugins/':'')+path;\n";

#[test]
#[ignore = "requires a pinned Emscripten SDK, Node, and Bald linkers"]
fn startup_dependency_search() {
    let sdk = Sdk::from_environment();
    let work = work_directory("startup");
    let node = sdk.node();
    let linkers = canonical_linkers();
    let report = std::env::var_os("BALD_EMSCRIPTEN_STARTUP_REPORT").map(absolute);
    if report.is_some() {
        assert_eq!(linkers.len(), 1, "set one linker when supplying a startup report path");
    }
    for (index, linker) in linkers.iter().enumerate() {
        let mut records = Vec::new();
        for width in Width::ALL {
            for producer in ["bald", "lld"] {
                let name = format!("{index}-wasm{}-{producer}", width.bits());
                let d = Dynamic::new(&sdk, work.join(&name), linker, false, false, width);
                fs::create_dir(d.work.join("plugins")).unwrap();
                d.write("leaf.c", LEAF);
                d.compile(producer == "bald", ["leaf.c", "-sSIDE_MODULE=1", "-O1"], "plugins/libleaf.so");
                d.write("parent.c", PARENT);
                d.compile(
                    producer == "bald",
                    ["parent.c", "plugins/libleaf.so", "-sSIDE_MODULE=1", "-O1", "-Wl,--rpath=$ORIGIN/plugins"],
                    "parent.wasm",
                );
                d.write("main.c", MAIN);
                d.write("locate.js", LOCATE);
                for host in ["bald", "lld"] {
                    for locate in [false, true] {
                        let mut args =
                            vec!["main.c", "parent.wasm", "-Lplugins", "-sMAIN_MODULE=2", "-sENVIRONMENT=node"];
                        if locate {
                            args.extend(["--pre-js", "locate.js"]);
                        }
                        let script = format!("{host}-{locate}.js");
                        d.compile(host == "bald", args, &script);
                        let output = sdk.run_node(&d.work, node.as_os_str(), [&script]);
                        if locate {
                            expect_stdout(&output, "answer=42");
                        } else {
                            let stderr = String::from_utf8_lossy(&output.stderr);
                            assert!(!output.status.success() && stderr.contains("libleaf.so"), "{stderr}");
                        }
                        records.push(json!({
                            "width": width.bits(), "library_linker": producer, "host_linker": host, "locate_file": locate,
                            "result": if locate { "answer=42" } else { "startup does not search rpath" },
                        }));
                    }
                    eprintln!("PASS: startup dependency search {name}, host {host}");
                }
            }
        }
        let path = report.clone().unwrap_or_else(|| work.join(format!("startup-{index}.json")));
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        save(&path, &json!(records));
    }
}
