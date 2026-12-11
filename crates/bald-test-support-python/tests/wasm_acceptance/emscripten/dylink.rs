use std::fs;

use super::super::canonical_linkers;
use super::{Dynamic, Sdk, Width, dynamic_routes, expect_stdout, work_directory};

const SIDE: &str = r#"
extern int external;
extern int callback(int);
__attribute__((weak)) extern int absent;
__attribute__((weak)) extern int absent_function(void);
int value=20; int *p=&value; int (*f)(int)=callback;
__attribute__((constructor)) static void init(void){value++;}
int result(void){if(&absent || absent_function)return -1;return *p+external+f(11);}
"#;

const HOST: &str = r#"
#include <dlfcn.h>
#include <stdio.h>
#include <emscripten.h>
EMSCRIPTEN_KEEPALIVE int external=10;
EMSCRIPTEN_KEEPALIVE int callback(int x){return x;}
int main(int argc,char **argv){
    void *h=dlopen(argv[1],RTLD_NOW);
    if(!h){puts(dlerror());return 1;}
    int(*f)(void)=dlsym(h,"result"); if(!f)return 2;
    int n=f(); if(n!=42)return 3;
    printf("answer=%d\n",n); dlclose(h); return 0;
}
"#;

const SYMBOLIC: &str = r#"
int value=20; int *p=&value;
int callback(int x){return x+1;} int (*f)(int)=callback;
extern int external;
int result(void){return *p+f(11)+external;}
"#;

const LEAF: &str = r#"
int external=9;
__attribute__((constructor)) static void init(void){external++;}
int callback(int x){return x;}
"#;

const STARTUP: &str = r#"
#include <stdio.h>
#include <stdlib.h>
extern int result(void);
static int initialized;
__attribute__((constructor)) static void init(void){initialized=1;}
int main(void){
    int *p=malloc(sizeof(int)); if(!p)return 1;
    *p=result(); if(*p!=42 || !initialized)return 2;
    printf("answer=%d\n",*p);free(p);return 0;
}
"#;

fn host(d: &Dynamic<'_>, input: &str, output: &str) {
    d.compile(d.main_linker, [input, "-sMAIN_MODULE=2", "-sENVIRONMENT=node"], output);
}

fn node(d: &Dynamic<'_>, args: &[&str], expected: &str) {
    expect_stdout(&d.run(args), expected);
}

fn symbols(d: &Dynamic<'_>) {
    d.write("side.c", SIDE);
    d.write("main.c", HOST);
    d.compile(true, ["side.c", "-sSIDE_MODULE=1", "-O1"], "side.wasm");
    host(d, "main.c", "main.js");
    node(d, &["main.js", "side.wasm"], "answer=42");

    d.write("symbolic.c", SYMBOLIC);
    let symbolic_host = HOST
        .replace("#include <stdio.h>", "#include <stdio.h>\n#include <stdlib.h>")
        .replace(
            "EMSCRIPTEN_KEEPALIVE int external=10;",
            "EMSCRIPTEN_KEEPALIVE int external=10; EMSCRIPTEN_KEEPALIVE int value=100;",
        )
        .replace("if(n!=42)", "if(n!=atoi(argv[2]))");
    d.write("symbolic-main.c", &symbolic_host);
    host(d, "symbolic-main.c", "symbolic-main.js");
    for (binding, expected) in [(&[][..], "121"), (&["-Wl,-Bsymbolic"][..], "42")] {
        let mut args = vec!["symbolic.c", "-sSIDE_MODULE=1", "-O1"];
        args.extend_from_slice(binding);
        d.compile(true, args, "symbolic.wasm");
        node(d, &["symbolic-main.js", "symbolic.wasm", expected], &format!("answer={expected}"));
    }
}

fn dependencies(d: &Dynamic<'_>) {
    // The pinned SDK loader loses weak-import metadata during recursive loading.
    d.write("dependent.c", &SIDE.replace("if(&absent || absent_function)return -1;", ""));
    d.write("leaf.c", LEAF);
    let dependency_host = HOST
        .replace("EMSCRIPTEN_KEEPALIVE int external=10;", "")
        .replace("EMSCRIPTEN_KEEPALIVE int callback(int x){return x;}", "");
    d.write("dependency-main.c", &dependency_host);
    host(d, "dependency-main.c", "dependency-main.js");
    for bald_leaf in [false, true] {
        d.compile(bald_leaf, ["leaf.c", "-sSIDE_MODULE=1", "-O1"], "libleaf.so");
        d.compile(true, ["dependent.c", "libleaf.so", "-sSIDE_MODULE=1", "-O1"], "dependent.wasm");
        node(d, &["dependency-main.js", "dependent.wasm"], "answer=42");
    }
    if d.main_linker {
        d.write("startup.c", STARTUP);
        d.compile(true, ["startup.c", "dependent.wasm", "-L.", "-sMAIN_MODULE=2", "-sENVIRONMENT=node"], "startup.js");
        node(d, &["startup.js"], "answer=42");
    }

    d.compile(
        true,
        ["dependent.c", "libleaf.so", "-sSIDE_MODULE=1", "-O1", "-Wl,--rpath=$ORIGIN/../plugins"],
        "with-path.wasm",
    );
    fs::rename(d.work.join("libleaf.so"), d.work.join("runtime-leaf.bin")).unwrap();
    d.compile(
        d.main_linker,
        [
            "dependency-main.c",
            "-sMAIN_MODULE=2",
            "-sENVIRONMENT=node",
            "--embed-file",
            "runtime-leaf.bin@/plugins/libleaf.so",
            "--embed-file",
            "with-path.wasm@/modules/with-path.wasm",
            "--embed-file",
            "dependent.wasm@/modules/no-path.wasm",
        ],
        "path-main.js",
    );
    node(d, &["path-main.js", "/modules/with-path.wasm"], "answer=42");
    let missing = d.run(&["path-main.js", "/modules/no-path.wasm"]);
    assert!(!missing.status.success(), "dependency was found without the parent's runtime path");
}

#[test]
#[ignore = "requires a pinned Emscripten SDK, Node, and Bald linkers"]
fn dynamic_linking() {
    let sdk = Sdk::from_environment();
    let work = work_directory("dylink");
    let routes = dynamic_routes();
    for (index, linker) in canonical_linkers().iter().enumerate() {
        for &(partial, main_linker) in &routes {
            for width in Width::ALL {
                let name = format!("{index}-wasm{}-partial-{partial}-bald-host-{main_linker}", width.bits());
                let d = Dynamic::new(&sdk, work.join(&name), linker, partial, main_linker, width);
                symbols(&d);
                dependencies(&d);
                eprintln!("PASS: dynamic linking {name}");
            }
        }
    }
}
