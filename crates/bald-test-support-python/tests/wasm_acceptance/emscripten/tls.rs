use super::super::canonical_linkers;
use super::{Dynamic, Sdk, Width, dynamic_routes, expect_stdout, work_directory};

const DEFINITION: &str = r#"
_Thread_local volatile int value=42;
_Thread_local volatile int zero __attribute__((aligned(64)));
"#;

const IMPORT: &str = r#"
extern _Thread_local volatile int value;
extern _Thread_local volatile int zero;
"#;

const SIDE: &str = r#"
int get(void){return value+zero;}
void set(int n){value=n;zero=1;}
"#;

const HOST: &str = r#"
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
static int (*get)(void);
static void (*set)(int);
static void *worker(void *arg){
    if(get()!=42)return (void *)1;
    set((int)(intptr_t)arg);
    return (void *)(intptr_t)(get()!=(int)(intptr_t)arg+1);
}
int main(void){
    void *h=dlopen("side.wasm",RTLD_NOW);
    if(!h){puts(dlerror());return 1;}
    get=dlsym(h,"get");set=dlsym(h,"set");
    if(!get||!set||get()!=42)return 2;
    set(9);
    pthread_t a,b;void *ar,*br;
    if(pthread_create(&a,0,worker,(void *)19)||pthread_create(&b,0,worker,(void *)29))return 3;
    if(pthread_join(a,&ar)||pthread_join(b,&br)||ar||br||get()!=10)return 4;
    puts("tls=42 isolated=10,20,30");return 0;
}
"#;

fn check(d: &Dynamic<'_>, scenario: &str) {
    d.write("main.c", HOST);
    let mut side_args = vec!["side.c", "-sSIDE_MODULE=1", "-pthread", "-O1"];
    if matches!(scenario, "dependency" | "symbolic-dependency") {
        d.write("leaf.c", DEFINITION);
        d.compile(true, ["leaf.c", "-sSIDE_MODULE=1", "-pthread", "-O1"], "leaf.so");
        d.write("side.c", &format!("{IMPORT}{SIDE}"));
        side_args.push("leaf.so");
    } else {
        d.write("side.c", &format!("{DEFINITION}{SIDE}"));
    }
    if matches!(scenario, "symbolic" | "symbolic-dependency") {
        side_args.push("-Wl,-Bsymbolic");
    }
    d.compile(true, side_args, "side.wasm");
    d.compile(
        d.main_linker,
        ["main.c", "-sMAIN_MODULE=1", "-sENVIRONMENT=node", "-sPTHREAD_POOL_SIZE=2", "-pthread", "-O1"],
        "main.js",
    );
    expect_stdout(&d.run(&["main.js"]), "tls=42 isolated=10,20,30");
}

#[test]
#[ignore = "requires a pinned Emscripten SDK, Node with pthreads, and Bald linkers"]
fn dynamic_tls() {
    let sdk = Sdk::from_environment();
    let work = work_directory("tls");
    let routes = dynamic_routes();
    let scenarios =
        std::env::var("BALD_EMSCRIPTEN_TLS_SCENARIOS").unwrap_or_else(|_| "local,symbolic,dependency".into());
    let scenarios = scenarios.split(',').collect::<Vec<_>>();
    for scenario in &scenarios {
        assert!(
            matches!(*scenario, "local" | "symbolic" | "dependency" | "symbolic-dependency"),
            "unknown Emscripten TLS scenario {scenario:?}"
        );
    }
    for (index, linker) in canonical_linkers().iter().enumerate() {
        for &(partial, main_linker) in &routes {
            for scenario in &scenarios {
                for width in Width::ALL {
                    let name =
                        format!("{index}-wasm{}-partial-{partial}-bald-host-{main_linker}-{scenario}", width.bits());
                    let d = Dynamic::new(&sdk, work.join(&name), linker, partial, main_linker, width);
                    check(&d, scenario);
                    eprintln!("PASS: dynamic pthread TLS {name}");
                }
            }
        }
    }
}
