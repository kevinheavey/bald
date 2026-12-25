"""The programs that verify-native-relinks.py edits, as functions of their knobs.

A program's `files(k)` gives its sources for the knob values `k`, so an edit is
a new value for one knob and only files whose text changed are compiled again.
A line of the main file with `STEP name` in a comment calls `name`, which is
where a debugger's `step` must go.
"""
from dataclasses import dataclass, field


@dataclass
class Program:
    name: str
    files: object
    # Each knob's values. The first is the initial one.
    knobs: dict
    # Objects of a shared library that the program loads.
    library: tuple = ()
    # Of `c`, `c++`, `objc`, `swift` and `rust`, the driver that links it.
    language: str = "c"
    options: tuple = ()
    # The file whose STEP lines a debugger stops at.
    stops: str = ""
    # Edits tried first, in this order. Random ones follow.
    first: list = field(default_factory=list)
    # Whether to delete the outputs before each link and hard-link them after it, as Cargo does.
    cargo: bool = False


def pad(count, indent="    ", variable="v"):
    return "".join(f"{indent}{variable} += {i % 7}; {variable} -= {i % 7};\n" for i in range(count))


def c_files(k):
    names = ", ".join(f'"entry{i}"' for i in range(k["table"]))
    ops = ", ".join(("grow", "helper", "twice")[i % 3] for i in range(k["table"]))
    fresh = "".join(f"static int fresh_data{i} = {i + 5};\nint fresh{i}(int x) {{ return x * {i + 2} + fresh_data{i}; }}\n"
                    for i in range(k["fresh"]))
    calls = "".join(f" + fresh{i}(x)" for i in range(k["fresh"]))
    imports = ("0", "(int)strtol(\"17\", 0, 10)", "(int)strtol(\"17\", 0, 10) + (int)floor(x + 2.5)",
               "(int)floor(x + 2.5) + abs(-x) + toupper('a')")[k["imports"]]
    return {
        "app.h": """typedef int (*op)(int);
extern op ops[]; extern const char *names[]; extern const int op_count;
extern int zeroed[]; extern int started;
int grow(int x); int helper(int x); int twice(int x); int next_local(void); int imported(int x);
int zeroed_sum(void); const char *text(void);
""",
        "main.c": f"""#include <stdio.h>
#include <string.h>
#include "app.h"
static int constant = {k["constant"]};
static void report(void) {{
    int total = constant;
    total += grow(3); /* STEP grow */
    total += helper(total); /* STEP helper */
    total += imported(5); /* STEP imported */
    printf("total %d started %d\\n", total, started);
    for (int i = 0; i < op_count; i++) printf("%s=%d ", names[i], ops[i](i));
    printf("\\nsame %d local %d", ops[0] == grow, next_local());
    printf(" %d zeroed %d %s\\n", next_local(), zeroed_sum(), text());
    fflush(stdout);
}}
int main(int argc, char **argv) {{
    char line[64] = {{0}};
    if (argc < 2) {{ report(); return constant & 63; }}
    /* Stay up while the linker writes the next version. */
    while (fgets(line, sizeof line, stdin)) {{ report(); puts("."); fflush(stdout); }}
    return 0;
}}
""",
        "grow.c": f"""#include "app.h"
int grow(int x) {{
    volatile int v = x;
{pad(k["body"])}    return v + {k["body"]};
}}
int twice(int x) {{ return x * 2; }}
""",
        "helper.c": f"""#include "app.h"
{fresh}int helper(int x) {{
    int local = x + 1;
    return local{calls};
}}
""",
        "table.c": f"""#include "app.h"
op ops[] = {{ {ops} }};
const char *names[] = {{ {names} }};
const int op_count = {k["table"]};
""",
        "local.c": f"""#include "app.h"
#ifdef _MSC_VER
#define LOCAL __declspec(thread)
#else
#define LOCAL _Thread_local
#endif
static LOCAL int counter = {k["constant"] + 40};
static LOCAL char room[{k["local"]}];
int next_local(void) {{ room[sizeof room - 1]++; return ++counter + room[sizeof room - 1]; }}
""",
        "data.c": f"""#include "app.h"
#include <stdlib.h>
#include <ctype.h>
#include <math.h>
int zeroed[{k["zeroed"]}];
int started;
#ifdef _MSC_VER
#pragma section(".CRT$XCU", read)
static void begin(void) {{ started += 7; }}
__declspec(allocate(".CRT$XCU")) void (*begin_entry)(void) = begin;
#else
__attribute__((constructor)) static void begin(void) {{ started += 7; }}
#endif
int zeroed_sum(void) {{
    int sum = sizeof zeroed;
    for (unsigned i = 0; i < sizeof zeroed / sizeof *zeroed; i++) sum += zeroed[i];
    return sum;
}}
const char *text(void) {{ return "{'text ' * k["text"]}end"; }}
int imported(int x) {{ return {imports}; }}
""",
    }


C_KNOBS = {"body": [0, 60, 300, 299, 1500, 10], "constant": [1, 2, 30, 31], "table": [3, 4, 40, 7],
           "local": [4, 8, 400, 64], "zeroed": [16, 17, 5000], "text": [1, 2, 50, 7], "fresh": [0, 1, 2, 5],
           "imports": [0, 1, 2, 3]}


def cxx_files(k):
    api = "API " if k.get("library") else ""
    kinds = "".join(f"""struct Kind{i} : Shape {{
    double side = {i + 1};
    double area() const override {{ return side * {i + 3}; }}
    std::string name() const override {{ return "kind{i}"; }}
}};
""" for i in range(k["kinds"]))
    made = "".join(f"    all.push_back(std::make_unique<Kind{i}>());\n" for i in range(k["kinds"]))
    problem = ('std::runtime_error("deep " + std::to_string(x))', "Problem{x}", "x")[k["thrown"]]
    return {
        "app.h": f"""#pragma once
#include <map>
#include <memory>
#include <stdexcept>
#include <string>
#include <vector>
#if defined(_WIN32) && defined(LIBRARY)
#define API __declspec(dllexport)
#elif defined(_WIN32) && defined(APP)
#define API __declspec(dllimport)
#else
#define API
#endif
struct API Shape {{
    virtual ~Shape();
    virtual double area() const = 0;
    virtual std::string name() const;
}};
struct Problem {{ int code; }};
{api}std::vector<std::unique_ptr<Shape>> make_shapes();
{api}int thrower(int x);
{api}int bump();
{api}extern int live;
inline int shared_count() {{ static int n = 100; return ++n; }}
template <class T> T largest(const std::vector<T> &v) {{ T best = v.at(0); for (auto &x : v) if (best < x) best = x; return best; }}
""",
        "main.cc": f"""#include "app.h"
#include <cstdio>
#include <iostream>
#include <thread>
static std::map<std::string, int> words = {{{{"one", 1}}, {{"two", {k["constant"]}}}}};
static int attempt(int x) {{
    try {{
        return thrower(x); /* STEP thrower */
    }} catch (const std::runtime_error &e) {{
        std::cout << "runtime " << e.what() << "\\n";
        return 1;
    }} catch (const Problem &p) {{
        std::cout << "problem " << p.code << "\\n";
        return 2;
    }} catch (...) {{
        std::cout << "other\\n";
        return 3;
    }}
}}
static void report() {{
    std::cout << attempt(1) << attempt(9) << " live " << live << "\\n";
    for (auto &shape : make_shapes()) std::cout << shape->name() << " " << shape->area() << "\\n";
    int seen[2];
    std::thread first([&] {{ seen[0] = bump() + bump(); }});
    first.join();
    std::thread second([&] {{ seen[1] = bump(); }});
    second.join();
    std::cout << "threads " << seen[0] << " " << seen[1] << " " << bump() << "\\n";
    std::cout << words["two"] << largest<int>({{3, 9, words["two"]}}) << largest<std::string>({{"a", "c", "b"}});
    std::cout << " shared " << shared_count() << std::endl;
}}
int main(int argc, char **argv) {{
    std::string line;
    if (argc < 2) {{ report(); return words["two"] & 63; }}
    while (std::getline(std::cin, line)) {{ report(); std::cout << "." << std::endl; }}
    return 0;
}}
""",
        "thrower.cc": f"""#include "app.h"
int live;
struct Guard {{ Guard() {{ live++; }} ~Guard() {{ live -= 3; }} }};
#if defined(_MSC_VER)
__declspec(noinline)
#else
__attribute__((noinline))
#endif
static int inner(int x) {{
    Guard guard;
    volatile int v = x;
{pad(k["body"])}    if (v > 5) throw {problem};
    return v;
}}
int thrower(int x) {{
    int before = x + shared_count() * 0;
    Guard guard;
    try {{
        return inner(before);
    }} catch (const Problem &p) {{
        if (p.code == 4) return 4;
        throw;
    }}
}}
""",
        "shapes.cc": f"""#include "app.h"
Shape::~Shape() {{}}
std::string Shape::name() const {{ return "shape"; }}
struct Plain : Shape {{ double area() const override {{ return {k["constant"]}.5; }} }};
{kinds}std::vector<std::unique_ptr<Shape>> make_shapes() {{
    std::vector<std::unique_ptr<Shape>> all;
    all.push_back(std::make_unique<Plain>());
{made}    return all;
}}
""",
        "local.cc": f"""#include "app.h"
struct Counter {{
    int n = {k["local"]};
    char room[{k["local"]}] = {{}};
    ~Counter() {{ live += n > 1000000; }}
}};
static thread_local Counter counter;
int bump() {{ return ++counter.n + counter.room[0]; }}
""",
    }


CXX_KNOBS = {"body": [0, 80, 400, 399, 1200, 5], "constant": [2, 5, 40], "kinds": [1, 2, 6, 0],
             "thrown": [0, 1, 2], "local": [4, 8, 300]}


def library_files(k):
    return cxx_files({**k, "library": True})


def rust_files(k):
    kinds = "".join(f"""pub struct Kind{i}(pub u32);
impl Noise for Kind{i} {{ fn noise(&self) -> String {{ format!("kind{i} {{}}", self.0 + {i}) }} }}
""" for i in range(k["kinds"]))
    made = "".join(f"    all.push(Box::new(Kind{i}({i})));\n" for i in range(k["kinds"]))
    extra = ("", '    let m: BTreeMap<u32, &str> = [(2, "b"), (1, "a")].into();\n    println!("{m:?}");\n',
             '    println!("{:?}", "3.5".parse::<f64>().map(f64::sqrt));\n')[k["extra"]]
    return {
        "main.rs": f"""mod grow;
mod kinds;
use std::cell::Cell;
#[allow(unused_imports)]
use std::collections::BTreeMap;
use std::io::BufRead;
thread_local!(static COUNT: Cell<u32> = const {{ Cell::new({k["constant"]}) }});
struct Loud(&'static str);
impl Drop for Loud {{ fn drop(&mut self) {{ println!("drop {{}}", self.0); }} }}
#[inline(never)]
fn report() {{
    let mut total = {k["constant"]};
    let grown = grow::grow(3); // STEP grow
    total += grown;
    println!("total {{total}}");
    for kind in kinds::all() {{ println!("{{}}", kind.noise()); }}
    let caught = std::panic::catch_unwind(|| {{ let _loud = Loud("inner"); grow::fails({k["constant"]}) }});
    println!("{{:?}}", caught.map_err(|e| e.downcast_ref::<String>().cloned()));
    let counts: Vec<u32> = (0..3).map(|i| std::thread::spawn(move || COUNT.with(|c| {{ c.set(c.get() + i); c.get() }})).join().unwrap()).collect();
    println!("{{counts:?}} {{}}", COUNT.with(Cell::get));
    println!("{{}}", grow::traced());
{extra}}}
fn main() {{
    std::panic::set_hook(Box::new(|_| ()));
    if std::env::args().len() < 2 {{ report(); std::process::exit({k["constant"]}); }}
    for _ in std::io::stdin().lock().lines() {{ report(); println!("."); }}
}}
""",
        "grow.rs": f"""#![allow(unused_mut)]
#[inline(never)]
pub fn grow(x: i32) -> i32 {{
    let mut v = std::hint::black_box(x);
{pad(k["body"])}    v + {k["body"]}
}}
#[inline(never)]
pub fn fails(x: u32) -> u32 {{
    let _loud = super::Loud("outer");
    if x > 0 {{ panic!("failed {{x}}") }}
    x
}}
#[inline(never)]
pub fn traced() -> bool {{
    let text = std::backtrace::Backtrace::force_capture().to_string();
    let at = |name: &str| text.find(name).unwrap_or(usize::MAX);
    at("grow::traced") < at("report") && at("report") < usize::MAX
}}
""",
        "kinds.rs": f"""pub trait Noise {{ fn noise(&self) -> String; }}
{kinds}pub fn all() -> Vec<Box<dyn Noise>> {{
    #[allow(unused_mut)]
    let mut all: Vec<Box<dyn Noise>> = Vec::new();
{made}    all
}}
""",
    }


RUST_KNOBS = {"body": [0, 60, 400, 401, 5], "constant": [2, 3, 30], "kinds": [1, 3, 2, 0], "extra": [0, 1, 2]}


def objc_files(k):
    methods = "".join(f"- (int)extra{i} {{ return self.legs * {i + 2}; }}\n" for i in range(k["methods"]))
    declared = "".join(f"- (int)extra{i};\n" for i in range(k["methods"]))
    called = "".join(f'    printf("extra %d\\n", [pet extra{i}]);\n' for i in range(k["methods"]))
    return {
        "animal.h": f"""#import <Foundation/Foundation.h>
@protocol Noisy <NSObject> - (NSString *)noise; @end
@interface Animal : NSObject <Noisy>
@property (nonatomic) int legs;
@property (nonatomic, copy) NSString *name;
- (instancetype)initWithName:(NSString *)name;
- (int)grow:(int)x;
{declared}@end
@interface Animal (Loud) - (NSString *)shout; @end
int plain(int x);
""",
        "main.m": f"""#import "animal.h"
static void report(void) {{
    Animal *pet = [[Animal alloc] initWithName:@"rex"];
    int total = {k["constant"]};
    total += [pet grow:3]; /* STEP grow */
    total += plain(total); /* STEP plain */
    printf("%d %s %s\\n", total, pet.noise.UTF8String, [pet shout].UTF8String);
{called}    @try {{
        [pet performSelector:NSSelectorFromString(@"missing")];
    }} @catch (NSException *e) {{
        printf("%s\\n", e.name.UTF8String);
    }} @finally {{
        printf("finally\\n");
    }}
    NSArray *sorted = [@[@{k["constant"]}, @1, @7] sortedArrayUsingComparator:^(id a, id b) {{ return [b compare:a]; }}];
    printf("%s\\n", [sorted componentsJoinedByString:@","].UTF8String);
    fflush(stdout);
}}
int main(int argc, char **argv) {{
    char line[64] = {{0}};
    @autoreleasepool {{
        if (argc < 2) {{ report(); return {k["constant"]}; }}
        while (fgets(line, sizeof line, stdin)) {{ report(); puts("."); fflush(stdout); }}
    }}
    return 0;
}}
""",
        "animal.m": f"""#import "animal.h"
@implementation Animal
- (instancetype)initWithName:(NSString *)name {{
    if ((self = [super init])) {{ _name = [name copy]; _legs = 4; }}
    return self;
}}
- (NSString *)noise {{ return [NSString stringWithFormat:@"%@ {'very ' * k["text"]}loud %d", self.name, self.legs]; }}
- (int)grow:(int)x {{
    volatile int v = x;
{pad(k["body"])}    return v + self.legs;
}}
{methods}@end
""",
        "loud.m": f"""#import "animal.h"
@implementation Animal (Loud)
- (NSString *)shout {{ return [[self noise] uppercaseString]; }}
@end
int plain(int x) {{
    volatile int v = x;
{pad(k["plain"])}    return v + 1;
}}
""",
    }


OBJC_KNOBS = {"plain": [0, 80, 500], "body": [0, 60, 300, 5], "constant": [2, 3, 30], "methods": [0, 1, 3],
              "text": [0, 1, 9]}


def swift_files(k):
    kinds = "".join(f"""struct Kind{i}: Noise {{
    var size = {i + 1}
    func noise() -> String {{ "kind{i} \\(size * {i + 2})" }}
}}
""" for i in range(k["kinds"]))
    made = ", ".join(f"Kind{i}()" for i in range(k["kinds"]))
    return {
        "main.swift": f"""import Foundation
func report() {{
    var total = {k["constant"]}
    total += grow(3) // STEP grow
    print("total \\(total)")
    for kind in allKinds() {{ print(kind.noise()) }}
    do {{ print(try checked({k["constant"]})) }} catch {{ print("caught \\(error)") }}
    let text = NSString(string: "a b c").replacingOccurrences(of: " ", with: "-")
    print(text, Pet(name: "rex").described, [3, 1, 2].sorted(), largest([1, {k["constant"]}, 3]))
    fflush(stdout)
}}
if CommandLine.arguments.count < 2 {{ report(); exit({k["constant"]}) }}
while readLine() != nil {{ report(); print("."); fflush(stdout) }}
""",
        "grow.swift": f"""@inline(never) func grow(_ x: Int) -> Int {{
    var v = x
{pad(k["body"])}    return v + {k["body"]}
}}
enum Trouble: Error {{ case tooLarge(Int) }}
@inline(never) func checked(_ x: Int) throws -> Int {{
    if x > 10 {{ throw Trouble.tooLarge(x) }}
    return x
}}
func largest<T: Comparable>(_ values: [T]) -> T {{ values.max()! }}
""",
        "kinds.swift": f"""protocol Noise {{ func noise() -> String }}
class Pet {{
    let name: String
    init(name: String) {{ self.name = name }}
    var described: String {{ "{'very ' * k["text"]}\\(name)" }}
}}
{kinds}func allKinds() -> [Noise] {{ [{made}] }}
""",
    }


SWIFT_KNOBS = {"body": [0, 60, 400, 5], "constant": [2, 3, 30], "kinds": [1, 3, 0], "text": [0, 1, 9]}

GROW = [("body", 1), ("constant", 1), ("body", 2), ("body", 3)]
PROGRAMS = [
    Program("c", c_files, C_KNOBS, stops="main.c", first=[*GROW, ("fresh", 1), ("imports", 1), ("local", 1)]),
    Program("cxx", cxx_files, CXX_KNOBS, language="c++", stops="main.cc", first=[*GROW, ("thrown", 1), ("kinds", 1)]),
    Program("library", library_files, CXX_KNOBS, library=("thrower.cc", "shapes.cc", "local.cc"), language="c++",
            stops="main.cc", first=[*GROW, ("kinds", 1), ("thrown", 1)]),
    Program("rust", rust_files, RUST_KNOBS, language="rust", stops="main.rs", first=[*GROW, ("kinds", 1)]),
    # As Cargo builds it: the outputs are deleted before each link, and get a second name after it.
    Program("cargo", rust_files, RUST_KNOBS, language="rust", stops="main.rs", first=[*GROW, ("kinds", 1)], cargo=True),
    Program("objc", objc_files, OBJC_KNOBS, language="objc", stops="main.m",
            first=[("plain", 1), ("body", 1), ("constant", 1), ("plain", 2), ("text", 1), ("methods", 1)]),
    Program("swift", swift_files, SWIFT_KNOBS, language="swift", stops="main.swift", first=[*GROW, ("kinds", 1)]),
]
