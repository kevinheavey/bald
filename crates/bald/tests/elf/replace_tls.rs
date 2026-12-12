//! Sources for the native and cross-target shared TLS replacement tests.

pub const MAIN: &str = "#include <stdio.h>\n#include <dlfcn.h>\n\
 int main(void) {\n\
   void *library = dlopen(\"libuse.so\", RTLD_NOW);\n\
   if (!library) return 1;\n\
   int (*first)(int) = dlsym(library, \"first\");\n\
   int (*second)(int) = dlsym(library, \"second\");\n\
   int (*third)(int) = dlsym(library, \"third\");\n\
   if (!first || !second || !third) return 2;\n\
   int a = first(1), b = second(2), c = first(3), d = third(4);\n\
   if (dlclose(library)) return 3;\n\
   printf(\"%d %d %d %d\\n\", a, b, c, d); return 0;\n}\n";

const HIDDEN: &str = "__attribute__((visibility(\"hidden\")))";
// The object that has the thread-locals: its data stays where it is
// while it is of the same shape; of another, every thread's block is
// laid out again, and the loader told where each variable is. (It reads
// the one another object reads by its offset as that object does: a GNU
// link makes every access to such a variable one by its offset, which
// no patch does.)
pub fn value(counter: i32, add: i32, more: &str) -> String {
    format!(
        "{more}__thread int counter = {counter};\n__thread int spare = 9000;\n{HIDDEN} __thread int quiet = 70;\n\
         __thread int early __attribute__((tls_model(\"initial-exec\"))) = 3000;\n\
         int own(void) {{ return counter + quiet + early + spare + {add}; }}\n"
    )
}

// Each of the first's calls counts: the variable is the thread's.
pub fn first(add: i32, reads: &str) -> String {
    format!(
        "extern __thread int counter, spare;\nextern {HIDDEN} __thread int quiet;\n\
         int first(int x) {{ return x + {add} + {reads}; }}\n"
    )
}

pub fn second(add: i32) -> String {
    format!(
        "extern __thread int early __attribute__((tls_model(\"initial-exec\")));\n\
         int second(int x) {{ return x + {add} + early; }}\n"
    )
}

// Optimized, a compiler reads the hidden one from the library's own
// block: through the library's module, at an offset the code holds.
pub fn third(add: i32) -> String {
    format!("extern {HIDDEN} __thread int quiet;\nint third(int x) {{ return x + {add} + quiet; }}\n")
}

/// Native links distinguish structural replacement from edits that may also
/// patch in place. Cross-target links check whether either kind was used.
pub fn edits() -> [(&'static str, String, &'static str, &'static str); 16] {
    let extra = "static __thread int extra = 4;\nint reads_extra(void) { return extra++; }\n\
                 static __thread int direct __attribute__((tls_model(\"initial-exec\"))) = 1;\n\
                 int reads_direct(void) { return direct; }\n";
    [
        // The same accesses, twice over, and the other object's.
        ("first.c", first(100, "counter++ + quiet"), "replace", "671 3022 674 79\n"),
        ("second.c", second(200), "replace", "671 3202 674 79\n"),
        ("third.c", third(50), "replace", "671 3202 674 124\n"),
        ("first.c", first(1000, "quiet + counter++"), "replace", "1571 3202 1574 124\n"),
        // One more thread-local, read through the pair another object's
        // access had the link make.
        ("first.c", first(10, "counter++ + quiet + spare"), "replace", "9581 3202 9584 124\n"),
        ("first.c", first(20, "counter++ + quiet + spare"), "replace", "9591 3202 9594 124\n"),
        // And one fewer.
        ("first.c", first(30, "counter++ + spare"), "full", "9531 3202 9534 124\n"),
        // The code of the object that has them, and what one starts as.
        ("value.c", value(500, 7, ""), "replace", "9531 3202 9534 124\n"),
        ("value.c", value(600, 7, ""), "patched", "9631 3202 9634 124\n"),
        // Another thread-local, before the others, moves each of them in
        // every thread's block; so does one that grows, and one that goes.
        ("value.c", value(600, 7, "__thread int more = 4;\n"), "replace", "9631 3202 9634 124\n"),
        ("value.c", value(600, 8, "__thread long more[3] = {4};\n"), "replace", "9631 3202 9634 124\n"),
        ("value.c", value(700, 8, "__thread long more[3] = {4};\n"), "patched", "9731 3202 9734 124\n"),
        ("value.c", value(700, 9, ""), "replace", "9731 3202 9734 124\n"),
        // Thread-locals only the object names, read through slots the link
        // made none for: the patch makes them, and drops them with their readers.
        ("value.c", value(700, 9, extra), "replace", "9731 3202 9734 124\n"),
        ("value.c", value(700, 10, extra), "patched", "9731 3202 9734 124\n"),
        ("value.c", value(700, 11, ""), "replace", "9731 3202 9734 124\n"),
    ]
}
