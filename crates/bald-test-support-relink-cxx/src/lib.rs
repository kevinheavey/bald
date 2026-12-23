//! C++ and loader-visible constructs for the relink fuzzer's generated
//! programs, which are otherwise plain C: exceptions with handlers and
//! cleanups, weak typeinfo, vtables and inline functions that several units
//! define, initializers, guarded statics, jump tables, string tables and
//! tables of addresses, and Objective-C classes.
//!
//! What a function has follows from its base constant, which edits change,
//! so constructs come, go and move between sections as a history goes on.
//! Every construct but the Objective-C classes changes what the program
//! prints. Units are C++ inside `extern "C"`, Objective-C++ if they hold an
//! `@interface`.

/// What the constructs depend on of a generated function.
#[derive(Clone, Copy)]
pub struct Host<'a> {
    /// The unit's number: copies of a weak function are told apart by it.
    pub unit: u32,
    pub name: &'a str,
    pub base: u32,
    pub ops: usize,
}

/// The start of the hub and of every unit: what the constructs write to,
/// one variable in the whole program however many images it is made of.
pub const PRELUDE: &str = "extern volatile unsigned fuzz_sink;\n\
    __attribute__((weak)) volatile unsigned fuzz_sink = 1;\n";

impl Host<'_> {
    fn kind(&self) -> u32 {
        self.base % 9
    }

    /// Definitions that go before the function.
    pub fn definitions(&self) -> String {
        let Host { unit, name, base, ops } = *self;
        let own = format!("{unit}_{name}");
        let noinline = "__attribute__((noinline))";
        // Shared by all units that define it: weak, and the same everywhere.
        let shared = base / 9 % 3;
        match self.kind() {
            0 => format!(
                "static {noinline} void fuzz_throw_{own}(unsigned a) {{ if (a & 1u) throw (int)(a & 0xffu); fuzz_sink += {base}u; }}\n\
                 static {noinline} unsigned fuzz_catch_{own}(unsigned a) {{\n\
                 \x20 try {{ fuzz_throw_{own}(a); }} catch (int e) {{ return (unsigned)e + {base}u; }}\n  return {base}u;\n}}\n"
            ),
            // A class of its own, thrown through a frame with a cleanup.
            1 => format!(
                "#ifndef FUZZ_E{shared}\n#define FUZZ_E{shared}\nstruct FuzzE{shared} {{ unsigned v; }};\n#endif\n\
                 struct FuzzC_{own} {{ unsigned v; ~FuzzC_{own}() {{ fuzz_sink = fuzz_sink * 3u + v; }} }};\n\
                 static {noinline} void fuzz_throw_{own}(unsigned a) {{ if (a & 1u) throw FuzzE{shared}{{a}}; fuzz_sink += a; }}\n\
                 static {noinline} void fuzz_pass_{own}(unsigned a) {{ FuzzC_{own} c{{a ^ {base}u}}; fuzz_throw_{own}(a); }}\n\
                 static {noinline} unsigned fuzz_catch_{own}(unsigned a) {{\n\
                 \x20 try {{ fuzz_pass_{own}(a); }} catch (const FuzzE{shared} &e) {{ return e.v; }}\n  return {base}u;\n}}\n"
            ),
            // Not commutative, so a wrong order shows.
            2 => format!(
                "__attribute__((constructor)) static void fuzz_init_{own}(void) {{ fuzz_sink = fuzz_sink * 31u + {base}u; }}\n"
            ),
            3 => {
                let words: Vec<String> = (0..=ops % 4).map(|i| format!("\"{}\"", word(base + i as u32))).collect();
                format!("static const char *const fuzz_words_{own}[] = {{ {}, \"shared\" }};\n", words.join(", "))
            }
            5 => format!(
                "extern unsigned (*const fuzz_table_{own}[])(unsigned, int);\n\
                 unsigned (*const fuzz_table_{own}[])(unsigned, int) = {{ {} }};\n",
                vec![name; ops % 3 + 1].join(", ")
            ),
            6 => format!(
                "#ifndef FUZZ_V{shared}\n#define FUZZ_V{shared}\n\
                 struct FuzzV{shared} {{ unsigned v; virtual unsigned get(unsigned x) {{ return x * {}u + v; }} }};\n#endif\n\
                 struct FuzzD_{own} : FuzzV{shared} {{ unsigned get(unsigned x) override {{ return x ^ {base}u; }} }};\n\
                 static {noinline} unsigned fuzz_call_{own}(FuzzV{shared} *p, unsigned a) {{ return p->get(a); }}\n",
                shared + 3
            ),
            7 => format!(
                "#ifndef FUZZ_I{shared}\n#define FUZZ_I{shared}\n\
                 inline {noinline} unsigned fuzz_inline_{shared}(unsigned x) {{\n\
                 \x20 static unsigned count = fuzz_sink + {shared}u;\n  count += x;\n  return count;\n}}\n#endif\n"
            ),
            // The linker's own stub for a selector, shared or not.
            8 if ops % 2 == 1 => format!(
                "unsigned fuzz_send_{own}(void *, void *, unsigned) __asm__(\"_objc_msgSend${}\");\n",
                if base % 2 == 0 { "fuzz:".to_owned() } else { format!("own_{own}") }
            ),
            8 => format!(
                "__attribute__((objc_root_class)) @interface FuzzO_{own}\n\
                 + (unsigned)fuzz:(unsigned)x;\n- (unsigned)own_{own};\n@end\n\
                 @implementation FuzzO_{own}\n\
                 + (unsigned)fuzz:(unsigned)x {{ return x + {base}u; }}\n- (unsigned)own_{own} {{ return {ops}u; }}\n@end\n"
            ),
            _ => String::new(),
        }
    }

    /// Statements inside the function, on its accumulator `a`.
    pub fn statements(&self) -> String {
        let Host { unit, name, base, ops } = *self;
        let own = format!("{unit}_{name}");
        let shared = base / 9 % 3;
        match self.kind() {
            0 | 1 => format!("  a += fuzz_catch_{own}(a);\n"),
            3 => format!(
                "  for (const char *volatile p = fuzz_words_{own}[a % {}u]; *p; p = p + 1) a = a * 31u + (unsigned char)*p;\n",
                ops % 4 + 2
            ),
            // Each case another kind of statement: a table of jumps, not
            // one of values.
            4 => format!(
                "  switch (a & 7u) {{\n  case 0: a += {base}u; break;\n  case 1: a ^= {base}u; break;\n  \
                 case 2: a = a * {}u; break;\n  case 3: a -= x; break;\n  case 4: a = (a << 3) | (a >> 29); break;\n  \
                 case 5: a += x * 3u; break;\n  case 6: a = ~a; break;\n  default: fuzz_sink += {base}u; break;\n  }}\n",
                base | 1
            ),
            6 => format!(
                "  {{ FuzzD_{own} d; d.v = x; FuzzV{shared} b; b.v = a; a += fuzz_call_{own}(a & 1u ? &d : &b, a); }}\n"
            ),
            7 => format!("  a += fuzz_inline_{shared}(a);\n"),
            // Never sent, so that a program runs without the runtime.
            8 if ops % 2 == 1 => format!("  if (!fuzz_sink) {{ fuzz_sink = 1u; a += fuzz_send_{own}(0, 0, a); }}\n"),
            8 => format!("  if (!fuzz_sink) {{ fuzz_sink = 1u; a += [FuzzO_{own} fuzz:a]; }}\n"),
            _ => String::new(),
        }
    }

    /// The hub's declaration of what only it reads.
    pub fn hub_declarations(&self) -> String {
        if self.kind() != 5 {
            return String::new();
        }
        format!("extern unsigned (*const fuzz_table_{}_{}[])(unsigned, int);\n", self.unit, self.name)
    }

    /// The hub's check of it, on its hash `h`.
    pub fn hub_checks(&self) -> String {
        if self.kind() != 5 {
            return String::new();
        }
        let table = format!("fuzz_table_{}_{}", self.unit, self.name);
        format!("  h = h * 31u + {table}[{}](h, 0) + ({table}[0] == {});\n", self.ops % 3, self.name)
    }
}

/// Text that functions with near base constants share, whole or as a tail.
fn word(base: u32) -> String {
    format!("{}w{}", if base.is_multiple_of(2) { "even " } else { "" }, base % 16)
}

/// An array of `length` addresses of the global `name`, in constant data
/// that the loader fills in.
pub fn addresses(name: &str, length: usize) -> String {
    let table = format!("extern const void *const fuzz_at_{name}[{length}]");
    let each = |i: usize| format!("&{name}[{}]", i % length);
    let values: Vec<String> = (0..length).map(each).collect();
    format!("{table};\n{} = {{ {} }};\n", table.trim_start_matches("extern "), values.join(", "))
}

#[cfg(test)]
mod tests {
    use super::Host;

    #[test]
    fn every_kind_has_something_of_its_own() {
        for base in 0..9 {
            let host = Host { unit: 3, name: "f", base, ops: 2 };
            assert!(!(host.definitions() + &host.statements()).is_empty(), "{base}");
            assert_eq!(host.hub_declarations().is_empty(), host.hub_checks().is_empty());
        }
    }
}
