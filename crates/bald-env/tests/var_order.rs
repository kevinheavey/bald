//! Released variables keep their place in [`Var`]: each variant's
//! discriminant is its position, so one inserted before the end renumbers
//! the variants after it and needs a new major version.

/// Every variable bald-env has released, in declaration order. Append a
/// new variable here and at the end of `vars!`, never between.
const RELEASED: &[&str] = &[
    "BALD_CACHE",
    "BALD_LTO_ADAPTER",
    "BALD_LARGE_PAGES",
    "BALD_THREADS",
    "BALD_INCREMENTAL",
    "BALD_INTERNAL_CTF_MAX_BYTES",
    "BALD_INTERNAL_CTF_MAX_STRINGS",
    "BALD_INTERNAL_CTF_MAX_TYPES",
    "BALD_INTERNAL_CTF_MAX_REFERENCES",
    "BALD_INTERNAL_CTF_MAX_DICTIONARIES",
    "BALD_INTERNAL_REPLACE_SPACING",
    "BALD_INTERNAL_DEFS_TRACE",
    "BALD_INTERNAL_ORDERED_DRAIN",
    "BALD_INTERNAL_VERIFY_UNORDERED",
    "BALD_INTERNAL_EQUIV_EXPLAIN",
    "BALD_INTERNAL_TEST_DEFAULT_INCREMENTAL",
    "BALD_INTERNAL_TEST_INCREMENTAL_CODE_LEVEL",
    "BALD_INTERNAL_TEST_AARCH64_BRANCH_RANGE",
    "BALD_INTERNAL_TEST_PE_REPLACE",
    "BALD_INTERNAL_TEST_COMMIT_CRASH",
    "BALD_INTERNAL_VERIFY_OUTPUT",
    "BALD_INTERNAL_LINK_REQUEST",
    "BALD_INTERNAL_LINK_PROGRAM",
    "BALD_INTERNAL_LINK_RESULT",
    "BALD_INTERNAL_GCC_MAKE_ROUTE",
    "BALD_INTERNAL_EARLY_EXIT_WORKER",
    "PATH",
    "LIB",
    "LINK",
    "_LINK_",
    "LD_LIBRARY_PATH",
    "LD_RUN_PATH",
    "LDEMULATION",
    "SOURCE_DATE_EPOCH",
    "LLD_REPRODUCE",
    "ZERO_AR_DATE",
    "COLLECT_GCC",
    "COLLECT_GCC_OPTIONS",
    "COLLECT_LTO_WRAPPER",
    "COMPILER_PATH",
    "GCC_EXEC_PREFIX",
    "LIBRARY_PATH",
    "GCC_COMPARE_DEBUG",
    "MAKE",
    "GLIBC_TUNABLES",
    "LLVM_OVERRIDE_PRODUCER",
    "XDG_CACHE_HOME",
    "HOME",
    "LOCALAPPDATA",
    "ProgramW6432",
    "ProgramFiles",
    "ProgramFiles(x86)",
    "BALD_LLVM_PLUGIN",
    "BALD_INTERNAL_TEST_MAPPED_COMMIT",
    "BALD_INTERNAL_NO_ONEPASS",
    "BALD_INTERNAL_VERIFY_ONEPASS",
    "CARGO_MAKEFLAGS",
    "MAKEFLAGS",
    "MFLAGS",
    "CARGO_CRATE_NAME",
    "CARGO_BIN_NAME",
    "TERM",
];

#[test]
fn released_variables_keep_their_order() {
    let names: Vec<&str> = bald_env::Var::ALL.iter().map(|var| var.name()).collect();
    assert!(names.len() >= RELEASED.len(), "a released variable was removed: that needs a new major version");
    for (at, (&name, &released)) in names.iter().zip(RELEASED).enumerate() {
        assert_eq!(
            name, released,
            "Var {at} was {released}: add new variables at the end of vars!, not before {released}"
        );
    }
}
