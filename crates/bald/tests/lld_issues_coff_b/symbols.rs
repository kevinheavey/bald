//! Export and alternate-name resolution.

use crate::{available, console, entry_and_helper, lld_link, ok, s, with, x64};
use bald_test_support_pe::pe::{P, readobj};

/// LLD #57386: `/export:public_data` for a C++ global (`?public_data@@3HA`) fails as an undefined
/// symbol, though the same undecorated lookup works for C++ functions; link.exe exports the data
/// symbol as `public_data`.
#[test]
#[ignore = "Bald has this bug (LLD #57386): /export:<name> does not find a C++-decorated data symbol"]
fn lld_57386_export_undecorated_cxx_data() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let object = t.cc("t.cpp", "int public_data;\nint publicFunc() { return public_data; }\n");
    ok(&lld_link(
        &t,
        &[s(&object), "/dll", "/noentry", "/nodefaultlib", "/out:t.dll", "/export:publicFunc", "/export:public_data"],
    ));
    let exports = readobj(&["--coff-exports"], &t.path("t.dll"));
    assert!(exports.contains("Name: public_data"), "{exports}");
}

/// LLD #62971: `/export:__udivti3=__udivti3` for a symbol defined only in a static library on the
/// command line is reported undefined; link.exe loads the member and exports it.
#[test]
fn lld_62971_export_resolves_from_static_library() {
    if !available(&["llvm-lib"]) {
        return;
    }
    let t = P::new();
    let (_, helper) = entry_and_helper(&t);
    let builtin = x64(&t, "udivti3", ".text\n.globl __udivti3\n__udivti3: ret\n");
    let library = t.llvm_lib("rt.lib", &[&builtin]);
    ok(&lld_link(
        &t,
        &[s(&helper), s(&library), "/dll", "/noentry", "/nodefaultlib", "/out:u.dll", "/export:__udivti3=__udivti3"],
    ));
    let exports = readobj(&["--coff-exports"], &t.path("u.dll"));
    assert!(exports.contains("Name: __udivti3"), "{exports}");
}

/// LLD #159669: `/alternatename:x=y` together with `/alternatename:y=helper` (an alternate name
/// whose target is itself an alternate name) leaves `x` undefined; link.exe and LLD <= 20
/// follow the chain.
#[test]
#[ignore = "Bald has this bug (LLD #159669): chained /alternatename directives are not followed"]
fn lld_159669_chained_alternate_names_resolve() {
    if !available(&[]) {
        return;
    }
    let t = P::new();
    let (_, helper) = entry_and_helper(&t);
    let object = x64(
        &t,
        "alt",
        ".section .drectve,\"yn\"\n.ascii \" /alternatename:x=y /alternatename:y=helper\"\n\
         .text\n.globl entry\nentry: call x\nret\n",
    );
    let flags = console("alt.exe");
    ok(&lld_link(&t, &with(&flags, &[s(&object), s(&helper)])));
}
