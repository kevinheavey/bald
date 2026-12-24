//! `VER_FLG_WEAK` on a needed version, which lets the loader go on without
//! it, holds only while every reference to the version is weak. LLD sets it;
//! GNU ld never does here.

use bald_test_support_host_tools::asm_links::AsmLinks;

/// The flags of each needed version, by name.
fn needs(t: &AsmLinks) -> Vec<(String, String)> {
    let text = t.readelf("-VW");
    let rows = text.lines().filter_map(|line| {
        let (name, rest) = line.split_once("Name: ")?.1.split_once("  Flags: ")?;
        Some((name.to_owned(), rest.split_once("  Version:")?.0.trim().to_owned()))
    });
    let mut rows: Vec<_> = rows.collect();
    rows.sort();
    rows
}

#[test]
fn a_strong_reference_makes_its_version_required_in_any_order() {
    let Some(t) = AsmLinks::ready(&["clang", "readelf"], true) else { return };
    let names = ["a", "b", "c"];
    t.write("lib.map", "V1 { global: a; b; c; }; V2 { global: other; };");
    let library = t.obj(
        "lib",
        ".text\n.globl a, b, c, other\n.type a, @function\n.type b, @function\n.type c, @function\n\
         .type other, @function\na:\nb:\nc:\nother: ret\n",
    );
    let [[gnu, _], _] = t.pairs();
    t.link_to_ok(&gnu, "lib.so", &["-shared", "-soname=lib.so", "--version-script=lib.map", &library], false);
    // Each name weak or strong, all in one object or one object each.
    for strong in 0..8 {
        for split in [false, true] {
            let refer = |at: usize| {
                let binding = if strong >> at & 1 == 1 { "globl" } else { "weak" };
                format!(".text\n.{binding} {name}\ncall {name}@PLT\n", name = names[at])
            };
            let tail = ".weak other\ncall other@PLT\n";
            let objects: Vec<String> = if split {
                (0..3).map(|at| t.obj(names[at], &(refer(at) + tail))).collect()
            } else {
                vec![t.obj("all", &((0..3).map(refer).collect::<String>() + tail))]
            };
            let objects: Vec<&str> = objects.iter().map(String::as_str).collect();
            for order in [false, true] {
                let mut inputs = objects.clone();
                if order {
                    inputs.reverse();
                }
                let args = [&["entry.o"], &inputs[..], &["lib.so"]].concat();
                for pair in t.pairs() {
                    t.agree(&pair, &args, needs);
                    let flags = needs(&t);
                    assert_eq!(flags.len(), 2, "{flags:?}");
                    let lld = pair[1].ends_with("ld.lld");
                    assert_eq!(
                        flags[0].1 == "WEAK",
                        lld && strong == 0,
                        "{strong:03b} {split} {order} {pair:?}: {flags:?}"
                    );
                }
            }
        }
    }
}
