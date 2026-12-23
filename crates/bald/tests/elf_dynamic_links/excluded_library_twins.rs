//! `--exclude-libs` hides what an archive defines, not an object's own
//! definition of the same name, however the two forms combine.

use bald_test_support_host_tools::asm_links::AsmLinks;

/// The assembly that defines or refers to `w` as `form` says.
fn form(form: &str) -> &'static str {
    match form {
        "comdat" => ".section .text.w,\"axG\",@progbits,w,comdat\n.weak w\n.type w, @function\nw: ret\n",
        "linkonce" => ".section .gnu.linkonce.t.w,\"ax\"\n.weak w\n.type w, @function\nw: ret\n",
        "weak" => ".weak w\n.type w, @function\nw: ret\n",
        "strong" => ".globl w\n.type w, @function\nw: ret\n",
        "common" => ".type w, @object\n.comm w, 8, 8\n",
        "undefined" => "call w@PLT\n",
        "hidden" => ".hidden w\ncall w@PLT\n",
        "hidden comdat" => {
            ".section .text.w,\"axG\",@progbits,w,comdat\n.weak w\n.hidden w\n.type w, @function\nw: ret\n"
        }
        _ => unreachable!(),
    }
}

#[test]
fn an_excluded_archive_hides_only_its_own_definitions() {
    const FORMS: [&str; 8] = ["comdat", "linkonce", "weak", "strong", "common", "undefined", "hidden", "hidden comdat"];
    let Some(t) = AsmLinks::ready(&["clang", "ar", "readelf"], true) else { return };
    let build = |side: &str, start: &str| {
        FORMS.map(|name| t.obj(&format!("{side}-{}", name.replace(' ', "-")), &format!("{start}{}", form(name))))
    };
    let objects = build("own", ".text\n.globl f\nf: call g@PLT\n");
    let members = build("member", ".text\n.globl g\ng: ret\n");
    let archives = members.each_ref().map(|member| t.archive(member.trim_end_matches(".o"), &[member]));
    for (own, object) in FORMS.iter().zip(&objects) {
        for (theirs, archive) in FORMS.iter().zip(&archives) {
            // Neither two strong definitions nor two references link.
            let refers = |form: &str| ["undefined", "hidden"].contains(&form);
            if (own, theirs) == (&"strong", &"strong") || refers(own) && refers(theirs) {
                continue;
            }
            for pair in t.pairs() {
                for excluded in [&["--exclude-libs=ALL"][..], &[]] {
                    let args = [&["-shared", object, archive], excluded].concat();
                    t.agree(&pair, &args, |t| {
                        let symbols = t.readelf("--dyn-syms");
                        let mut rows: Vec<Vec<String>> = symbols
                            .lines()
                            .map(|line| line.split_whitespace().map(str::to_owned).collect::<Vec<_>>())
                            .filter(|row| row.len() == 8 && ["f", "g", "w"].contains(&row[7].as_str()))
                            // Type, binding, visibility, whether defined, and name.
                            .map(|row| {
                                let defined = (row[6] != "UND").to_string();
                                vec![row[3].clone(), row[4].clone(), row[5].clone(), defined, row[7].clone()]
                            })
                            .collect();
                        rows.sort();
                        (own, theirs, rows)
                    });
                }
            }
        }
    }
}
