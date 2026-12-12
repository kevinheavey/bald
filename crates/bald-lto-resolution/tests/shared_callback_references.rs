mod support;
use support::{claimed_file, symbol};

use bald_lto_abi::{LDPK_DEF, LDPR_PREVAILING_DEF, LDPR_PREVAILING_DEF_IRONLY, PluginSym};
use bald_lto_resolution::{ClaimedFile, NativeSymbols, ResolutionOptions, build_resolutions};
#[test]
fn explicit_shared_references_preserve_only_exportable_ir() {
    let mut count = 0;
    for shared_at in [0, 2] {
        for lld in [false, true] {
            for visibility in [0, 1, 2, 3] {
                for excluded in [false, true] {
                    for local in [false, true] {
                        for root in [0, 1, 2] {
                            let claimed = [ClaimedFile {
                                excluded,
                                ..claimed_file(
                                    0,
                                    "m.o",
                                    bald_lto_comdat::Place::at(1),
                                    vec![PluginSym { visibility, ..symbol("cb", LDPK_DEF) }],
                                )
                            }];
                            let mut native = NativeSymbols::default();
                            if root == 1 {
                                native.shared_references.insert(b"cb", shared_at);
                            } else if root == 2 {
                                native.references.insert(b"cb");
                            }
                            let script = local.then(|| {
                                bald_version_script::VersionScript::parse("{global:main;local:cb;};").unwrap()
                            });
                            let options =
                                ResolutionOptions { lld, version_script: script.as_ref(), ..support::options() };
                            let answer = build_resolutions(&claimed, &native, options).unwrap();
                            let expected = if root == 2
                                || (root == 1
                                    && shared_at > 1
                                    && !lld
                                    && !excluded
                                    && !local
                                    && matches!(visibility, 0 | 3))
                            {
                                LDPR_PREVAILING_DEF
                            } else {
                                LDPR_PREVAILING_DEF_IRONLY
                            };
                            assert_eq!(
                                answer.values[0].1,
                                [expected],
                                "shared_at={shared_at} lld={lld} visibility={visibility} excluded={excluded} local={local} root={root}"
                            );
                            count += 1;
                        }
                    }
                }
            }
        }
    }
    println!("{count} preservation/exportability/native/LLD controls passed");
}
