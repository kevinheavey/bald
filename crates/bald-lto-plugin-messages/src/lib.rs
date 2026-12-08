//! What Bald makes of an LTO plugin's diagnostics before reporting them.
#![forbid(unsafe_code)]

/// `text` as Bald reports it, or `None` for a message that is not worth
/// reporting.
pub fn explain(text: String) -> Option<String> {
    if text.contains("Linking two modules of different target triples") && arm_variants(&text) {
        // Arm and Thumb code of different architecture versions links fine;
        // LLVM's IR mover warns because the triples' subarchitectures differ
        // (LLD #137219: an error under --fatal-warnings).
        return None;
    }
    if text.contains("'ProfileSummary': IDs have conflicting values") {
        // LLD #148805: the module-flag wording reads like an internal error.
        return Some(format!(
            "{text}\nnote: the modules were compiled with different profile data (-fprofile-use); \
             rebuild them with the same profile"
        ));
    }
    Some(text)
}

/// Whether the two triples the IR mover quotes (`'a.o' is 'T1' whereas
/// 'b.o' is 'T2'`) are Arm or Thumb variants of one target, with the same
/// byte order, vendor, OS and environment.
fn arm_variants(text: &str) -> bool {
    let quoted: Vec<&str> = text.split('\'').skip(1).step_by(2).collect();
    let [_, first, _, second] = quoted[..] else {
        return false;
    };
    match (arm_target(first), arm_target(second)) {
        (Some(first), Some(second)) => first == second,
        _ => false,
    }
}

/// The byte order and the rest of an Arm or Thumb triple, after its
/// architecture: `thumbv7-unknown-linux-android26` gives
/// `(false, "unknown-linux-android26")`.
fn arm_target(triple: &str) -> Option<(bool, &str)> {
    let (arch, rest) = triple.split_once('-')?;
    let version = arch.strip_prefix("arm").or_else(|| arch.strip_prefix("thumb"))?;
    Some((version.contains("eb"), rest))
}

#[cfg(test)]
mod tests {
    use super::explain;

    #[test]
    fn arm_and_thumb_versions_of_one_target_are_not_reported() {
        let text = "LLVM gold plugin: Linking two modules of different target triples: 'test.o' is \
                    'thumbv7-unknown-linux-android26' whereas 'ld-temp.o' is 'armv8.2a-unknown-linux-android26'\n";
        assert_eq!(explain(text.to_owned()), None);
    }

    #[test]
    fn other_triple_mismatches_are_reported() {
        for (first, second) in [
            ("thumbv7-unknown-linux-android26", "armv8.2a-unknown-linux-gnueabi"),
            ("armebv7-unknown-linux-gnueabi", "armv7-unknown-linux-gnueabi"),
            ("x86_64-unknown-linux-gnu", "armv7-unknown-linux-gnueabi"),
        ] {
            let text = format!(
                "Linking two modules of different target triples: 'a.o' is '{first}' whereas 'b.o' is '{second}'"
            );
            assert_eq!(explain(text.clone()), Some(text));
        }
    }

    #[test]
    fn profile_summary_conflicts_name_the_profile_data() {
        let text = "LLVM gold plugin: Function Import: link error: linking module flags 'ProfileSummary': IDs have \
                    conflicting values in 'b.o' and 'a.o'";
        let explained = explain(text.to_owned()).unwrap();
        assert!(explained.starts_with(text) && explained.contains("different profile data"), "{explained}");
    }
}
