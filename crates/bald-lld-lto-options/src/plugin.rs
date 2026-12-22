//! LLVMgold options whose spelling changed between LLVM releases.
use anyhow::{Result, bail};
use bald_dynamic_library::library::DynamicLibrary;
use std::borrow::Cow;
use std::ffi::c_uint;

/// Adapt basic-block address maps to the loaded LLVM runtime. LLVM 20 moved
/// the feature from `-basic-block-sections=labels` to its own boolean flag.
/// Ordinary LTO options borrow their original slice without probing the loader.
/// Any exported `LLVMGetVersion` must have the LLVM C API's signature.
pub fn prepare<'a>(library: Option<&DynamicLibrary>, options: &'a [String]) -> Result<Cow<'a, [String]>> {
    let selection = Selection::read(options)?;
    if selection.sections != Some("labels") && selection.map.is_none() && selection.unified.is_none() {
        return Ok(Cow::Borrowed(options));
    }
    let Some(major) = library.and_then(major) else {
        bail!(
            "{} require an identifiable LLVM gold plugin through LLVMGetVersion or the LLVM 14/15 \
             shared ABI; cannot safely choose this plugin's spelling",
            if selection.unified.is_some() { "unified LTO modes" } else { "basic-block address maps" }
        );
    };
    selection.adapt(options, major)
}

fn major(library: &DynamicLibrary) -> Option<c_uint> {
    type Version = unsafe extern "C" fn(*mut c_uint, *mut c_uint, *mut c_uint);
    let Some(version) = bald_dynamic_library::optional_symbol!(library, c"LLVMGetVersion", Version) else {
        return legacy_major(library);
    };
    let (mut major, mut minor, mut patch) = (0, 0, 0);
    // SAFETY: this name has the stable llvm-c/Core.h C API signature.
    unsafe { version(&mut major, &mut minor, &mut patch) };
    (major != 0).then_some(major)
}

/// LLVMGetVersion first appeared in LLVM 16. Older shared LLVM runtimes
/// identify their ABI through GNU symbol versioning instead.
fn legacy_major(library: &DynamicLibrary) -> Option<c_uint> {
    let versions = [c"BALD_UNKNOWN_LLVM_VERSION", c"LLVM_15", c"LLVM_14"];
    match library.has_versions(c"LLVMGetGlobalContext", versions)? {
        // glibc also returns unversioned symbols for arbitrary version strings.
        // Reject that case: a custom static runtime says nothing about its age.
        [true, ..] => None,
        [_, true, _] => Some(15),
        [_, _, true] => Some(14),
        _ => None,
    }
}

#[derive(Default)]
struct Selection<'a> {
    sections: Option<&'a str>,
    map: Option<bool>,
    unified: Option<bald_lto_control::LtoMode>,
}

fn backend_name(option: &str) -> &str {
    option.strip_prefix("--").or_else(|| option.strip_prefix('-')).unwrap_or("")
}

impl<'a> Selection<'a> {
    fn read(options: &'a [String]) -> Result<Self> {
        let mut selection = Self::default();
        let mut options = options.iter();
        while let Some(option) = options.next() {
            if let Some(bald_lto_control::Control::UnifiedLto(mode)) = bald_lto_control::Control::parse(option) {
                selection.unified = Some(mode);
                continue;
            }
            let option = backend_name(option);
            if let Some(value) = option.strip_prefix("basic-block-sections=") {
                selection.sections = Some(value);
            } else if option == "basic-block-sections" {
                selection.sections = options.next().map(String::as_str);
            } else if option == "basic-block-address-map" {
                selection.map = Some(true);
            } else if let Some(value) = option.strip_prefix("basic-block-address-map=") {
                selection.map = Some(match value {
                    "true" | "1" => true,
                    "false" | "0" => false,
                    _ => bail!("invalid boolean value '{value}' for -basic-block-address-map"),
                });
            }
        }
        Ok(selection)
    }

    fn adapt(&self, options: &'a [String], major: c_uint) -> Result<Cow<'a, [String]>> {
        if self.unified.is_some() && major < 20 {
            bail!(
                "--lto requires LLVM 20 or newer's gold plugin; selected LLVM {major}: \
                   install a newer plugin or pass -plugin <LLVMgold.so>"
            );
        }
        if major <= 19 && self.map.is_none() {
            return Ok(Cow::Borrowed(options));
        }
        let labels = self.sections == Some("labels");
        let emit_map = labels || self.map == Some(true);
        let sections = self.sections.filter(|_| !labels);
        if major <= 18 && emit_map && sections.is_some_and(|value| value != "none") {
            bail!(
                "LLVM {major}'s gold plugin cannot combine basic-block address maps with \
                 basic-block sections; use an LLVM 19 or newer gold plugin"
            );
        }
        let mut adapted = Vec::with_capacity(options.len() + 1);
        let mut options = options.iter();
        while let Some(option) = options.next() {
            let name = backend_name(option);
            if self.unified.is_some()
                && (matches!(bald_lto_control::Control::parse(option), Some(bald_lto_control::Control::UnifiedLto(_)))
                    || matches!(option.as_str(), "unifiedlto" | "thinlto"))
            {
                continue;
            }
            if name == "basic-block-sections" {
                options.next();
            } else if name != "basic-block-address-map"
                && !name.starts_with("basic-block-sections=")
                && !name.starts_with("basic-block-address-map=")
            {
                adapted.push(option.clone());
            }
        }
        if major <= 18 && emit_map {
            adapted.push("-basic-block-sections=labels".into());
        } else {
            if let Some(sections) = sections {
                adapted.push(format!("-basic-block-sections={sections}"));
            }
            if emit_map {
                adapted.push("-basic-block-address-map".into());
            }
        }
        if let Some(mode) = self.unified {
            adapted.push("unifiedlto".into());
            if mode == bald_lto_control::LtoMode::Thin {
                adapted.push("thinlto".into());
            }
        }
        Ok(Cow::Owned(adapted))
    }
}

#[cfg(test)]
mod tests {
    use super::Selection;
    use std::borrow::Cow;

    fn map(major: u32, options: &[&str]) -> Vec<String> {
        let options: Vec<_> = options.iter().map(|value| (*value).to_owned()).collect();
        Selection::read(&options).unwrap().adapt(&options, major).unwrap().into_owned()
    }

    #[test]
    fn unified_mode_uses_final_choice_and_preserves_other_options() {
        assert_eq!(
            map(20, &["jobs=2", "bald-unified-lto=full", "bald-unified-lto=thin"]),
            ["jobs=2", "unifiedlto", "thinlto"]
        );
        assert_eq!(map(23, &["bald-unified-lto=thin", "bald-unified-lto=full"]), ["unifiedlto"]);
        assert_eq!(
            map(23, &["bald-unified-lto=full", "-basic-block-sections=labels"]),
            ["-basic-block-address-map", "unifiedlto"]
        );
        let options = ["bald-unified-lto=full".into()];
        assert!(Selection::read(&options).unwrap().adapt(&options, 19).is_err());
    }

    #[test]
    fn both_spellings_enable_maps_on_old_and_new_plugins() {
        for options in [
            vec!["-basic-block-sections=labels"],
            vec!["--basic-block-sections=labels"],
            vec!["-basic-block-sections", "labels"],
            vec!["--basic-block-sections", "labels"],
            vec!["-basic-block-address-map"],
        ] {
            for major in [20, 23] {
                assert_eq!(map(major, &options), ["-basic-block-address-map"]);
            }
        }
        for major in [15, 18] {
            assert_eq!(map(major, &["-basic-block-address-map"]), ["-basic-block-sections=labels"]);
        }
    }

    #[test]
    fn final_scalar_and_independent_boolean_keep_their_meanings() {
        assert_eq!(
            map(23, &["-basic-block-sections=all", "-basic-block-sections=labels"]),
            ["-basic-block-address-map"]
        );
        for major in [18, 19, 23] {
            let expected = if major == 18 {
                vec!["-basic-block-sections=labels"]
            } else {
                vec!["-basic-block-sections=none", "-basic-block-address-map"]
            };
            assert_eq!(map(major, &["-basic-block-address-map", "-basic-block-sections=none"]), expected);
            assert!(map(major, &["-basic-block-address-map", "-basic-block-address-map=false"]).is_empty());
            assert_eq!(
                map(major, &["-basic-block-address-map=false", "-basic-block-sections=labels"]),
                [if major == 18 { "-basic-block-sections=labels" } else { "-basic-block-address-map" }]
            );
        }
        for major in [19, 20, 23] {
            assert_eq!(
                map(major, &["-basic-block-address-map", "-basic-block-sections=all"]),
                ["-basic-block-sections=all", "-basic-block-address-map"]
            );
        }
    }

    #[test]
    fn ordinary_or_overridden_labels_do_not_query_the_plugin() {
        for options in [
            vec![],
            vec!["-basic-block-sections=all", "-basic-block-sections=labels.txt"],
            vec!["-basic-block-sections=labels", "-basic-block-sections=none"],
        ] {
            let options: Vec<_> = options.into_iter().map(str::to_owned).collect();
            assert!(matches!(super::prepare(None, &options).unwrap(), Cow::Borrowed(_)));
        }
    }

    #[test]
    fn old_plugins_reject_unrepresentable_independent_features() {
        let options = ["-basic-block-address-map".into(), "-basic-block-sections=all".into()];
        assert!(Selection::read(&options).unwrap().adapt(&options, 18).is_err());
        assert!(Selection::read(&["-basic-block-address-map=maybe".into()]).is_err());
    }
}
