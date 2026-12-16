/// Options that would change the output in a way Bald does not implement,
/// each with the reason.
pub fn unsupported(name: &str) -> Option<(&'static str, &'static str)> {
    Some(match name.trim_start_matches('-') {
        "interposable" => ("-interposable", "calls between an image's own globals are not routed through stubs"),
        // ld64.lld reads -multi_module as -interposable.
        "multi_module" => ("-multi_module", "calls between an image's own globals are not routed through stubs"),
        "objc_category_merging" => ("-objc_category_merging", "Objective-C categories are not merged"),
        "objc_relative_method_lists" => ("-objc_relative_method_lists", "method lists are not rewritten as relative"),
        "check-category-conflicts" => {
            ("--check-category-conflicts", "Objective-C categories are not checked against classes")
        }
        "dead-strip-duplicates" => {
            ("--dead-strip-duplicates", "duplicate definitions are rejected before dead stripping")
        }
        "tail-merge-strings" => ("--tail-merge-strings", "C strings are not tail merged"),
        "no-deduplicate-symbol-strings" => ("-no-deduplicate-symbol-strings", "symbol-table strings are always shared"),
        "codegen-data-generate-path" => ("--codegen-data-generate-path", "no codegen data is generated"),
        _ => return None,
    })
}

/// Refused options that ld64.lld pairs with a negation, the last of each
/// pair winning: each with its negation.
const NEGATABLE: [(&str, &str); 3] = [
    ("-objc_category_merging", "-no_objc_category_merging"),
    ("-objc_relative_method_lists", "-no_objc_relative_method_lists"),
    ("--tail-merge-strings", "--no-tail-merge-strings"),
];

/// Which negatable refused options are left on by the last of their pair:
/// `-objc_category_merging -no_objc_category_merging` asks for nothing
/// Bald lacks.
#[derive(Debug, Default, Clone)]
pub struct NegatableRefusals {
    on: [bool; NEGATABLE.len()],
}

impl NegatableRefusals {
    /// Claims a negation, or under ld64 syntax either option of a pair.
    pub fn take(&mut self, arg: &str, ld64_syntax: bool) -> bool {
        let Some((index, on)) = NEGATABLE
            .iter()
            .enumerate()
            .find_map(|(index, &(yes, no))| (arg == no || (ld64_syntax && arg == yes)).then(|| (index, arg == yes)))
        else {
            return false;
        };
        self.on[index] = on;
        true
    }

    /// The option left on and why it is refused, if any.
    pub fn refused(&self) -> Option<(&'static str, &'static str)> {
        NEGATABLE.iter().zip(self.on).find(|&(_, on)| on).and_then(|((option, _), _)| unsupported(option))
    }
}

/// ld64 options Bald accepts without doing what they ask, as ld64.lld
/// does, warning: each with how many values it takes and why.
pub fn ignored(arg: &str) -> Option<(usize, &'static str)> {
    Some(match arg {
        "-single_module"
        | "-prebind"
        | "-noprebind"
        | "-prebind_allow_overlap"
        | "-prebind_all_twolevel_modules"
        | "-noprebind_all_twolevel_modules"
        | "-nofixprebinding"
        | "-seglinkedit"
        | "-noseglinkedit"
        | "-sectorder_detail"
        | "-run_init_lazily"
        | "-nomultidefs"
        | "-twolevel_namespace_hints"
        | "-whatsloaded"
        | "-no_compact_linkedit"
        | "-allow_heap_execute"
        | "-no_zero_fill_sections"
        | "-warn_stabs"
        | "-warn_commons"
        | "-no_order_inits"
        | "-no_order_data"
        | "-dylinker"
        | "-bitcode_hide_symbols"
        | "-bitcode_verify" => (0, "it is obsolete"),
        "-bitcode_symbol_map"
        | "-bitcode_process_mode"
        | "-segs_read_only_addr"
        | "-segs_read_write_addr"
        | "-seg_addr_table_filename" => (1, "it is obsolete"),
        "-random_uuid" => (0, "the UUID hashes the output"),
        "-bitcode_bundle" => (0, "bitcode bundles are obsolete"),
        "-keep_dwarf_unwind" => (0, "__eh_frame keeps what compact unwind needs"),
        "-no_keep_dwarf_unwind" => (0, "__eh_frame keeps what compact unwind needs"),
        "-warn_compact_unwind" => (0, "compact unwind is not diagnosed"),
        "-no_eh_labels" => (0, "`.eh` labels are kept"),
        "-merge_zero_fill_sections" => (0, "zero-fill sections stay separate"),
        "-dirty_data_list" => (1, "no data moves to __DATA_DIRTY"),
        "-order_file_statistics" => (0, "order files are not reported on"),
        "-exported_symbols_order" => (1, "it is obsolete"),
        "-allow_dead_duplicates" => (0, "duplicate definitions are rejected before dead stripping"),
        "-sectobjectsymbols" => (2, "it is obsolete"),
        _ => return None,
    })
}

/// Options whose effect is what Bald already does, each with why.
pub fn already(arg: &str) -> bool {
    matches!(
        arg,
        "-reproducible"
            | "-no_dtrace_dof"
            | "--no-warn-thin-archive-missing-members"
            | "-ld_classic"
            | "-ld_new"
            | "-not_for_dyld_shared_cache"
            | "-debug_variant"
            | "-no_warn_inits"
    )
}

/// ld64.lld's balanced-partitioning section ordering, which Bald does not
/// implement: each request that would reorder sections, by the spelling
/// last given for it. As in ld64.lld the deprecated spellings are aliases,
/// and the last of each wins, so `=none` or a later `--no-` form undoes it.
#[derive(Debug, Default, Clone)]
pub struct BalancedOrder {
    compression: Option<&'static str>,
    startup: Option<&'static str>,
    startup_compression: Option<&'static str>,
}

impl BalancedOrder {
    /// Claims a balanced-ordering option, `name` split from any joined
    /// value. `value` reads `--irpgo-profile`'s separate value.
    pub fn take(
        &mut self,
        name: &str,
        joined: Option<&str>,
        value: impl FnOnce() -> anyhow::Result<String>,
    ) -> anyhow::Result<bool> {
        match (name, joined) {
            ("--bp-compression-sort" | "--compression-sort", Some(kind)) => {
                if !matches!(kind, "none" | "function" | "data" | "both") {
                    anyhow::bail!("unknown value `{kind}` for --bp-compression-sort=");
                }
                self.compression = (kind != "none").then(|| spelling(name));
            }
            ("--bp-startup-sort", Some(kind)) => {
                if !matches!(kind, "none" | "function") {
                    anyhow::bail!("unknown value `{kind}` for --bp-startup-sort=");
                }
                self.startup = (kind == "function").then_some("--bp-startup-sort");
            }
            // Also names the profile, which only startup ordering reads.
            ("--irpgo-profile-sort", _) => {
                if joined.is_none() {
                    value()?;
                }
                self.startup = Some("--irpgo-profile-sort");
            }
            ("--irpgo-profile", None) => drop(value()?),
            ("--irpgo-profile", Some(_)) => {}
            ("--bp-compression-sort-startup-functions" | "--compression-sort-startup-functions", None) => {
                self.startup_compression = Some(spelling(name));
            }
            ("--no-bp-compression-sort-startup-functions" | "--no-compression-sort-startup-functions", None) => {
                self.startup_compression = None;
            }
            // Reports on an ordering that is never done.
            ("--verbose-bp-section-orderer", None) => {}
            _ => return Ok(false),
        }
        Ok(true)
    }

    /// The option of a request that would reorder sections, if any.
    pub fn refused(&self) -> Option<&'static str> {
        self.compression.or(self.startup).or(self.startup_compression)
    }
}

fn spelling(name: &str) -> &'static str {
    match name {
        "--compression-sort" => "--compression-sort",
        "--compression-sort-startup-functions" => "--compression-sort-startup-functions",
        "--bp-compression-sort-startup-functions" => "--bp-compression-sort-startup-functions",
        _ => "--bp-compression-sort",
    }
}
