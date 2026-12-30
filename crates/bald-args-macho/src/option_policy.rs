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
        "no-deduplicate-symbol-strings" => ("-no-deduplicate-symbol-strings", "symbol-table strings are always shared"),
        "codegen-data-generate-path" => ("--codegen-data-generate-path", "no codegen data is generated"),
        _ => return None,
    })
}

/// Which refused options are left on by the last of each pair, as in ld64.lld:
/// `-objc_category_merging -no_objc_category_merging` asks for nothing Bald
/// lacks.
#[derive(Debug, Default, Clone)]
pub struct NegatableRefusals {
    category_merging: bool,
    relative_method_lists: bool,
}

impl NegatableRefusals {
    /// Claims a negation, or under ld64 syntax either option of a pair.
    pub fn take(&mut self, arg: &str, ld64_syntax: bool) -> bool {
        match arg {
            "-objc_category_merging" if ld64_syntax => self.category_merging = true,
            "-no_objc_category_merging" => self.category_merging = false,
            "-objc_relative_method_lists" if ld64_syntax => self.relative_method_lists = true,
            "-no_objc_relative_method_lists" => self.relative_method_lists = false,
            _ => return false,
        }
        true
    }

    /// The option left on and why it is refused, if any.
    pub fn refused(&self) -> Option<(&'static str, &'static str)> {
        if self.category_merging {
            unsupported("-objc_category_merging")
        } else if self.relative_method_lists {
            unsupported("-objc_relative_method_lists")
        } else {
            None
        }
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

/// Apply ld64's balanced ordering options and their legacy aliases in order.
/// Keep the path until the final startup setting determines whether to open it.
pub fn take_balanced(
    options: &mut bald_balanced_order_types::BalancedOrder,
    profile: &mut Option<String>,
    name: &str,
    joined: Option<&str>,
    value: impl FnOnce() -> anyhow::Result<String>,
) -> anyhow::Result<bool> {
    use bald_balanced_order_types::Compression;
    match (name, joined) {
        ("--bp-compression-sort" | "--compression-sort", Some(kind)) => {
            options.compression = match kind {
                "none" => Compression::None,
                "function" => Compression::Function,
                "data" => Compression::Data,
                "both" => Compression::Both,
                _ => anyhow::bail!("unknown value `{kind}` for --bp-compression-sort="),
            };
        }
        ("--bp-compression-sort-section", Some(spec)) => options.add_section(spec)?,
        ("--bp-startup-sort", Some(kind)) => {
            options.startup = match kind {
                "none" => false,
                "function" => true,
                _ => anyhow::bail!("unknown value `{kind}` for --bp-startup-sort="),
            };
        }
        ("--irpgo-profile-sort" | "--irpgo-profile", _) => {
            *profile = Some(value()?);
            if name == "--irpgo-profile-sort" {
                options.startup = true;
            }
        }
        ("--bp-compression-sort-startup-functions" | "--compression-sort-startup-functions", None) => {
            options.startup_compression = true;
        }
        ("--no-bp-compression-sort-startup-functions" | "--no-compression-sort-startup-functions", None) => {
            options.startup_compression = false;
        }
        ("--verbose-bp-section-orderer", None) => options.verbose = true,
        _ => return Ok(false),
    }
    Ok(true)
}
