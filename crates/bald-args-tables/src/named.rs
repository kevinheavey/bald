//! Options whose value is a name or a path that the link keeps as it is.
use bald_args_state::{CommonState, ElfDynamicState, ElfLayoutState, ElfLinkState};

#[derive(Clone, Copy)]
pub enum Named {
    RunPath,
    /// A directory in which only the link itself looks for libraries.
    LinkPath,
    Initializer,
    Finalizer,
    Audit,
    DependencyAudit,
    Filter,
    Auxiliary,
    SystemRoot,
    /// A name that may stay undefined.
    Overlooked,
    /// A name that needs a definition.
    Required,
    /// A symbol whose section is never folded into another.
    Unfolded,
    Wrapped,
    /// DT_SONAME. The caller handles an empty one, because GNU ld's warning depends on other options.
    SharedName,
    /// Rules for make with every file that the link read.
    Dependencies,
    Map,
    /// A symbol, for a list of the files that mention it.
    Traced,
    /// An a.out architecture, which means nothing for ELF.
    Architecture,
}

/// GNU ld uses the last destination, but LLD prefers -M.
fn select_map_file(common: &mut CommonState<'_>, path: &str) {
    if !common.mode.lld() || !common.print_map {
        common.args.map_file = if path.is_empty() { None } else { Some(path.into()) };
        common.empty_map_file = path.is_empty();
        common.print_map = false;
    }
}

impl Named {
    pub fn parse(arg: &str) -> Option<Self> {
        Some(match arg {
            "-rpath" | "--rpath" => Self::RunPath,
            "-rpath-link" | "--rpath-link" => Self::LinkPath,
            "-init" | "--init" => Self::Initializer,
            "-fini" | "--fini" => Self::Finalizer,
            "--audit" => Self::Audit,
            // GNU ld's `-P` is `--depaudit`'s short form, not `--audit`'s.
            "-P" | "--depaudit" => Self::DependencyAudit,
            // `-F` is GNU ld's short form of it, but also ld64's framework search path.
            "--filter" => Self::Filter,
            "-f" | "--auxiliary" => Self::Auxiliary,
            "--sysroot" => Self::SystemRoot,
            "--ignore-unresolved-symbol" => Self::Overlooked,
            "--require-defined" => Self::Required,
            "--keep-unique" => Self::Unfolded,
            "--wrap" => Self::Wrapped,
            "-soname" | "--soname" | "-h" => Self::SharedName,
            "--dependency-file" => Self::Dependencies,
            "-Map" | "--Map" => Self::Map,
            "-y" | "--trace-symbol" => Self::Traced,
            "-A" | "--architecture" => Self::Architecture,
            _ => return None,
        })
    }

    /// The option as an error names it.
    pub fn spelling(self) -> &'static str {
        match self {
            Self::RunPath => "-rpath",
            Self::LinkPath => "-rpath-link",
            Self::Initializer => "-init",
            Self::Finalizer => "-fini",
            Self::Audit => "--audit",
            Self::DependencyAudit => "--depaudit",
            Self::Filter => "--filter",
            Self::Auxiliary => "--auxiliary",
            Self::SystemRoot => "--sysroot",
            Self::Overlooked => "--ignore-unresolved-symbol",
            Self::Required => "--require-defined",
            Self::Unfolded => "--keep-unique",
            Self::Wrapped => "--wrap",
            Self::SharedName => "-soname",
            Self::Dependencies => "--dependency-file",
            Self::Map => "-Map",
            Self::Traced => "--trace-symbol",
            Self::Architecture => "--architecture",
        }
    }

    pub fn set(
        self,
        name: &str,
        common: &mut CommonState<'_>,
        layout: &mut ElfLayoutState,
        link: &mut ElfLinkState,
        dynamic: &mut ElfDynamicState,
    ) {
        match self {
            Self::RunPath => common.args.rpath.push(name.into()),
            Self::LinkPath => dynamic.args.rpath_link.push(name.into()),
            Self::Initializer => common.args.init = Some(name.into()),
            Self::Finalizer => link.args.fini = Some(name.into()),
            Self::Audit => dynamic.args.audit.push(name.into()),
            Self::DependencyAudit => dynamic.args.depaudit.push(name.into()),
            Self::Filter => dynamic.push_filter(name, common.mode.lld()),
            Self::Auxiliary => dynamic.args.auxiliary.push(name.into()),
            Self::SystemRoot => link.args.sysroot = Some(name.into()),
            Self::Overlooked => link.args.ignore_unresolved.push(name.into()),
            Self::Required => {
                dynamic.args.require_defined.push(name.into());
                dynamic.args.undefined.push(name.into());
            }
            Self::Unfolded => layout.args.keep_unique.push(name.into()),
            Self::Wrapped => dynamic.args.wrap.push(name.into()),
            Self::SharedName => name_library(name, common, link),
            // GNU ld fails to open an empty path.
            Self::Dependencies if name.is_empty() && common.mode.lld() => common.args.dependency_file = None,
            Self::Dependencies => common.args.dependency_file = Some(name.into()),
            Self::Map => select_map_file(common, name),
            Self::Traced => link.reports.traced.push(name.into()),
            Self::Architecture => {}
        }
    }
}

/// GNU ld keeps an earlier name if this one is empty, and warns.
fn name_library(name: &str, common: &mut CommonState<'_>, link: &mut ElfLinkState) {
    if !name.is_empty() {
        common.args.soname = Some(name.into());
        link.reports.nameless = false;
    } else if common.mode.lld() {
        common.args.soname = None;
    } else if common.args.soname.is_none() {
        link.reports.nameless = true;
    } else if !common.args.no_warnings {
        link.reports.kept_names.push(common.args.fatal_warnings);
    }
}
