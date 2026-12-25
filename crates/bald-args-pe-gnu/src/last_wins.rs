use crate::ParserDriver;
use bald_args_last_wins::Grammar;
use bald_driver_options::Driver;

/// The grammar of an option LLVM's drivers validate only at its last occurrence.
pub fn grammar(selected: ParserDriver) -> impl Fn(&str) -> Option<Grammar> {
    let default = if selected.grammar() == Driver::Coff {
        Some(Grammar::Coff)
    } else if !selected.lld_semantics() || selected.grammar() == Driver::Macho {
        None
    } else if selected.is_pe() {
        Some(Grammar::MingwLld)
    } else {
        Some(Grammar::ElfLld)
    };
    // slash::handle owns COFF options, including -name:value. Joined
    // --rsp-quoting= is a driver option even in lld-link mode.
    move |arg| match default {
        Some(Grammar::Coff) if !arg.starts_with("--") => None,
        _ if arg.starts_with('/') => None,
        _ => default,
    }
}
