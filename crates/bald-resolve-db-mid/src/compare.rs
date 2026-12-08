//! The checking build's comparison of two `ResolveMid`s for the same
//! inputs: every global row's record, and the shard outputs, by name.
use bald_global_record::{Definition, PositionalHistory};
use bald_global_table::GlobalRef;
use bald_input_types::{FileRef, GlobalId};
use bald_resolve_shards::ResolveMid;

fn same_definition(a: &Definition, b: &Definition) -> bool {
    match (a, b) {
        (Definition::Section(a), Definition::Section(b)) => a == b,
        _ => format!("{a:?}") == format!("{b:?}"),
    }
}

fn describe(g: GlobalRef<'_, '_>) -> String {
    format!(
        "def {:?} rank {} vis {} tls {} lost {} strong {:?} type {:#x} unique {} variant {} alias {}",
        g.def(),
        g.rank(),
        g.visibility(),
        g.tls(),
        g.lost_copy() as u8,
        g.strong_ref(),
        g.undef_type(),
        g.unique().encode(),
        g.variant_cc(),
        g.version_alias()
    )
}

fn same(a: GlobalRef<'_, '_>, b: GlobalRef<'_, '_>) -> bool {
    a.name() == b.name()
        && same_definition(&a.def(), &b.def())
        && a.rank() == b.rank()
        && a.visibility() == b.visibility()
        && a.tls() == b.tls()
        && a.lost_copy() == b.lost_copy()
        && a.strong_ref() == b.strong_ref()
        && a.undef_type() == b.undef_type()
        && a.unique().encode() == b.unique().encode()
        && a.variant_cc() == b.variant_cc()
        && a.version_alias() == b.version_alias()
}

/// Differences between `old` and `new`, as lines; empty when they agree.
pub fn differences(files: &[FileRef<'_>], old: &ResolveMid<'_>, new: &ResolveMid<'_>, limit: usize) -> Vec<String> {
    let mut lines = Vec::new();
    let mut wrong = 0usize;
    for (file_idx, file) in files.iter().enumerate() {
        for row in 0..file.gsym_meta_all().len() {
            let a = old.globals.at(old.file_globals[file_idx][row].index());
            let b = new.globals.at(new.file_globals[file_idx][row].index());
            if same(a, b) {
                continue;
            }
            wrong += 1;
            if lines.len() < limit {
                lines.push(format!(
                    "{} in {}#{}:\n  old {}\n  new {}",
                    String::from_utf8_lossy(a.name()),
                    file.name,
                    file.first_global + row,
                    describe(a),
                    describe(b)
                ));
            }
        }
    }
    if wrong != 0 {
        lines.push(format!("{wrong} rows differ"));
    }
    let name =
        |mid: &ResolveMid<'_>, id: GlobalId| String::from_utf8_lossy(mid.globals.at(id.index()).name()).into_owned();
    let summary = |mid: &ResolveMid<'_>| {
        let mut errors: Vec<String> =
            mid.shard_out.iter().flat_map(|out| out.errors.iter().map(|e| e.message.clone())).collect();
        errors.extend(mid.errors.iter().map(|e| e.message.clone()));
        errors.sort();
        let mut history: Vec<String> = mid
            .shard_out
            .iter()
            .flat_map(|out| out.positional_history.iter())
            .map(|event| match *event {
                PositionalHistory::Demand { global, file } => format!("demand {} {}", name(mid, global), file.index()),
                PositionalHistory::WeakDefinition { global, file } => {
                    format!("weak {} {}", name(mid, global), file.index())
                }
                PositionalHistory::CommonDefinition { global, copy_alignment } => {
                    format!("common {} {copy_alignment}", name(mid, global))
                }
            })
            .collect();
        history.sort();
        let mut undefined: Vec<String> =
            mid.shard_out.iter().flat_map(|out| out.undefined.iter().map(|&id| name(mid, id))).collect();
        undefined.sort();
        let mut tls: Vec<String> =
            mid.shard_out.iter().flat_map(|out| out.tls_candidates.iter().map(|&id| name(mid, id))).collect();
        tls.sort();
        let common = mid.shard_out.iter().any(|out| out.saw_common);
        (errors, history, undefined, tls, common, mid.globals.len())
    };
    let (a, b) = (summary(old), summary(new));
    let mut differ = |what: &str, a: String, b: String| {
        if a != b {
            lines.push(format!("{what}:\n  old {a}\n  new {b}"));
        }
    };
    differ("errors", format!("{:?}", a.0), format!("{:?}", b.0));
    differ("positional history", format!("{:?}", a.1), format!("{:?}", b.1));
    differ("undefined", format!("{:?}", a.2), format!("{:?}", b.2));
    differ("tls candidates", format!("{:?}", a.3), format!("{:?}", b.3));
    differ("saw common", a.4.to_string(), b.4.to_string());
    differ("globals", a.5.to_string(), b.5.to_string());
    for line in &mut lines {
        line.truncate(2000);
    }
    lines
}
