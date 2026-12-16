// Invoke the production two-pass parser. Keep the display name different
// from the opened path so thin members must use the latter.
use bald_input_archive::parse_archive_at_path_with_stats;
use bald_input_load::InputContext;
use bald_input_storage::LinkStorage;
use rayon::prelude::*;
use std::path::Path;

fn main() {
    for arg in std::env::args().skip(1) {
        let path = Path::new(&arg);
        let data = std::fs::read(path).unwrap();
        let storage = LinkStorage::new();
        let indexed = !arg.ends_with("-bare.a");
        let context = InputContext::new(&storage, Default::default(), false, false, None);
        bald_par::Par::enter(|par| {
            let archive = parse_archive_at_path_with_stats(
                par,
                &context,
                "label",
                path,
                &data,
                data.starts_with(b"!<thin>\n"),
                0,
                indexed,
            )
            .unwrap();
            let mut lines = String::new();
            archive.with_pairs(par, |pairs, index| {
                assert_eq!(index.is_some(), indexed);
                if let Some(idx) = index {
                    idx.validate(par).unwrap();
                }
                let members: Vec<_> = pairs.collect();
                for (i, (m, (offset, size))) in members.into_iter().enumerate() {
                    let pos = offset.get();
                    let names = index.map_or(&[][..], |idx| idx.names(par, pos));
                    let labels = names.iter().map(|n| std::str::from_utf8(n).unwrap()).collect::<Vec<_>>().join(",");
                    lines.push_str(&format!("{pos}\t{size}\t{}\t{labels}\n", m.name));
                    std::fs::write(format!("{arg}.{i}.data"), m.data).unwrap();
                }
            });
            std::fs::write(format!("{arg}.probe"), lines).unwrap();
        });
    }
}
