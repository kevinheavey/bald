use bald_input_name::NameHashContext;
use bald_input_types::{FileId, GsymMeta, LazySym, LoadedFile, MemberUnit};
use bald_resolve_extract_chosen::forget_attempt;
use bald_resolve_extract_queue::QueueEntry;
use bald_resolve_extract_types::{WhyExtract, WhyReferrer};
use bald_resolve_extract_worklist::initial_choice;
use bald_resolve_lazy_table::{Definition, build_lazy_table};
use bald_resolve_types::{name_confirm, name_hash};
use std::sync::atomic::Ordering;

fn main() {
    bald_par::Par::enter(|par| {
        let context = NameHashContext::default();
        let keys = context.keys();
        let names: [&[u8]; 2] = [b"single", b"duplicate"];
        let metadata =
            names.map(|n| GsymMeta { len: n.len() as u32, flags: 0, h: name_hash(n), c: name_confirm(keys, n) });
        let syms = names.map(LazySym::StrongDef);
        let objects: Vec<_> = [0, 1]
            .into_iter()
            .map(|from| MemberUnit {
                grouped: false.into(),
                has_deplibs: false,
                name: "member",
                archive_name_len: 0,
                rank: 0,
                read_until: Default::default(),
                data: &[],
                symbols: bald_input_types::MemberSymbols::checked(&syms[from..], &metadata[from..]),
            })
            .collect();
        let files: Vec<_> = objects.iter().map(LoadedFile::Lazy).collect();
        let lazy_metadata: Vec<_> = [0, 1].into_iter().map(|from| (&metadata[from..], 2 - from)).collect();
        let table = build_lazy_table(par, keys, &files, &lazy_metadata);
        let entries = metadata.map(|m| table.entry(m.h, m.c, m.len as usize).unwrap());
        for bits in 0u32..4096 {
            let bit = |k: u32| bits & (1 << k) != 0;
            let mut chosen = initial_choice(bit(0), bit(1));
            chosen.restart_on_conflict |= chosen.lld_watch();
            if bit(2) {
                chosen.contest();
            }
            let key = usize::from(bit(6));
            let entry = entries[key];
            assert_eq!(entry.multi() || entry.dup(), bit(6));
            let mut row = QueueEntry::new::<false>(&table, entry);
            if bit(7) {
                chosen.note_lld_pick(&table, &row, usize::from(bit(10)));
            }
            if bit(5) {
                chosen.lld_shadowed.insert(entry.key());
            }
            if bit(8) {
                entry.raise_definition(&table, Definition::Weak);
            }
            row.after_provider = bit(3);
            row.upgrade_common = bit(4);
            chosen.note_lld_pick(&table, &row, 0);
            if bit(9) {
                let symbols = [if bit(11) { LazySym::StrongUndef(names[key]) } else { syms[key] }];
                chosen.note_lld_definitions(1, (&symbols, &metadata[key..=key], &[Some(entry)]));
            }
            struct Selection {
                order: [usize; 2],
            }
            let ld_lld = bit(0);
            let selected = Selection { order: [usize::from(bit(7) && bit(10)), 0] };
            // The engine's two replay conditions, spelled as in
            // bald-resolve-extract's select_live_inputs. Aeneas checks that
            // the compiled engine branches on exactly these
            // (RestartGates.lldReplay_eq and gnuReplay_eq).
            let retry = if ld_lld && chosen.lld_conflict() {
                2
            } else if !ld_lld && !chosen.in_order() && (chosen.contested() || !selected.order.is_sorted()) {
                3
            } else {
                0
            };
            let mode = if chosen.lld_watch() {
                1
            } else if chosen.lld_order() {
                2
            } else {
                0
            };
            println!("{} {} {} {}", mode, chosen.lld_conflict() as u8, chosen.needs_restart() as u8, retry);
            for e in entries {
                e.raise_definition(&table, Definition::Real);
                e.shared_state(&table).store(2, Ordering::Relaxed);
            }
            let mut why: Vec<_> = [b"keep".as_slice(), b"discard"]
                .into_iter()
                .map(|symbol| WhyExtract {
                    member: FileId::from_usize_unchecked(0),
                    referrer: WhyReferrer::CommandLine,
                    symbol,
                })
                .collect();
            forget_attempt(par, &table, Some(&mut why), 1);
            assert_eq!(why.len(), 1);
            assert_eq!(why[0].symbol, b"keep");
            for e in entries {
                assert_eq!(e.state(&table).load(Ordering::Relaxed), 0);
                assert_eq!(e.shared_state(&table).load(Ordering::Relaxed), 0);
                assert_eq!(e.definition_state(&table), Definition::None);
            }
        }
    });
}
