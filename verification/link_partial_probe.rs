//! Run one production cache update under an inherited Linux file size limit,
//! then drop the session, synchronize the file and open a fresh cache reader.
use bald_env::CacheMode;
use bald_fast_relink_commit::{commit_null, patched_identity, transaction::Transaction};
use bald_fast_relink_plan::NullUpdatePlan;
use bald_input_cache_format::CacheHeader;
use bald_input_cache_state::{CacheHandles, mark_output_restored, open_for_output};
use bald_input_storage::LinkStorage;
use std::num::NonZeroU64;
use std::path::Path;

fn session<T>(run: impl FnOnce(CacheHandles<'_>) -> T) -> T {
    let storage = LinkStorage::new();
    let mode = CacheMode::Path("cache".into());
    let link = open_for_output(&storage, &mode, Path::new("out"), 7, 8, 0, true);
    run(CacheHandles::new(link.as_ref()))
}

#[global_allocator]
static GLOBAL: bald_bumpalloc::Bump = bald_bumpalloc::Bump;

fn main() {
    // CacheHeader::decode includes the running build ID. Keep seeding,
    // interruption and retry in the same executable.
    if std::env::args().nth(1).as_deref() == Some("--no-fork") {
        bald_par::Par::enter(|par| {
            bald_native_process::main_with_version::<false>(par, "1.0.0", bald_elf_frontend::link, None);
        });
        return;
    }
    let action = std::env::args().nth(1).unwrap();
    let out = Path::new("out");
    let (ok, request) = session(|h| {
        let cache = h.commit();
        let loaded = cache.read().loaded().unwrap();
        match action.as_str() {
            "keys" => (bald_input_cache_store::disown_output(cache).is_ok(), vec![]),
            "disown" => {
                let bytes = CacheHeader::output_identity_patch(loaded.output().disowned());
                let ok = Transaction::open(cache).unwrap().disown().is_some();
                (ok, bytes.bytes().to_vec())
            }
            "times" | "restored" => bald_par::Par::enter(|par| {
                let restored = action == "restored";
                if restored {
                    mark_output_restored(cache.read());
                }
                let plan = NullUpdatePlan::new(vec![], None, restored, vec![]);
                commit_null(par, cache, &plan).unwrap();
                let stamp = patched_identity(par, cache, out, None).unwrap();
                let bytes = if restored {
                    CacheHeader::output_identity_patch(stamp).bytes().to_vec()
                } else {
                    CacheHeader::output_identity_patch(stamp).bytes()[8..24].to_vec()
                };
                (true, bytes)
            }),
            _ => unreachable!(),
        }
    });
    std::fs::File::open("cache").unwrap().sync_all().unwrap();
    session(|h| {
        let loaded = h.commit().read().loaded().unwrap();
        let command = loaded.recorded_command();
        let output = bald_output_stat::stat_output(out).unwrap();
        let matches = bald_input_cache_io::is_loaded_output(loaded, &output, false, None);
        print!(
            "{} {} {} {}",
            u8::from(ok),
            command.strict().map_or(0, NonZeroU64::get),
            command.rename().map_or(0, NonZeroU64::get),
            u8::from(matches)
        );
        for byte in request {
            print!(" {byte}");
        }
        println!();
    });
}
