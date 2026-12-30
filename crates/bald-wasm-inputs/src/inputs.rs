use crate::{Options, object::Object};
use anyhow::{Context, Result};
use bald_input_archive::display_name as member;

pub enum ArchivePool {
    Scoped(rayon::ThreadPool),
    Process(bald_process_lifetime::ProcessLifetime<rayon::ThreadPool>),
}

// WebAssembly's metadata and per-function phases repay eight workers before
// the native linker's eight-MiB transition. Keep placement from the shared
// builder and limit this refinement to automatic medium-size batches with
// at most 128 inputs, whose original budget is at most eight workers.
impl ArchivePool {
    pub fn new(opts: &Options, environment: bald_env::WorkerConfig, bytes: usize) -> Result<Self> {
        Self::with_storage(opts, environment, bytes, None, 0)
    }

    pub fn with_storage(
        opts: &Options,
        environment: bald_env::WorkerConfig,
        bytes: usize,
        storage: Option<&bald_input_storage::LinkStorage>,
        direct_files: usize,
    ) -> Result<Self> {
        let automatic = bald_pool::allows_automatic_route(environment, opts.threads);
        // The first batch may be a small archive before hundreds of MB.
        let large = automatic && bytes < LARGE_LINK && large_link(opts);
        let bytes = if large { LARGE_LINK } else { bytes };
        let builder =
            bald_pool::sized_builder(environment, opts.threads, opts.inputs.len(), Some(bytes as u64), false, false);
        let builder = if automatic && opts.inputs.len() <= 128 && (4 * 1024 * 1024..8 * 1024 * 1024).contains(&bytes) {
            // The shared builder has already applied affinity. Query capacity
            // inside that mask, and never override explicit CLI/environment widths.
            builder.num_threads(bald_pool::threads(environment, None).clamp(1, 8))
        } else if large {
            // 24 workers were 0-6% slower than 12, for twice the CPU time.
            let workers = builder.get_num_threads().min(12);
            builder.num_threads(workers)
        } else {
            builder
        };
        // An explicit count is not sized to the work above, nor to the machine:
        // 1,024 workers on 4 CPUs mostly look for work in each other's queues.
        let mut requested = builder.get_num_threads();
        if !automatic && requested > ANY_BATCH {
            requested = requested.min(bald_pool_topology::usable_cpus().get().max(ANY_BATCH));
        }
        let builder = if !automatic {
            if requested > worthwhile_workers(bytes as u64) {
                requested = requested.min(worthwhile_workers(input_bytes(opts).max(bytes as u64)));
            }
            builder.num_threads(requested)
        } else {
            builder
        };
        let workers = builder.get_num_threads();
        // A small all-direct batch with at most one input per four workers
        // leaves most lanes idle between phases. Reuse the shared short search
        // policy; archives retain their response window for later extraction.
        let short_search = workers <= 32
            || bald_pool::short_direct_search(
                direct_files != 0 && direct_files <= workers / 4,
                Some(bytes as u64),
                workers,
            );
        // Avoid pinning the epoch just to discover an empty victim queue.
        let builder = builder.short_idle_search(short_search).skip_empty_stealers(true);
        let seed = storage.and_then(|storage| {
            let capacity = builder.get_num_threads();
            // Automatic sizing may choose fewer workers than the configured
            // budget. Keep its compact storage, reserving only actual lanes.
            (bald_pool::threads(environment, opts.threads) >= 8)
                .then(|| bald_input_storage::CompactArenaSeed::reserve(storage.clone(), capacity))
                .flatten()
        });
        let process = opts.lto_adapter.process_lifetime && rayon::current_thread_index().is_none();
        let pool = bald_pool::build_seeded(builder, seed, process, bald_pool::StartupWait::Park)?;
        if process {
            Ok(Self::Process(bald_process_lifetime::ProcessLifetime::new(pool)))
        } else {
            Ok(Self::Scoped(pool))
        }
    }
}

/// Each worker faults in a 2 MiB allocator chunk of its own, however little
/// it does: 1,000 of them took 2 GB to read a 400 KB archive. Give each
/// 64 KiB of input at least, but keep the eight that any batch may use.
fn worthwhile_workers(bytes: u64) -> usize {
    usize::try_from(bytes >> 16).unwrap_or(usize::MAX).max(ANY_BATCH)
}
/// The workers an explicit count may have whatever the input and the machine.
const ANY_BATCH: usize = 8;

/// Whether the archives are large enough to want a wide pool, whatever the
/// batch that starts the pool. (Objects are in one batch, so its size counts
/// them.) Not so for a small Rust program, which reads little of the 25 MB of
/// standard library that it links: more workers made one take 7.5 ms, not 5.1.
fn large_link(opts: &Options) -> bool {
    let mut total = 0;
    (opts.inputs.iter().map(|(path, _)| path))
        .filter(|path| path.extension().is_some_and(|extension| extension == "a" || extension == "rlib"))
        .any(|path| {
            total += std::fs::metadata(path).map_or(0, |file| file.len());
            total >= LARGE_LINK as u64
        })
}
const LARGE_LINK: usize = 96 << 20;

/// The size of every input. A pool starts at the first batch that repays it,
/// and later inputs may be larger. Of a thin archive nothing is known here.
fn input_bytes(opts: &Options) -> u64 {
    let size = |path: &std::path::Path| {
        use std::io::Read as _;
        // Opening a FIFO here would take its bytes from the input's own read.
        let size = std::fs::metadata(path).ok().filter(std::fs::Metadata::is_file)?.len();
        let mut file = std::fs::File::open(path).ok()?;
        let mut magic = [0; bald_ar::THIN_MAGIC.len()];
        let thin = file.read_exact(&mut magic).is_ok() && magic == bald_ar::THIN_MAGIC;
        Some(if thin { u64::MAX } else { size })
    };
    opts.inputs.iter().filter_map(|(path, _)| size(path)).fold(0, u64::saturating_add)
}

impl std::ops::Deref for ArchivePool {
    type Target = rayon::ThreadPool;

    fn deref(&self) -> &Self::Target {
        match self {
            Self::Scoped(pool) => pool,
            Self::Process(pool) => pool.value(),
        }
    }
}

pub const PARSE_MIN_BYTES: usize = 256 * 1024;

#[cfg(test)]
mod archive_pool_tests {
    #[test]
    fn explicit_workers_are_bounded_by_the_input() {
        let dir = std::env::temp_dir().join(format!("bald-wasm-pool-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let input = |name: &str, contents: &[u8], len: u64| {
            let path = dir.join(name);
            std::fs::write(&path, contents).unwrap();
            std::fs::File::options().write(true).open(&path).unwrap().set_len(len).unwrap();
            (path, false)
        };
        let small = input("small.a", b"!<arch>\n", 300 << 10);
        let large = input("large.a", b"!<arch>\n", 1 << 20);
        let thin = input("thin.a", bald_ar::THIN_MAGIC, 300 << 10);
        let workers = |inputs: &[&(std::path::PathBuf, bool)], threads| {
            let opts = crate::Options {
                threads: Some(threads),
                inputs: inputs.iter().map(|&input| input.clone()).collect(),
                ..Default::default()
            };
            let pool = super::ArchivePool::new(&opts, bald_env::WorkerConfig::default(), 300 << 10).unwrap();
            pool.current_num_threads()
        };
        assert_eq!(workers(&[&small], 4), 4);
        assert_eq!(workers(&[&small], 40), 8);
        // Nor by more than the CPUs there are.
        let cpus = bald_pool_topology::usable_cpus().get().max(8);
        assert_eq!(workers(&[&small, &large], 40), 20.min(cpus));
        assert_eq!(workers(&[&small, &thin], 40), 40.min(cpus));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn serial_archive_expansion_keeps_parallel_identities_and_first_error() {
        let mut bytes = bald_ar::ARCHIVE_MAGIC.to_vec();
        let mut offsets = Vec::new();
        for index in 0..80u8 {
            offsets.push(bytes.len());
            let header = format!("{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n", "same.o/", 0, 0, 0, "100644", 3);
            assert_eq!(header.len(), 60);
            bytes.extend_from_slice(header.as_bytes());
            bytes.extend_from_slice(&[index, 0, 1, b'\n']);
        }
        let mut damaged = bytes.clone();
        for index in [1, 70] {
            damaged[offsets[index] + 58] = b'!';
        }
        let storage = bald_input_storage::LinkStorage::default();
        let context = bald_input_load::InputContext::new(
            &storage,
            bald_input_cache_state::CacheHandles::new(None).recorder(),
            false,
            false,
            None,
        );
        let pool = rayon::ThreadPoolBuilder::new().num_threads(8).build().unwrap();
        let parallel = bald_test_support_par::install(&pool, |_| {
            bald_test_support_par::par(|par| {
                bald_input_archive::parse_archive_with_unique_names(par, &context, "members.a", &bytes, false)
            })
        })
        .unwrap();
        let serial = bald_test_support_par::par(|par| {
            bald_input_archive::parse_archive_with_unique_names_serial(par, &context, "members.a", &bytes)
        })
        .unwrap();
        assert_eq!(serial.len(), 80);
        for (index, (serial, parallel)) in serial.iter().zip(&parallel).enumerate() {
            assert_eq!(serial.name, parallel.name);
            assert_eq!(serial.data, parallel.data);
            assert_eq!(serial.data[0], index as u8);
            assert!(serial.name.contains(&format!("at {}:", offsets[index])));
        }
        let parallel = bald_test_support_par::install(&pool, |_| {
            bald_test_support_par::par(|par| {
                bald_input_archive::parse_archive_with_unique_names(par, &context, "members.a", &damaged, false)
            })
        })
        .err()
        .unwrap()
        .to_string();
        let serial = bald_test_support_par::par(|par| {
            bald_input_archive::parse_archive_with_unique_names_serial(par, &context, "members.a", &damaged)
        })
        .err()
        .unwrap()
        .to_string();
        assert_eq!(serial, parallel);
        assert!(serial.contains(&format!("offset {}", offsets[1])));
    }
}

/// Whether it pays to parse these inputs in parallel.
pub fn substantial(inputs: &[(String, &[u8])]) -> bool {
    inputs.len() > 1 && inputs.iter().map(|(_, bytes)| bytes.len()).sum::<usize>() >= PARSE_MIN_BYTES
}

/// Consecutive eager native inputs can be parsed independently. Drain at input
/// kind boundaries so archives, stubs, LTO and diagnostics retain their order.
struct EagerInputs<'x, 'a>(&'x mut Vec<(String, &'a [u8])>);

impl<'a> EagerInputs<'_, 'a> {
    fn parse(
        &mut self,
        par: &bald_par::Par,
        opts: &Options,
        environment: bald_env::WorkerConfig,
        pool: &mut Option<ArchivePool>,
    ) -> Result<Vec<Object<'a>>> {
        let bytes: usize = self.0.iter().map(|(_, bytes)| bytes.len()).sum();
        // Do not start workers for one object or a small startup-bound link.
        let parallel =
            self.0.len() > 1 && bytes >= PARSE_MIN_BYTES && bald_pool::threads(environment, opts.threads) > 1;
        if parallel && pool.is_none() {
            *pool = Some(ArchivePool::with_storage(
                opts,
                environment,
                bytes,
                None,
                if self.0.len() == opts.inputs.len() { self.0.len() } else { 0 },
            )?);
        }
        match pool.as_deref().filter(|_| parallel) {
            Some(pool) => self.parse_in_pool(opts, Some((par, pool))),
            None => self.parse_in_pool(opts, None),
        }
    }

    fn parse_in_pool(
        &mut self,
        opts: &Options,
        pool: Option<(&bald_par::Par, &rayon::ThreadPool)>,
    ) -> Result<Vec<Object<'a>>> {
        use rayon::prelude::*;
        if let Some((par, pool)) = pool.filter(|(_, pool)| pool.current_num_threads() > 1) {
            // Publish and diagnose in input order, even when several parses fail.
            let inputs = std::mem::take(self.0);
            let parse = |(name, bytes)| crate::parse::parse_for_link(opts, name, bytes);
            let publish = |object: Result<Object<'a>>| {
                let object = object?;
                crate::reports::parsed(opts, &object);
                Ok(object)
            };
            if inputs.len() <= pool.current_num_threads().saturating_mul(4) {
                ordered_batch(par, pool, inputs, parse).map(publish).collect()
            } else {
                let parsed: Vec<_> = par.install_in(pool, |par| par.into_iter(inputs).map(parse).collect());
                parsed.into_iter().map(publish).collect()
            }
        } else {
            self.0.drain(..).map(|(name, bytes)| crate::reports::parse(opts, name, bytes)).collect()
        }
    }
}

/// Keep exclusive ownership of the slots until every task has joined.
/// A parser returns a value, so it cannot omit a slot or write another
/// input's result. Dropping the iterator cleans up unpublished objects.
fn ordered_batch<'a, T: Send>(
    par: &bald_par::Par,
    pool: &rayon::ThreadPool,
    inputs: Vec<(String, &'a [u8])>,
    parse: impl Fn((String, &'a [u8])) -> Result<T> + Sync,
) -> impl Iterator<Item = Result<T>> {
    use rayon::prelude::*;
    let mut slots = Vec::with_capacity(inputs.len());
    slots.resize_with(inputs.len(), || None);
    let mut jobs: Vec<_> = inputs.into_iter().zip(slots.iter_mut()).collect();
    jobs.sort_unstable_by_key(|((_, bytes), _)| std::cmp::Reverse(bytes.len()));
    par.install_in(pool, |par| {
        par.into_iter(jobs).with_max_len(1).for_each(|(input, slot)| *slot = Some(parse(input)));
    });
    slots.into_iter().map(|slot| slot.context("incomplete WebAssembly parse batch")?)
}

#[test]
fn largest_first_jobs_publish_in_input_order() {
    for workers in [1, 2, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        bald_test_support_par::install(&pool, |par| {
            let inputs =
                vec![("first".into(), &[0][..]), ("second".into(), &[0; 8][..]), ("third".into(), &[0; 4][..])];
            let order: Vec<_> =
                ordered_batch(par, &pool, inputs.clone(), |(_, bytes)| Ok(bytes.len())).collect::<Result<_>>().unwrap();
            assert_eq!(order, [1, 8, 4]);
            let mut inputs = inputs;
            let mut eager = EagerInputs(&mut inputs);
            let err = eager.parse_in_pool(&Options::default(), Some((par, &pool))).err().unwrap();
            assert!(err.to_string().contains("first"));
            assert!(eager.0.is_empty());
        });
    }
}

struct LazyInputs<'x, 'a>(&'x mut Vec<(&'a str, &'a [u8])>);

impl<'a> LazyInputs<'_, 'a> {
    fn parse(
        &mut self,
        memory64: bool,
        lazy: &mut Vec<crate::archive::Lazy<'a>>,
        pool: Option<(&bald_par::Par, &rayon::ThreadPool)>,
    ) -> Result<()> {
        if self.0.is_empty() {
            return Ok(());
        }
        let parse = |(name, bytes)| {
            crate::archive::Lazy::read(name, bytes, Some(memory64)).with_context(|| member(name).into_owned())
        };
        let parsed = if let Some((par, pool)) = pool.filter(|(_, pool)| {
            pool.current_num_threads() > 1
                && self.0.len() > 1
                && self.0.iter().map(|(_, bytes)| bytes.len()).sum::<usize>() >= PARSE_MIN_BYTES
        }) {
            use rayon::prelude::*;
            // Archive members vary widely in size. Count-based chunks can
            // strand several large Rust objects on one worker while others
            // finish tiny runtime members. Keep ordered, byte-balanced groups.
            let jobs = pool.current_num_threads().saturating_mul(4).min(self.0.len());
            let bytes: usize = self.0.iter().map(|(_, bytes)| bytes.len()).sum();
            let target = bytes.div_ceil(jobs);
            let mut groups = Vec::with_capacity(jobs);
            let mut start = 0;
            let mut size = 0;
            for (index, (_, bytes)) in self.0.iter().enumerate() {
                size += bytes.len();
                if size >= target && groups.len() + 1 < jobs {
                    groups.push(&self.0[start..index + 1]);
                    start = index + 1;
                    size = 0;
                }
            }
            if start < self.0.len() {
                groups.push(&self.0[start..]);
            }
            let parts: Vec<_> = par.install_in(pool, |par| {
                par.into_iter(groups)
                    .map(|group| group.iter().copied().map(parse).collect::<Result<Vec<_>>>())
                    .collect()
            });
            let mut parsed = Vec::with_capacity(self.0.len());
            for part in parts {
                parsed.extend(part?);
            }
            self.0.clear();
            parsed
        } else {
            self.0.drain(..).map(parse).collect::<Result<Vec<_>>>()?
        };
        lazy.extend(parsed);
        Ok(())
    }
}

// While collecting native archives, queued eager inputs always precede the
// queued lazy metadata. Parse those independent batches on the same bounded
// pool, then consume errors and reports in input order.
#[expect(clippy::too_many_arguments, reason = "its inputs and the Par its work runs on")]
pub fn parse_native_inputs<'a>(
    par: &bald_par::Par,
    eager: &mut Vec<(String, &'a [u8])>,
    pending_lazy: &mut Vec<(&'a str, &'a [u8])>,
    objects: &mut Vec<Object<'a>>,
    lazy: &mut Vec<crate::archive::Lazy<'a>>,
    opts: &Options,
    environment: bald_env::WorkerConfig,
    pool: &mut Option<ArchivePool>,
) -> Result<()> {
    let (mut eager, mut pending_lazy) = (EagerInputs(eager), LazyInputs(pending_lazy));
    // A single substantial member also needs the later emission/validation
    // budget, even though its input parsing cannot fan out.
    if pool.is_none() && !pending_lazy.0.is_empty() {
        let bytes = pending_lazy.0.iter().map(|(_, bytes)| bytes.len()).sum::<usize>();
        if bytes >= PARSE_MIN_BYTES && bald_pool::threads(environment, opts.threads) > 1 {
            *pool = Some(ArchivePool::new(opts, environment, bytes)?);
        }
    }
    if let Some(workers) = pool
        .as_deref()
        .filter(|workers| workers.current_num_threads() > 1 && substantial(eager.0) && !pending_lazy.0.is_empty())
    {
        let (eager_result, lazy_result) = par.install_in(workers, |par| {
            par.join(
                |par| eager.parse_in_pool(opts, Some((par, workers))),
                |par| pending_lazy.parse(opts.memory64.unwrap_or(false), lazy, Some((par, workers))),
            )
        });
        objects.extend(eager_result?);
        lazy_result?;
    } else {
        objects.extend(eager.parse(par, opts, environment, pool)?);
        let memory64 = opts.memory64.unwrap_or(false);
        match pool.as_deref() {
            Some(workers) => pending_lazy.parse(memory64, lazy, Some((par, workers)))?,
            None => pending_lazy.parse(memory64, lazy, None)?,
        }
    }
    Ok(())
}
