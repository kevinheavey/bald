//! The ThinLTO cache Bald chose for an ELF link. LLVM's plugin reads and
//! writes it, takes an entry as it finds it, and ends its process when it
//! cannot write one. The cache is optional: none of this may cost more than
//! compiling again.
use anyhow::{Context, Result};
use bald_lto::GeneratedInputs;
use bald_lto_cache_dir::checks::{Checks, digest};
use bald_lto_cache_dir::has_room;
use bald_lto_index::{Plan, host::Host};
use rayon::prelude::*;
use rustc_hash::FxHashMap;
use std::{ffi::c_int, io::Write, path::PathBuf, rc::Rc};

pub struct OwnCache {
    directory: PathBuf,
    checks: Checks,
    /// The size of the link's bitcode.
    bitcode: u64,
    session: Rc<bald_par::Turn<'static>>,
}

fn names_cache(option: &str) -> bool {
    option.starts_with("cache-dir=")
}

/// The warnings of all runs: a module cached since does not warn again.
fn joined(mut before: Vec<String>, new: Vec<String>) -> Vec<String> {
    let new: Vec<_> = new.into_iter().filter(|warning| !before.contains(warning)).collect();
    before.extend(new);
    before
}

impl OwnCache {
    /// Ready the cache that `options` name for the plugin, or take it from
    /// them where the disk has no room for it.
    pub fn open(options: &mut Vec<String>, bitcode: u64, session: Rc<bald_par::Turn<'static>>) -> Option<Self> {
        let directory = PathBuf::from(options.iter().find_map(|option| option.strip_prefix("cache-dir="))?);
        if !has_room(&directory, bitcode) {
            options.retain(|option| !names_cache(option));
            return None;
        }
        Some(Self { checks: Checks::open(&directory), directory, bitcode, session })
    }

    /// Finish `plan`'s compilation in `host`. When an object came from a
    /// damaged entry, now removed, or the disk had no room for the entries,
    /// compile again in another host.
    pub fn finish<'link>(
        mut self,
        par: &bald_par::Par,
        host: &mut Host<'link>,
        plan: &Plan<'link>,
        mut resolutions: Vec<(usize, Vec<c_int>)>,
    ) -> Result<GeneratedInputs> {
        let mut warnings: Vec<String> = Vec::new();
        for retry in [true, false] {
            let cached = match host.finish(resolutions.clone()) {
                Ok(mut generated) => {
                    let objects: Vec<_> = par
                        .iter(&generated.objects)
                        .filter_map(|path| {
                            let file = std::fs::File::open(path).ok()?;
                            // SAFETY: this link's private temporary file, complete.
                            Some(digest(&unsafe { memmap2::Mmap::map(&file) }.ok()?))
                        })
                        .collect();
                    generated.warnings = joined(warnings, generated.warnings);
                    if self.checks.settle(&objects) {
                        return Ok(generated);
                    }
                    warnings = generated.warnings;
                    retry
                }
                // The plugin removes what it had written, so the disk may
                // seem to have a little room again.
                Err(error) if has_room(&self.directory, self.bitcode.saturating_mul(16).saturating_add(256 << 20)) => {
                    return Err(error);
                }
                Err(_) => {
                    let _ = writeln!(
                        std::io::stderr(),
                        "bald: note: the disk has little room for the ThinLTO cache {}; compiling again without it",
                        self.directory.display()
                    );
                    false
                }
            };
            resolutions = self.restart(host, plan, resolutions, cached)?;
            if !cached {
                break;
            }
        }
        let mut generated = host.finish(resolutions)?;
        generated.warnings = joined(warnings, generated.warnings);
        Ok(generated)
    }

    /// Make `host` a new one that has claimed the same inputs, and return the
    /// resolutions under its handles.
    fn restart<'link>(
        &self,
        host: &mut Host<'link>,
        plan: &Plan<'link>,
        mut resolutions: Vec<(usize, Vec<c_int>)>,
        cached: bool,
    ) -> Result<Vec<(usize, Vec<c_int>)>> {
        // Its objects and its memory go before the next one fills.
        let _ = host.cleanup();
        let options: Vec<_> = plan.options.iter().filter(|option| cached || !names_cache(option)).cloned().collect();
        *host = Host::isolated(
            &plan.plugin,
            &options,
            &plan.output,
            plan.kind,
            &plan.wrap,
            self.session.clone(),
            plan.outcome.as_deref(),
        )?;
        let inputs: Vec<_> = plan.inputs.iter().map(|(_, name, data)| (name.as_str(), *data)).collect();
        let claimed = host.claim_many(&inputs)?;
        let handles: FxHashMap<_, _> =
            plan.inputs.iter().zip(claimed).filter_map(|(input, new)| Some((input.0, new?.0))).collect();
        for (handle, _) in &mut resolutions {
            *handle = *handles.get(handle).context("the LTO plugin declined bitcode it had claimed")?;
        }
        Ok(resolutions)
    }
}
