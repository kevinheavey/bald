//! Keep ordinary plugin calls local and LLVM code generation in one remote session.
#[cfg(unix)]
use crate::remote::Remote;
use anyhow::Result;
use bald_lto::{GeneratedInputs, LtoPlugin};
use bald_lto_abi::{LocalHandle, OutputKind, PluginSym};
use bald_lto_input_fd::module::Module;
use std::{
    ffi::c_int,
    path::{Path, PathBuf},
    rc::Rc,
};

enum Kind<'a> {
    Local(Box<LtoPlugin<'a>>),
    #[cfg(unix)]
    Isolated(Box<Remote>),
}
/// A loaded plugin and the path it was loaded from.
pub struct Host<'a> {
    kind: Kind<'a>,
    path: String,
    /// Where to report if the plugin ends the process in success.
    completes_on_exit: Option<PathBuf>,
}
impl<'a> Host<'a> {
    pub fn local(path: &str, plugin: LtoPlugin<'a>, completes_on_exit: Option<PathBuf>) -> Self {
        Self { kind: Kind::Local(Box::new(plugin)), path: path.to_owned(), completes_on_exit }
    }
    pub fn path(&self) -> &str {
        &self.path
    }
    pub fn isolated(
        path: &str,
        options: &[String],
        output: &str,
        kind: OutputKind,
        wrap: &[String],
        session: Rc<bald_par::Turn<'static>>,
        outcome: Option<&Path>,
    ) -> Result<Self> {
        #[cfg(unix)]
        {
            let remote = Remote::load(path, options, output, kind, wrap, session, outcome)?;
            Ok(Self { kind: Kind::Isolated(Box::new(remote)), path: path.to_owned(), completes_on_exit: None })
        }
        #[cfg(not(unix))]
        {
            let _ = (path, options, output, kind, wrap, session, outcome);
            anyhow::bail!("isolated GNU LTO plugins require Unix")
        }
    }
    pub fn is_isolated(&self) -> bool {
        #[cfg(unix)]
        {
            matches!(&self.kind, Kind::Isolated(_))
        }
        #[cfg(not(unix))]
        {
            false
        }
    }
    pub fn claim_many(&mut self, inputs: &[(&str, &'a [u8])]) -> Result<Vec<Option<LocalHandle>>> {
        self.claim_many_with_used(&inputs.iter().map(|&(name, data)| (name, data, true)).collect::<Vec<_>>())
    }
    /// Keep each archive member's actual-use indication across the worker boundary.
    pub fn claim_many_with_used(&mut self, inputs: &[(&str, &'a [u8], bool)]) -> Result<Vec<Option<LocalHandle>>> {
        match &mut self.kind {
            Kind::Local(plugin) => inputs
                .iter()
                .map(|&(name, data, used)| Ok(plugin.claim_with_used(name, data, used)?.map(LocalHandle)))
                .collect(),
            #[cfg(unix)]
            Kind::Isolated(plugin) => plugin.claim_many(inputs),
        }
    }
    pub fn claim(&mut self, name: &str, data: &'a [u8]) -> Result<Option<LocalHandle>> {
        self.claim_module(name, Module::memory(data), true)
    }
    pub fn claim_module(&mut self, name: &str, module: Module<'a>, known_used: bool) -> Result<Option<LocalHandle>> {
        match &mut self.kind {
            Kind::Local(plugin) => Ok(plugin.claim_module(name, module, known_used)?.map(LocalHandle)),
            #[cfg(unix)]
            Kind::Isolated(plugin) => Ok(plugin.claim_many(&[(name, module.bytes(), known_used)])?[0]),
        }
    }
    /// A link-wide claim cannot be used as a host-local handle.
    /// ```compile_fail,E0308
    /// fn wrong(host: &mut bald_lto_index::host::Host<'_>, id: bald_lto_abi::ClaimId) { host.take_symbols(id); }
    /// ```
    pub fn take_symbols(&mut self, LocalHandle(handle): LocalHandle) -> Vec<PluginSym> {
        match &mut self.kind {
            Kind::Local(plugin) => plugin.take_symbols(handle),
            #[cfg(unix)]
            Kind::Isolated(plugin) => std::mem::take(&mut plugin.symbols[handle]),
        }
    }
    pub fn comdat_keys(&self, LocalHandle(handle): LocalHandle) -> &[(usize, Vec<u8>)] {
        match &self.kind {
            Kind::Local(plugin) => plugin.comdat_keys(handle),
            #[cfg(unix)]
            Kind::Isolated(plugin) => &plugin.keys[handle],
        }
    }
    pub fn needs_section_policy(&self) -> bool {
        match &self.kind {
            Kind::Local(plugin) => plugin.needs_section_policy(),
            #[cfg(unix)]
            Kind::Isolated(plugin) => plugin.section_policy,
        }
    }
    pub fn set_section_roots(&mut self, roots: &[String]) -> Result<()> {
        match &mut self.kind {
            Kind::Local(plugin) => {
                plugin.set_section_roots(roots);
                Ok(())
            }
            #[cfg(unix)]
            Kind::Isolated(plugin) => plugin.set_section_roots(roots),
        }
    }
    pub fn finish(&mut self, resolutions: Vec<(usize, Vec<c_int>)>) -> Result<GeneratedInputs> {
        let _completion = self.completes_on_exit.clone().map(bald_lto_assembly::register_completion).transpose()?;
        match &mut self.kind {
            Kind::Local(plugin) => plugin.finish(resolutions),
            #[cfg(unix)]
            Kind::Isolated(plugin) => plugin.finish(resolutions),
        }
    }
    pub fn preserve_temporaries_on_drop(&mut self) {
        match &mut self.kind {
            Kind::Local(plugin) => plugin.preserve_temporaries_on_drop(),
            #[cfg(unix)]
            Kind::Isolated(plugin) => plugin.preserve = true,
        }
    }
    pub fn cleanup(&mut self) -> Result<()> {
        match &mut self.kind {
            Kind::Local(plugin) => plugin.cleanup(),
            #[cfg(unix)]
            Kind::Isolated(plugin) => plugin.close(true),
        }
    }
}
