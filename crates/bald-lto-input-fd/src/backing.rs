/// A module backed by memory or by the complete file that supplied its bytes.
pub struct Module<'a> {
    bytes: &'a [u8],
    file: Option<(File, PathBuf)>,
}

impl<'a> Module<'a> {
    pub fn memory(bytes: &'a [u8]) -> Self {
        Self { bytes, file: None }
    }

    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Only direct inputs have a candidate backing path. The loader can
    /// recognize an existing mapping of this exact file generation. For
    /// small arena reads, compare the bytes without disturbing the offset.
    pub fn direct(path: &Path, bytes: &'a [u8], mapped: impl FnOnce(&Metadata) -> Option<&'a [u8]>) -> Self {
        let file = File::open(path).ok().filter(|file| {
            let Ok(meta) = file.metadata() else { return false };
            meta.is_file()
                && meta.len() == bytes.len() as u64
                && (mapped(&meta).is_some_and(|data| std::ptr::eq(data, bytes)) || matches_bytes(file, bytes))
        });
        Self { bytes, file: file.map(|f| (f, path.to_owned())) }
    }
}

/// A retained file may only be reused for the original slice and generation.
#[cfg(unix)]
pub struct Source(Option<Box<Backing>>);
#[cfg(unix)]
struct Backing {
    path: PathBuf,
    start: usize,
    generation: (bald_input_name::MetadataIdentity, u64),
}

#[cfg(unix)]
impl Module<'_> {
    /// LLVM metadata repair can replace a module even without changing its length.
    pub fn descriptor(self, prepared: &[u8], retain: bool) -> anyhow::Result<(OwnedFd, Source)> {
        if std::ptr::eq(self.bytes, prepared)
            && let Some((file, path)) = self.file
        {
            let backing = if retain {
                generation(&file)
                    .map(|generation| Box::new(Backing { path, generation, start: prepared.as_ptr() as usize }))
            } else {
                None
            };
            return Ok((file.into(), Source(backing)));
        }
        Ok((super::stage(prepared)?, Source(None)))
    }
}

#[cfg(unix)]
impl Source {
    pub(super) fn reopen(&self, data: &[u8]) -> anyhow::Result<OwnedFd> {
        if let Some(backing) = &self.0
            && backing.start == data.as_ptr() as usize
            && backing.generation.0.size == data.len() as u64
            && let Ok(file) = File::open(&backing.path)
            && generation(&file) == Some(backing.generation)
        {
            return Ok(file.into());
        }
        super::stage(data)
    }
}
