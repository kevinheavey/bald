use crate::Provider;
use crate::image::Image;
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

impl Image {
    /// Descriptors follow library order. IAT slots
    /// within a descriptor follow the imported names in sorted order.
    pub fn imports(
        &mut self,
        providers: &[Provider],
        required: BTreeSet<&str>,
        gc: bool,
    ) -> Result<BTreeMap<String, usize>> {
        let mut slots = BTreeMap::new();
        let (dir, size) = self.dirs[1];
        let (iat, span) = self.dirs[12];
        if providers.is_empty() {
            ensure!(required.is_empty(), "unresolved COFF references {required:?}");
            ensure!(dir == 0 && iat == 0, "unexpected imports");
            return Ok(slots);
        }
        let count = providers.len();
        let imports = providers.iter().map(|p| p.names.len()).sum::<usize>();
        ensure!(
            size == (count + 1) * 20 && span == (imports + count) * 8 && iat.is_multiple_of(8),
            "import or IAT directory extent"
        );
        self.claim(".rdata", dir, size)?;
        ensure!(self.bytes(dir + size - 20, 20)? == [0; 20], "unterminated imports");
        self.claim(".rdata", iat, span)?;
        let mut first = iat;
        for (j, provider) in providers.iter().enumerate() {
            let d = dir + 20 * j;
            let n = provider.names.len();
            let len = 8 * (n + 1);
            ensure!(n != 0 && self.read::<8>(d + 4)? == 0, "empty or bound imports");
            let ilt = self.read::<4>(d)?;
            ensure!(ilt.is_multiple_of(8) && self.read::<4>(d + 16)? == first, "lookup or IAT start");
            self.claim(".rdata", ilt, len)?;
            self.string(self.read::<4>(d + 12)?, &provider.dll)?;
            ensure!(
                self.bytes(ilt, len)? == self.bytes(first, len)? && self.read::<8>(first + len - 8)? == 0,
                "IAT and lookup mismatch or missing terminator"
            );
            let mut names = provider.names.iter().collect::<Vec<_>>();
            names.sort();
            for (i, name) in names.iter().enumerate() {
                let slot = first + i * 8;
                let hint = self.read::<8>(slot)?;
                ensure!(hint <= u32::MAX as usize && hint.is_multiple_of(2), "ordinal or invalid hint RVA");
                self.claim(".rdata", hint, 2)?;
                ensure!(self.read::<2>(hint)? == 0, "import hint {name}");
                self.string(hint + 2, name)?;
                ensure!(slots.insert(format!("__imp_{name}"), slot).is_none(), "ambiguous provider for {name}");
            }
            first += len;
        }
        ensure!(first == iat + span, "IAT extent");
        // LLVM releases disagree about thunk order. With /opt:ref a
        // dllimport reference alone keeps the slot but needs no thunk.
        let mut targets = BTreeMap::new();
        for (key, &slot) in &slots {
            let name = key.strip_prefix("__imp_").context("IAT name")?;
            ensure!(required.contains(key.as_str()) || required.contains(name), "unreferenced import {name}");
            if !gc || required.contains(name) {
                targets.insert(slot as i64, key.clone());
            }
        }
        while !targets.is_empty() {
            let at = self.next_thunk()?;
            ensure!(at.is_multiple_of(16) && self.bytes(at, 2)? == [0xff, 0x25], "import thunk");
            let target = (at + 6) as i64 + i64::from(self.read::<4>(at + 2)? as i32);
            let key = targets.remove(&target).context("unexpected or duplicate thunk target")?;
            let name = key.strip_prefix("__imp_").context("IAT name")?;
            ensure!(slots.insert(name.to_owned(), at).is_none(), "ambiguous import spelling");
            self.claim(".text", at, 6)?;
        }
        slots.retain(|key, _| required.contains(key.as_str()));
        ensure!(slots.len() == required.len(), "import contract differs from COFF references");
        Ok(slots)
    }

    pub fn exports(&mut self, dll: Option<&str>, names: &BTreeSet<String>, defs: &BTreeMap<&str, usize>) -> Result<()> {
        let (dir, len) = self.dirs[0];
        if names.is_empty() {
            ensure!(dir == 0, "unexpected exports");
            return Ok(());
        }
        let n = names.len();
        ensure!(
            len >= 40
                && self.read::<4>(dir + 16)? == 1
                && self.read::<4>(dir + 20)? == n
                && self.read::<4>(dir + 24)? == n,
            "export count or ordinal base"
        );
        let address = self.read::<4>(dir + 28)?;
        let strings = self.read::<4>(dir + 32)?;
        let ordinals = self.read::<4>(dir + 36)?;
        let file = self.read::<4>(dir + 12)?;
        let dll = dll.context("exports require --dll NAME")?;
        let mut records = vec![(dir, 40), (file, dll.len() + 1), (address, n * 4), (strings, n * 4), (ordinals, n * 2)];
        for (i, name) in names.iter().enumerate() {
            let rva = self.read::<4>(address + i * 4)?;
            ensure!(
                self.read::<2>(ordinals + i * 2)? == i
                    && defs.get(name.as_str()) == Some(&rva)
                    && !(dir..dir + len).contains(&rva),
                "export target or ordinal {name}"
            );
            let string = self.read::<4>(strings + i * 4)?;
            records.push((string, name.len() + 1));
            ensure!(
                self.bytes(string, name.len())? == name.as_bytes() && self.read::<1>(string + name.len())? == 0,
                "export name {name}"
            );
        }
        ensure!(
            self.bytes(file, dll.len())? == dll.as_bytes() && self.read::<1>(file + dll.len())? == 0,
            "export DLL name"
        );
        records.sort_unstable();
        let mut cursor = dir;
        for (start, size) in records {
            ensure!(start == cursor, "export record bounds");
            cursor += size;
        }
        ensure!(cursor == dir + len, "export directory extent");
        self.claim(".rdata", dir, len)
    }

    // Apply the encoded blocks to private section buffers. The caller then
    // evaluates every original field and the TLS directory at the new base.
    pub fn rebase(&mut self, mut expected: BTreeMap<usize, u64>) -> Result<()> {
        let (mut p, len) = self.dirs[5];
        let delta = 0x1234_0000;
        self.base += delta;
        if expected.is_empty() {
            ensure!(len == 0, "unexpected base relocations");
            return Ok(());
        }
        self.claim(".reloc", p, len)?;
        let limit = p + len;
        let mut previous = 0;
        while p < limit {
            let page = self.read::<4>(p)?;
            let size = self.read::<4>(p + 4)?;
            ensure!(
                page.is_multiple_of(4096)
                    && page > previous
                    && size >= 12
                    && size.is_multiple_of(4)
                    && p + size <= limit,
                "base relocation block"
            );
            previous = page;
            for at in (p + 8..p + size).step_by(2) {
                let entry = self.read::<2>(at)?;
                if entry == 0 && at + 2 == p + size {
                    continue;
                }
                ensure!(entry >> 12 == 10, "expected DIR64");
                let site = page + (entry & 4095);
                expected.remove(&site).context("unexpected or duplicate DIR64")?;
                let value = (self.read::<8>(site)? as u64).wrapping_add(delta);
                let field = self
                    .sections
                    .values_mut()
                    .find_map(|s| s.bytes.get_mut(site.checked_sub(s.start)?..)?.get_mut(..8))
                    .context("unmapped DIR64")?;
                field.copy_from_slice(&value.to_le_bytes());
            }
            p += size;
        }
        ensure!(expected.is_empty(), "missing DIR64");
        Ok(())
    }
}
