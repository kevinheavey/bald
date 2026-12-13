use crate::image::Image;
use anyhow::{Context, Result, ensure};
use std::collections::{BTreeMap, BTreeSet};

impl Image {
    /// One declared provider. Resolve named imports from the command and the
    /// referenced COFF symbols, never by assuming the IAT in the image is right.
    pub fn imports(
        &mut self,
        provider: Option<&str>,
        names: &BTreeSet<String>,
        required: BTreeSet<&str>,
    ) -> Result<BTreeMap<String, usize>> {
        let mut slots = BTreeMap::new();
        ensure!(
            names.iter().map(|s| format!("__imp_{s}")).eq(required.iter().copied()),
            "import contract differs from COFF references"
        );
        let (dir, size) = self.dirs[1];
        let (iat, span) = self.dirs[12];
        if names.is_empty() {
            ensure!(provider.is_none() && dir == 0 && iat == 0, "unexpected imports");
            return Ok(slots);
        }
        ensure!(size == 40 && span == (names.len() + 1) * 8 && iat.is_multiple_of(8), "import or IAT directory extent");
        self.claim(".rdata", dir, size)?;
        ensure!(self.read::<8>(dir + 4)? == 0 && self.bytes(dir + 20, 20)? == [0; 20], "bound or unterminated imports");
        let ilt = self.read::<4>(dir)?;
        ensure!(ilt.is_multiple_of(8) && self.read::<4>(dir + 16)? == iat, "lookup or IAT start");
        self.claim(".rdata", ilt, span)?;
        self.claim(".rdata", iat, span)?;
        self.string(self.read::<4>(dir + 12)?, provider.context("missing --provider")?)?;
        ensure!(
            self.bytes(ilt, span)? == self.bytes(iat, span)? && self.read::<8>(iat + span - 8)? == 0,
            "IAT and lookup mismatch or missing terminator"
        );
        for (i, name) in names.iter().enumerate() {
            let slot = iat + i * 8;
            let hint = self.read::<8>(slot)?;
            ensure!(hint <= u32::MAX as usize && hint.is_multiple_of(2), "ordinal or invalid hint RVA");
            self.claim(".rdata", hint, 2)?;
            ensure!(self.read::<2>(hint)? == 0, "import hint {name}");
            self.string(hint + 2, name)?;
            slots.insert(format!("__imp_{name}"), slot);
        }
        Ok(slots)
    }

    pub fn thunks(&mut self, slots: &BTreeMap<String, usize>) -> Result<()> {
        for (name, &slot) in slots {
            let at = self.next_literal(".text", 0xcc)?;
            ensure!(at.is_multiple_of(16) && self.bytes(at, 2)? == [0xff, 0x25], "import thunk {name}");
            let disp = self.read::<4>(at + 2)? as i32;
            ensure!((at + 6) as i64 + i64::from(disp) == slot as i64, "thunk target {name}");
            self.claim(".text", at, 6)?;
        }
        Ok(())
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
