{
    let mut used = vec![false; self.bytes.len() / self.block_size];
    for (page, mark) in used.iter_mut().enumerate() {
        *mark = page == 0 || matches!(page % self.block_size, 1 | 2);
    }
    let mut claim = |page: usize| -> Option<()> {
        let mark = used.get_mut(page)?;
        if *mark {
            return None;
        }
        *mark = true;
        Some(())
    };
    let map = u32_at(self.bytes, 52).ok()? as usize;
    claim(map)?;
    let size = u32_at(self.bytes, 44).ok()? as usize;
    for i in 0..size.div_ceil(self.block_size) {
        claim(u32_at(self.bytes, map * self.block_size + i * 4).ok()? as usize)?;
    }
    for stream in &self.streams {
        let Some((_, pages)) = stream else { continue };
        for &page in pages {
            claim(page as usize)?;
        }
    }
    Some(())
}
