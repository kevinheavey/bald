impl LldPattern {
    pub(crate) fn matches(&self, source: Source<'_>) -> bool {
        source.with_native_parts(|archive, member| self.matches_parts(archive, member))
    }
    fn matches_parts(&self, archive: &[u8], member: Option<&[u8]>) -> bool {
        if self.kind == 1 {
            return member.is_some() && self.pattern.matches(archive);
        }
        if self.kind == 2 && member.is_some() {
            return false;
        }
        let Some(member) = member else {
            return self.pattern.matches(archive);
        };
        if let Some(exact) = self.pattern.exact_name() {
            return exact.len() == archive.len() + member.len() + 1
                && exact.starts_with(archive)
                && exact[archive.len()] == b':'
                && &exact[archive.len() + 1..] == member;
        }
        let size = archive.len() + member.len() + 1;
        let mut stack = [0; 1024];
        let mut heap;
        let joined = if size <= stack.len() {
            &mut stack[..size]
        } else {
            heap = vec![0; size];
            &mut heap
        };
        joined[..archive.len()].copy_from_slice(archive);
        joined[archive.len()] = b':';
        joined[archive.len() + 1..].copy_from_slice(member);
        self.pattern.matches(joined)
    }
}
