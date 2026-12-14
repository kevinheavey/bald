impl VersionScript {
    /// Classify the global at `index`, filling a vacant slot only for a writer.
    /// The table's allocation, order and names must remain stable for the link.
    /// A clone of the script starts with a fresh memo for a different link.
    ///
    /// ```compile_fail,E0061
    /// let script = bald_version_script::VersionScript::default();
    /// let globals = [b"a".as_slice(), b"b".as_slice()];
    /// script.classify_global::<true>(&globals, 0, globals[1]);
    /// ```
    pub fn classify_global<const REMEMBER: bool>(
        &self,
        globals: &[impl GlobalName],
        index: usize,
    ) -> Option<ExportVersion> {
        // Only a miss needs to touch the name. Amortize the shared searcher
        // over large tables.
        let classify = || self.classify_with(globals[index].global_name(), globals.len() >= 4096, MatchPolicy::Default);
        let key = globals.as_ptr() as usize;
        let bytes = globals.len() * 4;
        let zeroed = || (key, MemoSlots((bytes != 0).then(|| memmap2::MmapMut::map_anon(bytes).ok()).flatten()));
        let memo = REMEMBER.then(|| self.memo.0.get_or_init(zeroed)).or(self.memo.0.get());
        let memo = memo.filter(|m| m.0 == key && m.1.slots().len() == globals.len());
        let Some(slot) = memo.and_then(|m| m.1.slots().get(index)) else {
            return classify();
        };
        if let Some(version) = Self::decode_class(slot.load(std::sync::atomic::Ordering::Relaxed)) {
            return version;
        }
        let version = classify();
        if REMEMBER {
            slot.store(Self::encode_class(version), std::sync::atomic::Ordering::Relaxed);
        }
        version
    }
    fn encode_class(version: Option<ExportVersion>) -> u32 {
        match version {
            None => 1,
            Some(ExportVersion::Base) => 2,
            Some(ExportVersion::Node(node)) => u32::try_from(node + 3).unwrap_or(0),
        }
    }
    /// A `class_code`, or `None` for 0 (unknown).
    pub fn decode_class(code: u32) -> Option<Option<ExportVersion>> {
        match code {
            0 => None,
            1 => Some(None),
            2 => Some(Some(ExportVersion::Base)),
            node => Some(Some(ExportVersion::Node(node as usize - 3))),
        }
    }
    /// Insert the soname's default version before script nodes, as GNU ld numbers it.
    /// It has no patterns; unmatched globals use it instead of the base version.
    pub fn with_default_version(mut self, name: &str) -> VersionScript {
        Arc::make_mut(&mut self.nodes).insert(0, VersionNode { name: Some(name.into()), ..VersionNode::default() });
        self.exact_global.shift_nodes();
        self.exact_cpp_global.shift_nodes();
        self.exact_local.shift_nodes();
        self.exact_cpp_local.shift_nodes();
        self.default_node = Some(0);
        self.memo = GlobalMemo::default();
        self
    }
}
