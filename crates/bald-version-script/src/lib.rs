//! GNU/LLD version scripts and symbol matching, including demangled C++ names.
mod exact;
mod names;
use bald_error::message;
use bald_error_core::ErrorKind;
use bald_symbol_pattern::Pattern;
use bald_version_script_lex::{ImplicitVersion, Tok, token_line, tokenize_bytes_for};
use bald_version_script_parse::{ParseError, ParsedNode, Parser};
use bald_version_wildcards::{Wildcards, any::AnyPattern};
use bstr::{BStr, BString, ByteSlice};
use exact::{ExactIndex, List};
use rustc_hash::{FxHashMap, FxHashSet};
use std::sync::Arc;
/// Symbol set for dynamic-list and export-dynamic-symbol policies.
#[derive(Debug, Clone, Default)]
pub struct DynamicList {
    lld: bool,
    explicit_input: bool,
    exact: FxHashSet<Vec<u8>>,
    globs: AnyPattern,
    all_data: bool,
    /// Whether an `extern "C++"` entry asks for demangled names.
    has_cpp: bool,
    exact_cpp: FxHashSet<Vec<u8>>,
    cpp: AnyPattern,
}
impl DynamicList {
    /// User list provenance differs from the built-in all-data filter,
    /// including when an explicit list is empty or combined with that filter.
    pub fn set_explicit_input(&mut self, explicit: bool) {
        self.explicit_input = explicit;
    }
    #[inline]
    pub fn has_explicit_input(&self) -> bool {
        self.explicit_input
    }
    /// Parse `{ name; ... };` blocks, without version tags, parents or scopes.
    pub fn parse_file(text: &str) -> bald_error_core::Result<Vec<Pattern>> {
        Self::parse_file_for::<false>(text)
    }
    pub fn parse_file_for<const LLD: bool>(text: &str) -> bald_error_core::Result<Vec<Pattern>> {
        let script = VersionScript::parse_inner::<true>(text.as_bytes(), LLD).map_err(ParseError::into_error)?;
        Ok(Arc::unwrap_or_clone(script.nodes).into_iter().flat_map(|node| node.globals).collect())
    }
    pub fn add_file(&mut self, text: &str) -> bald_error_core::Result<()> {
        self.add_file_for::<false>(text)
    }
    pub fn add_file_for<const LLD: bool>(&mut self, text: &str) -> bald_error_core::Result<()> {
        self.add_bytes_for(text.as_bytes(), LLD)
    }
    pub fn add_bytes_for(&mut self, text: &[u8], lld: bool) -> bald_error_core::Result<()> {
        let script = VersionScript::parse_inner::<true>(text, lld).map_err(ParseError::into_error)?;
        self.lld = lld;
        for node in Arc::unwrap_or_clone(script.nodes) {
            node.globals.into_iter().for_each(|pattern| self.add(pattern));
            for pattern in node.cpp_globals {
                self.has_cpp = true;
                match pattern.into_exact() {
                    Ok(name) => _ = self.exact_cpp.insert(name),
                    Err(glob) => self.cpp.push(glob),
                }
            }
        }
        Ok(())
    }
    fn add(&mut self, pattern: Pattern) {
        match pattern.into_exact() {
            Ok(name) => _ = self.exact.insert(name),
            Err(glob) => self.globs.push(glob),
        }
    }
    pub fn add_str(&mut self, pattern: &str) {
        self.add(Pattern::parse(pattern));
    }
    pub fn add_str_for(&mut self, pattern: &str, lld: bool) -> bald_error_core::Result<()> {
        self.add(if lld {
            Pattern::parse_lld(pattern).map_err(|error| message(ErrorKind::InvalidInput, error))?
        } else if bald_version_collating::needed(pattern) {
            let mut tokens = [Tok::Word(pattern.as_bytes().into())];
            bald_version_collating::normalize(&mut tokens);
            let Tok::Word(word) = &tokens[0] else { unreachable!() };
            Pattern::parse_bytes(word, false).map_err(|error| message(ErrorKind::InvalidInput, error))?
        } else {
            Pattern::parse(pattern)
        });
        self.lld = lld;
        Ok(())
    }
    pub fn add_all_data(&mut self) {
        self.all_data = true;
    }
    pub fn add_cpp_new(&mut self) {
        for prefix in ["_Znw*", "_Zna*", "_Zdl*", "_Zda*"] {
            self.add_str(prefix);
        }
    }
    pub fn add_cpp_typeinfo(&mut self) {
        for prefix in ["_ZTI*", "_ZTS*"] {
            self.add_str(prefix);
        }
    }
    pub fn matches(&self, name: &[u8], is_data: bool) -> bool {
        // Exact `foo` names `foo@@V` (GNU ld PR 34958); GNU entries also see `foo@@V` spelled out.
        let default = bald_byte_search::find(b'@', name).filter(|&at| name.get(at + 1) == Some(&b'@'));
        (self.all_data && is_data)
            || self.exact.contains(default.map_or(name, |at| &name[..at]))
            || (default.is_some() && !self.lld && self.exact.contains(name))
            || ((default.is_none() || !self.lld) && self.globs.matches(name))
            || (self.has_cpp && self.matches_cpp(name))
    }
    #[cold]
    #[inline(never)]
    fn matches_cpp(&self, name: &[u8]) -> bool {
        let demangled = bald_version_script_quoted::demangle(name, self.lld);
        self.exact_cpp.contains(&demangled) || self.cpp.matches(&demangled)
    }
}
/// One version node: `NAME { global: ...; local: ...; } PARENT;`
#[derive(Debug, Clone, Default)]
pub struct VersionNode {
    pub name: Option<BString>,
    pub parents: Vec<BString>,
    globals: Vec<Pattern>,
    locals: Vec<Pattern>,
    cpp_globals: Vec<Pattern>,
    cpp_locals: Vec<Pattern>,
    filters: [Wildcards; 4],
    listed: exact::NodeNames,
}
impl VersionNode {
    pub fn name(&self) -> Option<&BStr> {
        self.name.as_ref().map(|n| n.as_bstr())
    }
    pub fn patterns(&self, cpp: bool, local: bool) -> &[Pattern] {
        match (cpp, local) {
            (false, false) => &self.globals,
            (false, true) => &self.locals,
            (true, false) => &self.cpp_globals,
            (true, true) => &self.cpp_locals,
        }
    }
}
/// A version-script file's bytes, with the parse made while checking it when
/// that used the link's grammar.
#[derive(Debug, Clone)]
pub struct CheckedText {
    bytes: bald_script_bytes::ScriptText,
    parsed: Option<VersionScript>,
}
impl CheckedText {
    /// Borrow the exact input whose parse was checked.
    #[inline]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
    /// Parse as a whole script in the `lld` grammar.
    pub fn into_script(self, lld: bool) -> bald_error_core::Result<VersionScript> {
        match self.parsed.filter(|parsed| parsed.lld == lld) {
            Some(script) => script.finish_parse(),
            None => VersionScript::parse_bytes_with(&self.bytes, lld),
        }
    }
    /// Append as a further `lld`-grammar file of `script`.
    pub fn append_to(self, script: &mut VersionScript) -> bald_error_core::Result<()> {
        match self.parsed.filter(|parsed| parsed.lld == script.lld) {
            Some(parsed) => script.append_parsed(parsed),
            None => script.append_bytes(&self.bytes),
        }
    }
}
#[derive(Debug, Clone, Default)]
pub struct VersionScript {
    lld: bool,
    /// Shared by clones: a link copies its arguments, script included.
    nodes: Arc<Vec<VersionNode>>,
    index: names::NodeIndex,
    exact_global: ExactIndex,
    /// Exact local name to its first version node.
    exact_local: ExactIndex,
    exact_cpp_global: ExactIndex,
    exact_cpp_local: ExactIndex,
    has_exact: bool,
    has_cpp: bool,
    /// `--default-symver`'s node: the version of globals no node matches.
    default_node: Option<usize>,
    memo: GlobalMemo,
}
/// The spelling used to classify one row of a link's globals.
pub trait GlobalName {
    fn global_name(&self) -> &[u8];
}
impl GlobalName for &[u8] {
    fn global_name(&self) -> &[u8] {
        self
    }
}
/// Shared classifications: 0 unknown, 1 hidden, 2 base, 3 + node.
#[derive(Debug, Default)]
struct GlobalMemo(bald_par::Once<(usize, MemoSlots)>);
use std::sync::atomic::AtomicU32;
impl Clone for GlobalMemo {
    fn clone(&self) -> Self {
        Self::default() // entries describe one link's table
    }
}
/// Codes on fresh anonymous pages: zero with no one-thread fill (2 ms, Chrome).
/// Raw, since they are written through shared references: `MmapMut` lends `&[u8]`.
#[derive(Debug)]
struct MemoSlots(Option<memmap2::MmapRaw>);
impl MemoSlots {
    fn slots(&self) -> &[AtomicU32] {
        // SAFETY: a zeroed page-aligned mapping owned by `self`, read only as atomics.
        self.0.as_ref().map_or(&[], |map| unsafe { std::slice::from_raw_parts(map.as_mut_ptr().cast(), map.len() / 4) })
    }
}
/// An export's node or base version; hidden symbols classify as None.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportVersion {
    Base,
    Node(usize),
}
/// Each exported global's version-script node, indexed by global.
#[derive(Default)]
pub struct ExportNodes {
    nodes: Vec<u32>,
}
impl ExportNodes {
    const NONE: u32 = u32::MAX;
    /// Record that `global`, one of `globals`, is exported under `node`.
    pub fn insert(&mut self, globals: usize, global: usize, node: usize) {
        if self.nodes.is_empty() {
            self.nodes = vec![Self::NONE; globals];
        }
        self.nodes[global] = u32::try_from(node).unwrap_or(Self::NONE);
    }
    #[inline]
    pub fn get(&self, global: usize) -> Option<usize> {
        self.nodes.get(global).copied().filter(|&node| node != Self::NONE).map(|node| node as usize)
    }
}
enum MatchPolicy {
    Default,
    Explicit,
    Full,
}
impl VersionScript {
    pub fn empty(lld: bool) -> Self {
        Self { lld, ..Self::default() }
    }
    #[inline]
    pub fn nodes(&self) -> &[VersionNode] {
        &self.nodes
    }
    #[inline]
    pub fn lld(&self) -> bool {
        self.lld
    }
    pub fn parse(text: &str) -> bald_error_core::Result<VersionScript> {
        Self::parse_bytes_with(text.as_bytes(), false)
    }
    /// Parse for GNU ld or ld.lld's more permissive scope rules.
    pub fn parse_with(text: &str, lld: bool) -> bald_error_core::Result<VersionScript> {
        Self::parse_bytes_with(text.as_bytes(), lld)
    }
    pub fn parse_bytes_with(text: &[u8], lld: bool) -> bald_error_core::Result<VersionScript> {
        Self::parse_tokenized(text, Self::tokenize(text, lld).map_err(ParseError::into_error)?, lld)
    }
    pub fn merge_implicit(slot: &mut Option<Self>, body: ImplicitVersion, lld: bool) -> bald_error_core::Result<()> {
        let dialect = slot.as_ref().map_or(lld, |s| s.lld);
        let (text, tokens) = body.into_parts_for(dialect).map_err(|e| message(ErrorKind::InvalidInput, e))?;
        match slot {
            Some(version) => version.append_tokenized(&text, tokens),
            None => Self::parse_tokenized(&text, tokens, dialect).map(|v| *slot = Some(v)),
        }
    }
    /// Reuse tokens checked before an implicit script expands its INPUTs.
    pub fn parse_tokenized(text: &[u8], tokens: Vec<Tok>, lld: bool) -> bald_error_core::Result<VersionScript> {
        Self::parse_tokens(text, tokens, false, lld).map_err(ParseError::into_error)?.finish_parse()
    }
    fn finish_parse(self) -> bald_error_core::Result<Self> {
        self.validate_anonymous().and_then(|()| self.validate()).map_err(ParseError::into_error)?;
        Ok(self)
    }
    /// Check grammar before merging; validate node policy after combining.
    pub fn check_syntax(text: &str) -> bald_error_core::Result<()> {
        Self::check_syntax_bytes(text.as_bytes())
    }
    pub fn check_syntax_bytes(text: &[u8]) -> bald_error_core::Result<()> {
        Self::parse_inner::<false>(text, false)
            .or_else(|_| Self::parse_inner::<false>(text, true))
            .map(drop)
            .map_err(ParseError::into_error)
    }
    /// [`Self::check_syntax_bytes`], keeping the parse when the link's own
    /// grammar accepts the file so that the merge need not parse it again.
    pub fn check_syntax_owned(
        bytes: impl Into<bald_script_bytes::ScriptText>,
        lld: bool,
    ) -> bald_error_core::Result<CheckedText> {
        let bytes = bytes.into();
        // A mapped script outlives its patterns' names, which can stay in it.
        let parsed = match Self::parse_kept(&bytes, lld) {
            Ok(script) => Some(script),
            Err(own) => match Self::parse_inner::<false>(&bytes, !lld) {
                Ok(_) => None,
                // Both grammars reject it: report LLD's error, as the check does.
                Err(other) => {
                    let error = if lld { own } else { other };
                    return Err(error.into_error());
                }
            },
        };
        Ok(CheckedText { bytes, parsed })
    }
    /// GNU checks anonymous nodes, names, preceding parents and pattern scope.
    fn validate_anonymous(&self) -> Result<(), ParseError> {
        if self.nodes.len() > 1 && self.nodes.iter().any(|node| node.name.is_none()) {
            return Err("anonymous version tag cannot be combined with other version tags".into());
        }
        Ok(())
    }
    fn validate(&self) -> Result<(), ParseError> {
        // LLD 23 accepts repeated tags and forward parent dependencies too.
        if self.lld {
            return Ok(());
        }
        self.validate_anonymous()?;
        // Validate dependencies in linear time, including large scripts.
        let mut earlier: FxHashSet<&BStr> = FxHashSet::default();
        for node in self.nodes.iter() {
            if let Some(name) = node.name().filter(|name| earlier.contains(name)) {
                return Err(format!("duplicate version tag `{name}'").into());
            }
            for parent in &node.parents {
                if !earlier.contains(parent.as_bstr()) {
                    return Err(format!("unable to find version dependency `{parent}'").into());
                }
            }
            earlier.extend(node.name());
        }
        // A pattern's identity: its text, wildcard-ness and language. GNU ld
        // compares each node with the nodes before it, so a name may be
        // both global and local within one node, but not across two.
        let key = |pattern: &Pattern, cpp: bool| (pattern.expression_bytes().into_owned(), pattern.is_wildcard(), cpp);
        let mut locals: FxHashMap<_, (usize, usize)> = FxHashMap::default();
        for (index, node) in self.nodes.iter().enumerate() {
            let patterns =
                (node.locals.iter().map(|p| key(p, false))).chain(node.cpp_locals.iter().map(|p| key(p, true)));
            for pattern in patterns {
                locals.entry(pattern).or_insert((index, index)).1 = index;
            }
        }
        for (index, node) in self.nodes.iter().enumerate() {
            let patterns = (node.globals.iter().map(|p| (p, false))).chain(node.cpp_globals.iter().map(|p| (p, true)));
            for (pattern, cpp) in patterns {
                if locals.get(&key(pattern, cpp)).is_some_and(|&(first, last)| first != index || last != index) {
                    return Err(
                        format!("duplicate expression `{}' in version information", pattern.expression()).into()
                    );
                }
            }
        }
        Ok(())
    }
    /// Keep names in the mapping when the script was large enough to map.
    fn parse_kept(text: &bald_script_bytes::ScriptText, lld: bool) -> Result<VersionScript, ParseError> {
        let bald_script_bytes::ScriptText::Mapped(map) = text else {
            return Self::parse_inner::<false>(text, lld);
        };
        let script = bald_symbol_pattern::text::Segment::new(map.clone());
        if let Some((globals, locals)) = bald_version_script_lex::export_list::parse(&script, lld) {
            let filters = [&[][..], &locals, &[], &[]].map(Wildcards::new); // Exact globals need no filter.
            return Ok(Self::indexed(vec![VersionNode { globals, locals, filters, ..Default::default() }], lld));
        }
        let tokens = bald_version_script_lex::tokenize_shared(&script, lld)
            .map_err(|error| ParseError::from(error).at_line(token_line(text, lld, usize::MAX)))?;
        Self::parse_tokens(text, tokens, false, lld)
    }
    fn parse_inner<const DYNAMIC_LIST: bool>(text: &[u8], lld: bool) -> Result<VersionScript, ParseError> {
        Self::parse_tokens(text, Self::tokenize(text, lld)?, DYNAMIC_LIST, lld)
    }
    fn tokenize(text: &[u8], lld: bool) -> Result<Vec<Tok>, ParseError> {
        tokenize_bytes_for(text, lld)
            .map_err(|error| ParseError::from(error).at_line(token_line(text, lld, usize::MAX)))
    }
    fn parse_tokens(
        text: &[u8],
        mut toks: Vec<Tok>,
        dynamic_list: bool,
        lld: bool,
    ) -> Result<VersionScript, ParseError> {
        if !lld && bald_version_collating::needed_bytes(text) {
            bald_version_collating::normalize(&mut toks);
        }
        let toks = bald_version_script_exact::ExactWords::new(&mut toks, lld);
        let mut p = Parser::new(toks, dynamic_list, lld);
        let mut nodes = Vec::new();
        while p.peek().is_some() {
            let ParsedNode { name, parents, globals, locals, cpp_globals, cpp_locals } = p.node().map_err(|error| {
                // Section export entries come without a text.
                if text.is_empty() { error } else { error.at_line(token_line(text, lld, p.position())) }
            })?;
            let filters = [
                Wildcards::new(&globals),
                Wildcards::new(&locals),
                Wildcards::new(&cpp_globals),
                Wildcards::new(&cpp_locals),
            ];
            let listed = Default::default();
            nodes.push(VersionNode { name, parents, globals, locals, cpp_globals, cpp_locals, filters, listed });
            if dynamic_list && lld && p.peek().is_some() {
                let error = ParseError::from("expected EOF after dynamic list");
                return Err(error.at_line(token_line(text, lld, p.position())));
            }
        }
        if nodes.is_empty() {
            return Err("empty version script".into());
        }
        Ok(Self::indexed(nodes, lld))
    }
    fn indexed(nodes: Vec<VersionNode>, lld: bool) -> Self {
        // Index exact patterns, with the first node winning; anonymous nodes
        // come first.
        let order: Vec<usize> = (0..nodes.len())
            .filter(|&i| nodes[i].name.is_none())
            .chain((0..nodes.len()).filter(|&i| nodes[i].name.is_some()))
            .collect();
        let index = |cpp, local| ExactIndex::build(&nodes, List { cpp, local }, &order);
        let (exact_global, exact_local) = (index(false, false), index(false, true));
        let (exact_cpp_global, exact_cpp_local) = (index(true, false), index(true, true));
        let has_cpp = nodes.iter().any(|n| !n.cpp_globals.is_empty() || !n.cpp_locals.is_empty());
        VersionScript {
            lld,
            has_exact: !(exact_global.is_empty()
                && exact_local.is_empty()
                && exact_cpp_global.is_empty()
                && exact_cpp_local.is_empty()),
            index: names::NodeIndex::build(&nodes),
            nodes: Arc::new(nodes),
            exact_global,
            exact_local,
            exact_cpp_global,
            exact_cpp_local,
            has_cpp,
            default_node: None,
            memo: GlobalMemo::default(),
        }
    }
    /// Append an input script's VERSION nodes, including dependencies on earlier nodes.
    pub fn append_text(&mut self, text: &str) -> bald_error_core::Result<()> {
        self.append_bytes(text.as_bytes())
    }
    pub fn append_bytes(&mut self, text: &[u8]) -> bald_error_core::Result<()> {
        let tokens = Self::tokenize(text, self.lld).map_err(ParseError::into_error)?;
        self.append_tokenized(text, tokens)
    }
    /// Append already checked implicit VERSION tokens, preserving merge order.
    pub fn append_tokenized(&mut self, text: &[u8], tokens: Vec<Tok>) -> bald_error_core::Result<()> {
        let extra = Self::parse_tokens(text, tokens, false, self.lld).map_err(ParseError::into_error)?;
        self.append_parsed(extra)
    }
    fn append_parsed(&mut self, extra: VersionScript) -> bald_error_core::Result<()> {
        extra.validate_anonymous().map_err(ParseError::into_error)?;
        let default_node = self.default_node;
        let mut nodes = Arc::unwrap_or_clone(std::mem::take(&mut self.nodes));
        nodes.extend(Arc::unwrap_or_clone(extra.nodes));
        *self = Self { default_node, ..Self::indexed(nodes, self.lld) };
        self.validate().map_err(ParseError::into_error)
    }
    /// Section export entries are patterns, independent of script lexer syntax.
    pub fn append_export_patterns(&mut self, version: &[u8], names: Vec<Vec<u8>>) -> bald_error_core::Result<()> {
        // As in GNU ld, an empty version makes the node anonymous.
        let mut tokens = if version.is_empty() { Vec::new() } else { vec![Tok::Word(version.into())] };
        tokens.push(Tok::LBrace);
        if !names.is_empty() {
            tokens.extend([Tok::Word(b"global".as_slice().into()), Tok::Colon]);
            for name in names {
                tokens.extend([Tok::Word(name.into()), Tok::Semi]);
            }
        }
        tokens.extend([
            Tok::Word(b"local".as_slice().into()),
            Tok::Colon,
            Tok::Word(b"*".as_slice().into()),
            Tok::Semi,
            Tok::RBrace,
            Tok::Semi,
        ]);
        if !self.lld {
            bald_version_collating::normalize(&mut tokens);
        }
        self.append_tokenized(b"", tokens)
    }
    pub fn has_named_version(&self) -> bool {
        self.nodes.iter().any(|n| n.name.is_some())
    }
    /// The first node that declares the version `name`.
    pub fn node_named(&self, name: &[u8]) -> Option<usize> {
        self.index.named(&self.nodes, name)
    }
    /// Whether the script itself, not `--default-symver`, declares `name`.
    pub fn declares(&self, name: &[u8]) -> bool {
        self.node_named(name).is_some_and(|index| {
            self.default_node != Some(index)
                || self.nodes[index + 1..].iter().any(|node| node.name().is_some_and(|own| own == name))
        })
    }
    /// First node listing `name` as an exact global pattern.
    pub fn exact_global_node(&self, name: &[u8]) -> Option<usize> {
        self.exact_global.get(&self.nodes, List { cpp: false, local: false }, name)
    }
    /// Resolve a defined global's fate: `Some` if the symbol is exported,
    /// distinguishing the base version from a named script node; `None` if it
    /// is local/hidden.
    ///
    /// Exact matches choose the first node across raw/C++ names and scopes.
    /// Globals win ties within named nodes; LLD anonymous nodes prefer locals.
    /// Exact matches precede non-catch-all global wildcards, non-catch-all
    /// local wildcards, `global: *`, and finally `local: *`. For matching
    /// non-catch-all global wildcards, the last node wins; wildcard textual
    /// specificity is not considered.
    ///
    /// A `.symver` name (`base@VER`, `base@@VER`) is matched only against the
    /// node naming VER: see [`Self::classify_versioned`].
    pub fn classify(&self, name: &[u8]) -> Option<ExportVersion> {
        self.classify_with(name, false, MatchPolicy::Default)
    }
    /// Whether `classify` reads only the name's bytes, cheaply enough to run
    /// on every defined global at parse: no C++ patterns to demangle for.
    pub fn classifies_by_name(&self) -> bool {
        !self.has_cpp
    }
    /// `classify` as a nonzero code: 1 hidden, 2 base, 3 + node. `accelerate`
    /// builds the shared searcher of many wildcards, for a link of many names.
    pub fn class_code(&self, name: &[u8], accelerate: bool) -> u32 {
        Self::encode_class(self.classify_with(name, accelerate, MatchPolicy::Default))
    }
    /// Classify only names explicitly matched by the script.
    pub fn classify_explicit(&self, name: &[u8], accelerate: bool) -> Option<ExportVersion> {
        self.classify_with(name, accelerate, MatchPolicy::Explicit)
    }
    /// Match the complete spelling across the whole script, including @ suffixes.
    pub fn classify_full(&self, name: &[u8]) -> Option<ExportVersion> {
        self.classify_with(name, false, MatchPolicy::Full)
    }
    fn classify_with(&self, name: &[u8], accelerate: bool, policy: MatchPolicy) -> Option<ExportVersion> {
        // One search serves both symbol-version checks below.
        let at = if matches!(policy, MatchPolicy::Full) { None } else { bald_byte_search::find(b'@', name) };
        if let Some(at) = at {
            let version = name[at + 1..].strip_prefix(b"@");
            let default = version.is_some();
            let version = version.unwrap_or(&name[at + 1..]);
            if let Some(classification) = self.classify_versioned(&name[..at], version, default) {
                return classification;
            }
        }
        let demangled = self.demangle(name);
        // Wildcard-only scripts need none of the exact precedence work.
        if self.has_exact {
            let raw_global = self.exact_global.get(&self.nodes, List { cpp: false, local: false }, name);
            let raw_local = self.exact_local_node(name);
            let cpp_global = demangled
                .as_deref()
                .and_then(|name| self.exact_cpp_global.get(&self.nodes, List { cpp: true, local: false }, name));
            let cpp_local = demangled
                .as_deref()
                .and_then(|name| self.exact_cpp_local.get(&self.nodes, List { cpp: true, local: true }, name));
            if self.lld && [raw_local, cpp_local].into_iter().flatten().any(|i| self.nodes[i].name.is_none()) {
                return None;
            }
            if let Some((node, local)) = [
                raw_global.map(|node| (node, false)),
                raw_local.map(|node| (node, true)),
                cpp_global.map(|node| (node, false)),
                cpp_local.map(|node| (node, true)),
            ]
            .into_iter()
            .flatten()
            .min_by_key(|&(node, local)| (self.lld && self.nodes[node].name.is_some(), node, local))
            {
                return (!local).then_some(ExportVersion::Node(node));
            }
        }
        if at.is_some() {
            return Some(ExportVersion::Base);
        }
        // GNU treats bare `*` as a deferred catch-all. Any other matching
        // global wildcard beats any matching local wildcard; if only the two
        // catch-alls match, global wins. The last non-star global match owns
        // the version.
        // Anonymous definitions occupy VER_NDX_GLOBAL, before named nodes, whatever file
        // each came from; LLD ranks them all alike, so a global wildcard beats a local one.
        let rank = |i: usize| if self.lld { self.nodes[i].name.as_ref().map_or(0, |_| i + 1) } else { i };
        let later = |old: Option<usize>, i: usize| old.is_none_or(|old| rank(i) >= rank(old));
        let mut global = None;
        let mut local = None;
        let mut star_global = None;
        let mut star_local = None;
        let demangled = demangled.as_deref();
        for &i in self.index.wildcards.iter() {
            let node = &self.nodes[i];
            for (globals, locals, name, filters) in [
                (&node.globals, &node.locals, Some(name), &node.filters[..2]),
                (&node.cpp_globals, &node.cpp_locals, demangled, &node.filters[2..]),
            ] {
                let Some(name) = name else {
                    continue;
                };
                let (specific, star) = filters[0].matches(globals, name, accelerate);
                if specific && later(global, i) {
                    global = Some(i);
                }
                if star && later(star_global, i) {
                    star_global = Some(i);
                }
                let (specific, star) = filters[1].matches(locals, name, accelerate);
                if specific && later(local, i) {
                    local = Some(i);
                }
                if star && later(star_local, i) {
                    star_local = Some(i);
                }
            }
        }
        // LLD applies specific wildcards in node order, with globals winning
        // within a node. Bare stars retain their lower-priority fallback.
        if self.lld && global.zip(local).is_some_and(|(g, l)| rank(l) > rank(g)) {
            return None;
        }
        // So do their bare stars: the last node's wins.
        let lld_star_local = |g| self.lld && star_local.is_some_and(|l| rank(l) > rank(g));
        if let Some(i) = global.or(star_global.filter(|&g| local.is_none() && !lld_star_local(g))) {
            return Some(ExportVersion::Node(i));
        }
        if local.is_some() || star_local.is_some() {
            return None;
        }
        if matches!(policy, MatchPolicy::Explicit) {
            return None;
        }
        // Matched nothing: default is to export (ld keeps unmatched globals
        // visible unless a `local: *` says otherwise).
        Some(self.default_node.map_or(ExportVersion::Base, ExportVersion::Node))
    }
    /// The `--default-symver` node, if any: what unversioned exports take.
    pub fn default_node(&self) -> Option<usize> {
        self.default_node
    }
    /// The fate of a `.symver` definition `base@version` (`base@@version`
    /// when `default`), or `None` when no node is named `version` (an error
    /// in a shared library). GNU ld matches the base name against that node
    /// alone: its `global:` patterns keep the symbol, and only failing those
    /// may its `local:` ones hide it. Patterns in other nodes — a `local: *`
    /// beside the exports — never reach it.
    pub fn classify_versioned(&self, base: &[u8], version: &[u8], default: bool) -> Option<Option<ExportVersion>> {
        let index = self.node_named(version)?;
        let node = &self.nodes[index];
        let demangled = self.demangle(base);
        let demangled = demangled.as_deref();
        let named = |local| {
            self.node_lists(index, List { cpp: false, local }, base)
                || demangled.is_some_and(|name| self.node_lists(index, List { cpp: true, local }, name))
        };
        let node_version = Some(ExportVersion::Node(index));
        if self.lld && default {
            // LLD files `base@@version` under `base`, which only an exact
            // `local:` of any node takes; versions in names beat `global:`.
            let hidden = self.exact_local_node(base).is_some()
                || demangled.is_some_and(|name| {
                    self.exact_cpp_local.get(&self.nodes, List { cpp: true, local: true }, name).is_some()
                });
            return Some(node_version.filter(|_| !hidden));
        }
        // An exact name outranks a wildcard (GNU ld PR 34268): `global: *;
        // local: foo;` hides foo@V.
        if named(false) {
            return Some(node_version);
        }
        if named(true) {
            return Some(None);
        }
        // Whether a wildcard matches, and whether a bare `*` is there.
        let wildcard = |local| {
            let list = |cpp, name| {
                let patterns = node.patterns(cpp, local);
                node.filters[2 * usize::from(cpp) + usize::from(local)].matches(patterns, name, false)
            };
            let (plain, cpp) = (list(false, base), demangled.map_or((false, false), |name| list(true, name)));
            (plain.0 || cpp.0, plain.1 || cpp.1)
        };
        let (global, star_global) = wildcard(false);
        if global || (star_global && !self.lld) {
            return Some(node_version);
        }
        let (local, star_local) = wildcard(true);
        // LLD tries a bare `*` last, in either scope.
        let hidden = local || (star_local && !star_global);
        Some(node_version.filter(|_| !hidden))
    }
    /// Whether node `index` itself lists `name` as an exact pattern of `list`.
    fn node_lists(&self, index: usize, list: List, name: &[u8]) -> bool {
        let names = match (list.cpp, list.local) {
            (false, false) => &self.exact_global,
            (false, true) => &self.exact_local,
            (true, false) => &self.exact_cpp_global,
            (true, true) => &self.exact_cpp_local,
        };
        // Usually one node lists a name; past an earlier owner, ask this node.
        names.get(&self.nodes, list, name).is_some_and(|owner| {
            let node = &self.nodes[index];
            owner == index || node.listed.contains(list, node.patterns(list.cpp, list.local), name)
        })
    }
    /// The first node whose `local:` list names `name` literally.
    pub fn exact_local_node(&self, name: &[u8]) -> Option<usize> {
        self.exact_local.get(&self.nodes, List { cpp: false, local: true }, name)
    }
    /// Whether a node lists `name` literally, spelled as it is or, among its C++ names, demangled.
    pub fn lists(&self, name: &[u8]) -> bool {
        let cpp = |list, index: &ExactIndex| {
            self.demangle(name).is_some_and(|name| index.get(&self.nodes, list, &name).is_some())
        };
        self.exact_global_node(name).is_some()
            || self.exact_local_node(name).is_some()
            || cpp(List { cpp: true, local: false }, &self.exact_cpp_global)
            || cpp(List { cpp: true, local: true }, &self.exact_cpp_local)
    }
    /// C++ match spelling: frontend demangling, or original bytes on failure.
    /// Thus `extern "C++" { main; }` still matches `main`.
    fn demangle(&self, name: &[u8]) -> Option<Vec<u8>> {
        self.has_cpp.then(|| {
            (if self.lld { bald_demangle::llvm(name) } else { bald_demangle::gnu(name) })
                .map_or_else(|| name.to_vec(), String::into_bytes)
        })
    }
    /// First exact assignment's node name, for duplicate-assignment warnings.
    pub fn first_exact_version(&self, name: &[u8]) -> Option<&BStr> {
        self.nodes.get(self.exact_global.get(&self.nodes, List { cpp: false, local: false }, name)?)?.name()
    }
    /// Every exact `global:` name with its node's version name, for
    /// `--no-undefined-version`, and whether a plain definition of the name
    /// takes this node's version (the first node listing it does). Glob
    /// patterns are exempt by GNU semantics — they may match nothing.
    pub fn exact_globals(&self) -> impl Iterator<Item = (&[u8], Option<&BStr>, bool)> {
        (self.nodes.iter().enumerate())
            .flat_map(move |(node, n)| (0..n.globals.len()).filter_map(move |pattern| self.exact_global(node, pattern)))
    }
    /// `exact_globals`' entry for one `global:` pattern of one node, so a
    /// caller can walk a large script's patterns in parallel.
    pub fn exact_global(&self, node: usize, pattern: usize) -> Option<(&[u8], Option<&BStr>, bool)> {
        let n = &self.nodes[node];
        let name = n.globals[pattern].exact_name()?;
        let first = self.exact_global.get(&self.nodes, List { cpp: false, local: false }, name) == Some(node);
        Some((name, n.name(), first))
    }
    /// How many `global:` patterns node `node` lists.
    pub fn global_count(&self, node: usize) -> usize {
        self.nodes[node].globals.len()
    }
}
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
        let zeroed =
            || (key, MemoSlots((bytes != 0).then(|| memmap2::MmapMut::map_anon(bytes).ok()).flatten().map(Into::into)));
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
        self.index = names::NodeIndex::build(&self.nodes);
        self.exact_global.shift_nodes();
        self.exact_cpp_global.shift_nodes();
        self.exact_local.shift_nodes();
        self.exact_cpp_local.shift_nodes();
        self.default_node = Some(0);
        self.memo = GlobalMemo::default();
        self
    }
}
#[cfg(test)]
#[test]
fn small_links_do_not_construct_a_shared_searcher() {
    let patterns = (0..8).map(|i| format!("*anchor_{i}*;")).collect::<String>();
    let script = crate::VersionScript::parse(&format!("{{ global: {patterns} local: *; }};")).unwrap();
    let expected = script.classify(b"anchor_7");
    assert!(expected.is_some());
    let classify = |count| script.classify_global::<false>(&vec![b"anchor_7".as_slice(); count], 0);
    for count in [8, 4095] {
        assert_eq!(classify(count), expected);
        assert!(!script.nodes[0].filters[0].has_shared_searcher());
    }
    assert_eq!(classify(4096), expected);
    assert!(script.nodes[0].filters[0].has_shared_searcher());
}
