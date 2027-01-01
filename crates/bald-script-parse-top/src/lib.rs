use bald_script_decls::{Insert, MemoryAttributes, MemoryRegion};
use bald_script_parse_directives::{
    parse_extern, parse_ld_feature, parse_no_cross_refs, parse_output_arch, parse_output_format, parse_phdrs,
    parse_target,
};
use bald_script_parse_expr::{AssignmentOrName, ExprParser, ProvideKind};
use bald_script_parse_state::{Acc, InputTarget, Parser, Result, SectionsSeen};
use bald_script_sections::{Command, OutputSection, SecCommand};
use bald_script_types::ScriptInput;
#[derive(Clone, Copy, PartialEq, Eq)]
enum HeaderOption {
    At,
    Align,
    AlignWithInput,
    Subalign,
    ReadOnly,
    Writable,
    Special,
}
#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
enum HeaderStage {
    #[default]
    Start,
    At,
    Align,
    Subalign,
    Constraint,
    LldWritable,
}

impl HeaderOption {
    fn stage(self, lld: bool) -> HeaderStage {
        match self {
            Self::At => HeaderStage::At,
            Self::Align | Self::AlignWithInput => HeaderStage::Align,
            Self::Subalign => HeaderStage::Subalign,
            Self::Writable if lld => HeaderStage::LldWritable,
            Self::ReadOnly | Self::Writable | Self::Special => HeaderStage::Constraint,
        }
    }
}
pub trait TopParser {
    fn script_into(&mut self, acc: &mut Acc) -> Result<()>;
    fn include(
        &mut self,
        path: &std::path::Path,
        parse: impl FnOnce(&mut Parser<'_>, &mut Acc) -> Result<()>,
        acc: &mut Acc,
    ) -> Result<()>;
    fn braced_text(&mut self) -> Result<Vec<u8>>;
    fn file_group(&mut self, out: &mut Vec<ScriptInput>) -> Result<()>;
    fn sections_body_until_eof(&mut self, out: &mut Vec<Command>) -> Result<()>;
    fn sections_body(&mut self, out: &mut Vec<Command>) -> Result<()>;
    fn overlay_command(&mut self, out: &mut Vec<Command>) -> Result<()>;
    fn section_contents(&mut self, sec: &mut OutputSection) -> Result<()>;
    fn output_section_body(&mut self, name: bald_script_name::Name) -> Result<OutputSection>;
    fn output_section(&mut self, name: bald_script_name::Name) -> Result<OutputSection>;
}
impl<'a> TopParser for Parser<'a> {
    fn script_into(&mut self, acc: &mut Acc) -> Result<()> {
        loop {
            let quoted = self.script_name_is_quoted();
            if self.eof() {
                break;
            }
            if self.eat(";") {
                continue;
            }
            let save = self.pos;
            let raw_command = self.command_bytes()?;
            let command = std::str::from_utf8(raw_command).unwrap_or("");
            if quoted
                || !matches!(
                    command,
                    "ASSERT"
                        | "ENTRY"
                        | "EXTERN"
                        | "GROUP"
                        | "INCLUDE"
                        | "INPUT"
                        | "MEMORY"
                        | "NOCROSSREFS"
                        | "NOCROSSREFS_TO"
                        | "OUTPUT"
                        | "OUTPUT_ARCH"
                        | "OUTPUT_FORMAT"
                        | "PHDRS"
                        | "REGION_ALIAS"
                        | "SEARCH_DIR"
                        | "SECTIONS"
                        | "TARGET"
                        | "VERSION"
                )
            {
                let end = self.pos;
                self.pos = save;
                if let Some(a) = self.lld_assignment()? {
                    acc.commands.push(Command::Assign(a));
                    continue;
                }
                self.pos = end;
            }
            match if quoted { "" } else { command } {
                "SECTIONS" => {
                    self.script_name_is_quoted();
                    self.expect("{")?;
                    if acc.sections == SectionsSeen::None {
                        acc.sections = SectionsSeen::Inserting;
                    }
                    let start = acc.commands.len();
                    self.sections_body(&mut acc.commands)?;
                    // LLD recognizes INSERT only as the immediate SECTIONS trailer.
                    if self.st.lld && self.eat("INSERT") {
                        parse_insert(self, acc, start)?;
                    } else {
                        acc.sections = SectionsSeen::Replacing;
                    }
                }
                // lld's: descriptions that replace SECTIONS' own of the same
                // name, or join the built-in layout when there is none.
                "OVERWRITE_SECTIONS" if self.st.lld => {
                    self.expect("{")?;
                    let mut commands = Vec::new();
                    self.sections_body(&mut commands)?;
                    for command in commands {
                        if !matches!(command, Command::Output(_) | Command::Discard(_)) {
                            return Err("OVERWRITE_SECTIONS takes output section \
                                        descriptions, nothing else"
                                .into());
                        };
                        acc.overwrite.push(command);
                    }
                }
                "ENTRY" => {
                    entry_command(self)?;
                }
                "INPUT" => {
                    self.file_group(&mut acc.script.inputs)?;
                    acc.script.input_command_ends.resize(acc.script.inputs.len(), acc.commands.len());
                }
                "GROUP" => {
                    let inputs = &mut acc.script.inputs;
                    let (start, last) = (inputs.len(), inputs.iter().map(|input| input.group).max());
                    let group = last.unwrap_or(0).checked_add(1).ok_or("too many groups in a linker script")?;
                    self.file_group(inputs)?;
                    inputs[start..].iter_mut().for_each(|input| input.group = group);
                    acc.script.input_command_ends.resize(acc.script.inputs.len(), acc.commands.len());
                }
                "SEARCH_DIR" => {
                    self.expect("(")?;
                    let dir = self.script_filename()?;
                    if let Some(dirs) = &self.st.search_dirs {
                        dirs.borrow_mut().push(dir.clone());
                    }
                    acc.script.search_dirs.push(dir);
                    self.st.search_dir_count += 1;
                    self.expect(")")?;
                }
                "HLL" | "SYSLIB" if !self.st.lld => {
                    self.expect("(")?;
                    while !self.eat(")") {
                        self.file_word()?;
                        self.eat(",");
                    }
                }
                "MAP" if !self.st.lld => {
                    self.expect("(")?;
                    self.file_word()?;
                    self.expect(")")?;
                }
                "FLOAT" | "NOFLOAT" if !self.st.lld => {}
                "OUTPUT_FORMAT" => parse_output_format(self, acc)?,
                "OUTPUT" => {
                    self.expect("(")?;
                    acc.script.set_output(self.file_word()?);
                    self.expect(")")?;
                }
                "STARTUP" => {
                    if self.st.lld {
                        return Err("unknown directive: STARTUP".into());
                    }
                    if acc.script.startup.is_some() {
                        return Err("multiple STARTUP files".into());
                    }
                    self.expect("(")?;
                    acc.script.startup = Some(self.file_word()?);
                    self.expect(")")?;
                }
                "EXTERN" => parse_extern(self, acc)?,
                // Allocate common symbols even in a relocatable link.
                "FORCE_COMMON_ALLOCATION" if !self.st.lld => {
                    acc.script.force_common = true;
                    self.eat(";");
                }
                // Merge section groups' members like ordinary sections under
                // -r; a final link does that anyway.
                "FORCE_GROUP_ALLOCATION" if !self.st.lld => {
                    acc.script.force_group_allocation = true;
                    self.eat(";");
                }
                "LD_FEATURE" if !self.st.lld => {
                    acc.sane_expr |= parse_ld_feature(self)?;
                }
                // The opposite: leave them for whoever loads the library.
                "INHIBIT_COMMON_ALLOCATION" if !self.st.lld => {
                    acc.script.inhibit_common = true;
                    self.eat(";");
                }
                // The architecture still comes from the objects, but the
                // script's declaration constrains it. Applying a script for
                // another target is a semantic error, not information to
                // discard.
                "OUTPUT_ARCH" => parse_output_arch(self, acc)?,
                // How the files INPUT and GROUP name next are read, as `-b`
                // says on the command line: `binary` wraps each in an
                // object, an ELF name (or `default`) reads them as ELF again.
                "TARGET" => parse_target(self, acc)?,
                "NOCROSSREFS" | "NOCROSSREFS_TO" => parse_no_cross_refs(self, acc, command == "NOCROSSREFS_TO")?,
                "ASSERT" => {
                    let (e, msg) = self.assert_call()?;
                    acc.commands.push(Command::Assert(e, msg));
                    self.eat(";");
                }
                "INSERT" if !self.st.lld => parse_insert(self, acc, 0)?,
                "MEMORY" => parse_memory(self, acc)?,
                "PHDRS" => parse_phdrs(self, acc)?,
                "INCLUDE" => parse_top_include(self, acc)?,
                "REGION_ALIAS" => parse_region_alias(self, acc)?,
                "OVERLAY" => {
                    return Err("OVERLAY belongs inside a SECTIONS command".into());
                }
                // `VERSION { ... }`: the same grammar `--version-script`
                // takes, so the text goes straight to that parser.
                "VERSION" => {
                    let text = self.braced_text()?;
                    acc.script.version.push(text);
                }
                keyword if let Some(kind) = ProvideKind::of(keyword) => {
                    let a = self.provide_call(kind)?;
                    acc.commands.push(Command::Assign(a));
                    self.assignment_end()?;
                }
                _ => parse_top_assignment(self, acc, save, command)?,
            }
        }
        Ok(())
    }
    /// Read an INCLUDEd file and parse it with `parse` — sharing this
    /// parser's counters, so input specs and assignments keep one document
    /// order across the whole script.
    fn include(
        &mut self,
        path: &std::path::Path,
        parse: impl FnOnce(&mut Parser<'_>, &mut Acc) -> Result<()>,
        acc: &mut Acc,
    ) -> Result<()> {
        let Some(load) = self.load else {
            return Err(bald_error::Diagnostic::at(
                bald_error_core::ErrorKind::UnsupportedFeature,
                self.pos,
                format!("INCLUDE {} is not supported here", path.display()),
            ));
        };
        if self.st.include_depth >= 128 {
            return Err(format!("maximum include depth exceeded while reading {}", path.display()).into());
        }
        if self.st.included >= 1 << 18 {
            return Err(format!("too many INCLUDEd files while reading {}", path.display()).into());
        }
        self.st.included += 1;
        let text = load(path)?;
        let first = acc.script.inputs.len();
        self.st.include_depth += 1;
        let mut sub =
            Parser { src: &text, pos: 0, st: self.st, load: self.load, include_eof: false, output_address: false };
        let result = parse(&mut sub, acc);
        let result = sub.st.lex_error.take().map_or(result, Err).map_err(|error| {
            error.in_text(&text, sub.pos).at_if_missing(sub.pos).context(format_args!("in {}", path.display()))
        });
        let source = std::sync::Arc::<std::path::Path>::from(path);
        for input in &mut acc.script.inputs[first..] {
            if input.include.is_none() {
                input.include = Some(source.clone());
            }
        }
        self.st.include_depth -= 1;
        result
    }
    /// The text between a matching pair of braces, brace-counted, for the
    /// commands whose bodies another parser reads.
    fn braced_text(&mut self) -> Result<Vec<u8>> {
        self.expect("{")?;
        let start = self.pos;
        let mut depth = 1usize;
        while depth > 0 {
            self.skip_file_noise();
            if let Some(error) = self.st.lex_error.take() {
                return Err(error);
            }
            match self.src.get(self.pos) {
                None => return Err("unterminated `{` in script".into()),
                Some(b'{') => {
                    depth += 1;
                    self.pos += 1;
                }
                Some(b'}') => {
                    depth -= 1;
                    self.pos += 1;
                }
                Some(b'"') => {
                    self.quoted_bytes()?;
                }
                Some(_) => self.pos += 1,
            }
        }
        Ok(self.on_its_lines(start..self.pos - 1))
    }
    fn file_group(&mut self, out: &mut Vec<ScriptInput>) -> Result<()> {
        self.expect("(")?;
        // Where the lists around this one begin: AS_NEEDED can nest to any depth.
        let (mut first, mut outer) = (out.len(), Vec::new());
        loop {
            let as_needed = !outer.is_empty();
            self.skip_ws();
            if self.eat(")") {
                if !self.st.lld && out.len() == first {
                    return Err("INPUT, GROUP and AS_NEEDED require an input filename".into());
                }
                let Some(around) = outer.pop() else { return Ok(()) };
                first = around;
                continue;
            }
            if !self.st.lld && self.eat(",") {
                if out.len() == first || matches!(self.peek(), Some(b',' | b')')) {
                    return Err("expected an input filename beside comma".into());
                }
                continue;
            }
            let save = self.pos;
            let rooted = self.eat("=");
            // A file name may hold a colon: `-l:libfoo.a` names the archive
            // exactly, as on the command line.
            let quoted = self.peek() == Some(b'"');
            let mut w = std::ffi::OsString::from(if rooted { "=" } else { "" });
            w.push(self.script_filename()?);
            if !quoted && !rooted && (!self.st.lld || !as_needed) && w == "AS_NEEDED" {
                self.expect("(")?;
                outer.push(std::mem::replace(&mut first, out.len()));
                continue;
            }
            if self.peek() == Some(b'(') && w != "-l" {
                // A nested group spelled without AS_NEEDED: not a filename.
                self.pos = save;
                return Err(format!("unexpected `(` in a file list {}", self.here()).into());
            }
            self.st.unsupported_target_used |= self.st.input_target == InputTarget::Unsupported;
            out.push(ScriptInput {
                path: w.into(),
                quoted,
                include: None,
                as_needed,
                group: 0,
                binary: self.st.input_target == InputTarget::Binary,
                search_dirs: self.st.search_dir_count,
            });
        }
    }
    fn sections_body_until_eof(&mut self, out: &mut Vec<Command>) -> Result<()> {
        self.include_eof = true;
        self.sections_body(out)
    }
    fn sections_body(&mut self, out: &mut Vec<Command>) -> Result<()> {
        loop {
            let quoted = self.script_name_is_quoted();
            if self.include_eof && self.pos >= self.src.len() {
                return Ok(());
            }
            if self.eat("}") {
                return Ok(());
            }
            if self.eat(";") {
                return Err("unexpected standalone `;` inside SECTIONS".into());
            }
            if self.pos >= self.src.len() {
                return Err("unterminated SECTIONS block".into());
            }
            let save = self.pos;
            if !quoted && let Some(glued) = bald_script_name_lex::dot_assignment_len(&self.src[save..]) {
                // GNU ld and LLD both read `.=` as one name; say what it is.
                return Err(format!(
                    "location counter assignment `{}` needs a space between `.` and its operator (write `. =`) {}",
                    String::from_utf8_lossy(&self.src[save..save + glued.get()]),
                    self.here()
                )
                .into());
            }
            let raw_word = self.command_bytes()?;
            let w = if quoted { "" } else { std::str::from_utf8(raw_word).unwrap_or("") };
            if !matches!(w, "ASSERT" | "OVERLAY" | "INCLUDE") {
                let end = self.pos;
                self.pos = save;
                if let Some(a) = self.lld_assignment()? {
                    out.push(Command::Assign(a));
                    continue;
                }
                self.pos = end;
            }
            match w {
                "CLASS" if self.st.lld => bald_script_parse_class::parse(self)?,
                "ASSERT" => {
                    let (e, msg) = self.assert_call()?;
                    out.push(Command::Assert(e, msg));
                }
                // As anywhere else: GNU ld's grammar reads it as a
                // statement that may stand inside SECTIONS, and scripts
                // written for it use that. LLD reads an output section
                // named ENTRY there; LLD mode still does when the name is
                // followed by `:` (`ENTRY (addr) : { ... }`).
                "ENTRY" if !self.st.lld || entry_statement_ahead(self) => {
                    entry_command(self)?;
                }
                "/DISCARD/" => {
                    let specs = discard_section(self, out)?;
                    out.push(Command::Discard(specs));
                }
                "INCLUDE" => {
                    let path = self.file_word()?;
                    let mut acc = Acc::default();
                    self.include(&path, |p, a| p.sections_body_until_eof(&mut a.commands), &mut acc)?;
                    out.append(&mut acc.commands);
                }
                // OVERLAY [addr] : [AT(lma)] { name { ... } ... } [>region]
                // Desugars into one output section per member, marked as a
                // group, plus the __load_start_/__load_stop_ symbols ld
                // provides — which are just LOADADDR and SIZEOF of each.
                "OVERLAY" => {
                    self.overlay_command(out)?;
                }
                keyword if let Some(kind) = ProvideKind::of(keyword) => {
                    out.push(Command::Assign(self.provide_call(kind)?));
                    self.assignment_end()?;
                }
                _ => {
                    self.pos = save;
                    let name = self.output_name()?;
                    match self.assignment_or_name(name, false, false)? {
                        AssignmentOrName::Assign(assignment) => {
                            self.assignment_end()?;
                            out.push(Command::Assign(assignment))
                        }
                        AssignmentOrName::Name(name) => out.push(Command::Output(Box::new(self.output_section(name)?))),
                    }
                }
            }
        }
    }
    /// `OVERLAY`: one run address, consecutive load addresses.
    fn overlay_command(&mut self, out: &mut Vec<Command>) -> Result<()> {
        bald_script_parse_overlay::parse(self, out, |parser, name| parser.output_section_body(name), section_trailer)
    }
    /// The `{ ... }` of an output section description.
    fn section_contents(&mut self, sec: &mut OutputSection) -> Result<()> {
        let before = self.st.class_references.len();
        section_items::<false>(self, &sec.name, &mut sec.body)?;
        sec.class_reference = self.st.class_output(&sec.name, before);
        Ok(())
    }
    /// One `OVERLAY` member: `name { contents } [:phdr] [=fill]`.
    fn output_section_body(&mut self, name: bald_script_name::Name) -> Result<OutputSection> {
        let mut sec = OutputSection { name, ..OutputSection::default() };
        self.expect("{")?;
        self.section_contents(&mut sec)?;
        // Member trailers: PHDR memberships (repeatable), then one GNU fill.
        let mut trailer = bald_script_clause_policy::Sequence::default();
        loop {
            self.skip_ws();
            if self.eat("=") {
                if self.st.lld {
                    return Err("LLD OVERLAY members do not support fill".into());
                }
                if !trailer.advance(2, false) {
                    return Err("repeated OVERLAY member fill".into());
                }
                sec.fill = Some(self.fill_value_for(true)?);
                continue;
            }
            if self.peek() == Some(b':') {
                if !trailer.advance(1, true) {
                    return Err("OVERLAY member PHDR follows fill".into());
                }
                self.pos += 1;
                sec.phdrs.push(trailer_name(self)?);
                continue;
            }
            break;
        }
        self.skip_ws();
        if self.eat(",") && self.st.lld {
            return Err("LLD OVERLAY members do not accept comma separators".into());
        }
        Ok(sec)
    }
    fn output_section(&mut self, name: bald_script_name::Name) -> Result<OutputSection> {
        let mut sec = OutputSection { name, ..OutputSection::default() };
        // Between the name and the `:` come an optional address expression
        // and an optional `(TYPE)`.
        loop {
            self.script_name_is_quoted();
            if self.eat(":") {
                header_colon(self)?;
                break;
            }
            if self.peek() == Some(b'(') {
                let save = self.pos;
                self.pos += 1;
                let mut t = if self.peek() == Some(b'"') { String::new() } else { self.ident().unwrap_or_default() };
                if self.st.lld && matches!(t.as_str(), "READONLY" | "DSECT") {
                    t.clear();
                }
                // GNU combines READONLY and TYPE inside one nested group.
                let mut nested = false;
                if t == "READONLY" {
                    sec.readonly = true;
                    if self.eat(")") {
                        self.expect(":")?;
                        break;
                    }
                    self.expect("(")?;
                    nested = true;
                    self.expect("TYPE")?;
                    t = "TYPE".into();
                }
                if t == "TYPE" {
                    self.expect("=")?;
                    let type_start = self.pos;
                    let name = self.ident().unwrap_or_default();
                    let value = if let Some(value) = bald_script_parse_policy::section_type(&name, self.st.lld) {
                        value
                    } else {
                        self.pos = type_start;
                        let expression = self.expr()?;
                        let (value, deferred) = bald_script_fill_eval::type_preview(
                            &expression,
                            self.st.lld,
                            self.st.pages.into(),
                            self.st.default_max_page_size,
                            &self.st.fill_regions,
                            &self.st.fill_aliases,
                        )?;
                        sec.type_expression = deferred.then(|| Box::new(expression));
                        value
                    };
                    sec.sh_type = Some(value);
                    self.expect(")")?;
                    if nested {
                        self.expect(")")?;
                    }
                    self.expect(":")?;
                    header_colon(self)?;
                    break;
                }
                // GNU also takes `()`, an ordinary section.
                let ordinary = t.is_empty() && !self.st.lld && self.peek() == Some(b')');
                if ordinary || matches!(t.as_str(), "NOLOAD" | "DSECT" | "COPY" | "INFO" | "OVERLAY") {
                    self.expect(")")?;
                    sec.noload = t == "NOLOAD";
                    sec.nonalloc = !ordinary && !sec.noload;
                    self.expect(":")?;
                    header_colon(self)?;
                    break;
                }
                self.pos = save;
            }
            if sec.addr.is_some() {
                return Err(format!("expected `:` after the address of section {} {}", sec.name, self.here()).into());
            }
            let previous = self.output_address;
            self.output_address = true;
            let address = self.expr();
            self.output_address = previous;
            sec.addr = Some(address?);
        }
        // Header clauses have a fixed order, not last-value-wins semantics.
        let mut header = bald_script_clause_policy::Sequence::default();
        loop {
            self.script_name_is_quoted();
            if self.eat("{") {
                break;
            }
            if self.peek() == Some(b'"') {
                return Err("quoted output-section header option".into());
            }
            let w = self.ident()?;
            let option = match (w.as_str(), self.st.lld) {
                ("AT", _) => HeaderOption::At,
                ("ALIGN", _) => HeaderOption::Align,
                ("ALIGN_WITH_INPUT", false) => HeaderOption::AlignWithInput,
                ("SUBALIGN", _) => HeaderOption::Subalign,
                ("ONLY_IF_RO", _) => HeaderOption::ReadOnly,
                ("ONLY_IF_RW", _) => HeaderOption::Writable,
                ("SPECIAL", false) => HeaderOption::Special,
                _ => return Err(format!("unexpected `{w}` before the body of {}", sec.name).into()),
            };
            let stage = option.stage(self.st.lld);
            if !header.advance(stage, false) {
                if option == HeaderOption::Align && sec.align_with_input
                    || option == HeaderOption::AlignWithInput && sec.align.is_some()
                {
                    return Err("ALIGN_WITH_INPUT and ALIGN(...) cannot be combined".into());
                }
                return Err(format!("repeated or misordered output-section option `{w}`").into());
            }
            match option {
                HeaderOption::Align => sec.align = Some(self.paren_expr()?),
                HeaderOption::Subalign => sec.subalign = Some(self.paren_expr()?),
                // `AT(expr)` is the load address; `AT>region` allocates one
                // from a memory region (parsed in the trailer below).
                HeaderOption::At => sec.at = Some(self.paren_expr()?),
                HeaderOption::AlignWithInput => sec.align_with_input = true,
                HeaderOption::ReadOnly => sec.only_if_write = Some(false),
                HeaderOption::Writable => sec.only_if_write = Some(true),
                HeaderOption::Special => sec.special = true,
            }
        }
        self.section_contents(&mut sec)?;
        section_trailer(self, &mut sec)?;
        Ok(sec)
    }
}
/// Whether `(symbol)` follows, not then `:`: in LLD mode, an ENTRY
/// statement inside SECTIONS rather than an output section named ENTRY.
fn entry_statement_ahead(p: &mut Parser<'_>) -> bool {
    let save = p.pos;
    let statement = p.eat("(") && p.symbol_name().is_ok() && p.eat(")") && p.peek() != Some(b':');
    p.pos = save;
    statement
}
/// `ENTRY(symbol)`, after its keyword.
fn entry_command(p: &mut Parser<'_>) -> Result<()> {
    p.expect("(")?;
    p.skip_ws();
    let numeric = !p.st.lld && p.peek().is_some_and(|byte| byte.is_ascii_digit());
    let name = p.symbol_name()?;
    if numeric {
        return Err("syntax error: ENTRY requires a symbol name".into());
    }
    let lld = p.st.lld;
    let _discarded = bald_script_clause_policy::Repeated::Entry.keep(lld).offer(&mut p.st.entry, name);
    p.expect(")")
}
fn discard_section(
    p: &mut Parser<'_>,
    out: &mut Vec<Command>,
) -> Result<bald_script_decls::Discard<bald_script_sections::InputSpec>> {
    let lld = p.st.lld;
    let mut only_input = |item| match item {
        SecCommand::Input(spec) => Ok(Some(spec)),
        // ld.lld drops the commands of `/DISCARD/`: `.` and ASSERTs there
        // have no effect, while the names it assigns stay defined.
        SecCommand::Assign(assign) if lld && assign.is_dot() => Ok(None),
        SecCommand::Assign(mut assign) if lld => {
            assign.expr = bald_script_expr::Expr::Num(0);
            out.push(Command::Assign(assign));
            Ok(None)
        }
        SecCommand::Assign(_) | SecCommand::Data(_) | SecCommand::Fill(_) => {
            Err("/DISCARD/ takes input section patterns, nothing else".into())
        }
    };
    let start = p.pos;
    // Preserve the direct input-spec path for ordinary discard descriptions.
    if p.eat(":") && p.eat("{") {
        let mut specs = Vec::new();
        loop {
            if p.eat("}") {
                break;
            }
            if p.eat(";") {
                continue;
            }
            if let Some(spec) = only_input(p.section_body_command()?)? {
                specs.push(spec);
            }
        }
        p.skip_ws();
        let mut description = OutputSection::default();
        if matches!(p.peek(), Some(b'>' | b'=' | b':')) || p.src[p.pos..].starts_with(b"AT") {
            section_trailer(p, &mut description)?;
        }
        p.eat(",");
        return Ok(bald_script_decls::Discard { specs, phdrs: description.phdrs });
    }
    p.pos = start;
    // Header/trailer grammar still applies; discarded layout fields have no
    // allocation or late undefined-symbol effects after parsing/folding.
    let description = p.output_section("/DISCARD/".into())?;
    let inputs = description.body.into_iter().filter_map(|item| only_input(item).transpose()).collect::<Result<_>>()?;
    Ok(bald_script_decls::Discard { specs: inputs, phdrs: description.phdrs })
}
/// The trailer of a section or OVERLAY: `>region`, `AT>region`, `:phdr`, `=fill`.
fn section_trailer(p: &mut Parser<'_>, sec: &mut OutputSection) -> Result<()> {
    let mut stage = bald_script_clause_policy::Sequence::default();
    loop {
        p.skip_ws();
        if p.eat(">") {
            trailer_stage(&mut stage, TrailerClause::Region)?;
            let name = trailer_name(p)?;
            p.st.reference_region(&name);
            sec.region = Some(name);
        } else if p.eat("=") {
            trailer_stage(&mut stage, TrailerClause::Fill)?;
            sec.fill = Some(p.fill_value_for(true)?);
        } else if p.eat(":") {
            trailer_stage(&mut stage, TrailerClause::ProgramHeader)?;
            sec.phdrs.push(trailer_name(p)?);
        } else {
            let save = p.pos;
            match p.optional_ident()? {
                Some(w) if w == "AT" && p.eat(">") => {
                    trailer_stage(&mut stage, TrailerClause::LoadRegion)?;
                    let name = trailer_name(p)?;
                    p.st.reference_region(&name);
                    sec.lma_region = Some(name);
                }
                _ => {
                    p.pos = save;
                    break;
                }
            }
        }
    }
    if sec.at.is_some() && sec.lma_region.is_some() {
        return Err("section has both a load address and a load region".into());
    }
    // GNU ld's grammar ends an output section description with an optional
    // comma, and real scripts use it — the kernel's vDSO layout writes
    // `} :text =0x90909090,`.
    p.skip_ws();
    p.eat(",");
    Ok(())
}
fn trailer_name(p: &mut Parser<'_>) -> Result<bald_script_name::Name> {
    p.script_name_bytes()
}
#[derive(Clone, Copy)]
enum TrailerClause {
    Region = 1,
    LoadRegion,
    ProgramHeader,
    Fill,
}

fn trailer_stage(stage: &mut bald_script_clause_policy::Sequence, clause: TrailerClause) -> Result<()> {
    if !stage.advance(clause as u8, matches!(clause, TrailerClause::ProgramHeader)) {
        return Err("repeated or misordered output-section trailer".into());
    }
    Ok(())
}
fn section_items<const INCLUDED: bool>(
    p: &mut Parser<'_>,
    name: &bald_script_name::Name,
    body: &mut Vec<SecCommand>,
) -> Result<()> {
    loop {
        p.skip_ws();
        if INCLUDED && p.pos >= p.src.len() {
            return Ok(());
        }
        if !INCLUDED && p.eat("}") {
            return Ok(());
        }
        if p.eat(";") {
            continue;
        }
        if p.pos >= p.src.len() {
            return Err(format!("unterminated body of section {name}").into());
        }
        let save = p.pos;
        if let Some(a) = p.lld_assignment()? {
            body.push(SecCommand::Assign(a));
            continue;
        }
        if p.unquoted_word_is("INCLUDE") {
            let path = p.file_word()?;
            p.eat(";");
            p.include(&path, |p, _| section_items::<true>(p, name, body), &mut Acc::default())?;
            continue;
        }
        p.pos = save;
        p.section_body_commands(body)?;
    }
}
fn parse_insert(parser: &mut Parser<'_>, acc: &mut Acc, start: usize) -> Result<()> {
    let where_ = parser.word()?;
    let after = match where_.as_str() {
        "AFTER" => true,
        "BEFORE" => false,
        other => return Err(format!("INSERT expects AFTER or BEFORE, got `{other}`").into()),
    };
    // Each INSERT moves the commands since the previous one.
    let begin = if parser.st.lld && acc.sections.replacing() {
        start
    } else {
        acc.inserts.last().map_or(0, |insert| insert.commands.end)
    };
    let mut end = acc.commands.len();
    if parser.st.lld {
        // ld.lld moves only the output descriptions: the script's other
        // commands stay after them, where SECTIONS left them.
        let (mut moved, stay): (Vec<_>, Vec<_>) = acc
            .commands
            .drain(start..)
            .partition(|command| matches!(command, Command::Output(_) | Command::Discard(_)));
        end = start + moved.len();
        moved.extend(stay);
        acc.commands.append(&mut moved);
    }
    let insert =
        Insert::relative(begin..end, after, parser.word_bytes()?).ok_or("INSERT expects a nonempty section name")?;
    acc.inserts.push(insert);
    parser.eat(";");
    Ok(())
}
// MEMORY { name (attrs) : ORIGIN = expr, LENGTH = expr ... }
fn parse_memory(parser: &mut Parser<'_>, acc: &mut Acc) -> Result<()> {
    acc.include_implicit_regions(parser.st);
    parser.expect("{")?;
    memory_regions::<false>(parser, acc)
}
/// The region declarations of a MEMORY command, up to its `}` or, in a file
/// it INCLUDEs (which GNU ld allows there), the end of that file.
fn memory_regions<const INCLUDED: bool>(parser: &mut Parser<'_>, acc: &mut Acc) -> Result<()> {
    loop {
        parser.skip_ws();
        if INCLUDED && parser.pos >= parser.src.len() {
            return Ok(());
        }
        if !INCLUDED && parser.eat("}") {
            return Ok(());
        }
        let quoted = parser.script_name_is_quoted();
        let name = parser.memory_name()?;
        if !quoted && name == "INCLUDE" {
            let path = parser.file_word()?;
            parser.include(&path, memory_regions::<true>, acc)?;
            memory_separator(parser)?;
            continue;
        }
        let attributes = if parser.peek() == Some(b'(') { Some(parse_memory_attributes(parser)?) } else { None };
        parser.expect(":")?;
        let mut region = parse_memory_region(parser, name, attributes)?;
        region.command_index = acc.commands.len();
        // GNU ld warns and takes the new ORIGIN and LENGTH, with the
        // attributes of both, for the region where it was first declared,
        // also when the new declaration names it through a REGION_ALIAS.
        let target = acc.aliases.get(region.name.as_bytes()).map_or(region.name.as_bytes(), |target| target.as_ref());
        let mut snapshot = region.clone();
        snapshot.name = target.into();
        parser.st.fill_regions.push(snapshot);
        match acc.regions.iter_mut().find(|r| r.name == target) {
            Some(_) if parser.st.lld => {
                return Err(format!("memory region `{}` already defined", region.name).into());
            }
            Some(earlier) => {
                (acc.script.warnings).push(format!("redeclaration of memory region `{}`", region.name));
                earlier.attributes = match (earlier.attributes, region.attributes) {
                    (Some(old), Some(new)) => Some(old.union(new)),
                    (old, new) => old.or(new),
                };
                earlier.command_index = region.command_index;
                earlier.origin = region.origin;
                earlier.length = region.length;
            }
            None => acc.regions.push(region),
        }
        memory_separator(parser)?;
    }
}
// INCLUDE is itself a declaration, even when its file is empty. Each source
// has its own end boundary: a trailing comma cannot escape an included list.
fn memory_separator(parser: &mut Parser<'_>) -> Result<()> {
    if !parser.st.lld && parser.eat(",") {
        parser.skip_ws();
        if parser.pos == parser.src.len() || parser.peek() == Some(b'}') {
            return Err("expected MEMORY declaration after comma".into());
        }
    }
    Ok(())
}
fn parse_memory_attributes(parser: &mut Parser<'_>) -> Result<MemoryAttributes> {
    parser.expect("(")?;
    if parser.st.lld {
        if parser.peek() == Some(b'"') {
            return Err("LLD MEMORY attributes must be one unquoted token".into());
        }
        let text = parser.word()?;
        if parser.src[parser.pos..].starts_with(b"/*") {
            return Err("invalid comment attached to MEMORY attributes".into());
        }
        parser.expect(")")?;
        return MemoryAttributes::parse_for::<true>(&text);
    }
    let mut text = String::new();
    let mut pending_negation = false;
    while !parser.eat(")") {
        if parser.eat("!") {
            if pending_negation {
                return Err("MEMORY negation requires an attribute token".into());
            }
            pending_negation = true;
            text.push('!');
            continue;
        }
        let quoted = parser.peek() == Some(b'"');
        let word = parser.attribute_word()?;
        if !quoted && word == "l" || parser.src[parser.pos..].starts_with(b"/*") {
            return Err("invalid MEMORY attribute token".into());
        }
        pending_negation = false;
        text.push_str(&word);
    }
    if pending_negation {
        return Err("MEMORY negation requires an attribute token".into());
    }
    MemoryAttributes::parse(&text)
}
fn parse_memory_region(
    parser: &mut Parser<'_>,
    name: bald_script_name::Name,
    attributes: Option<MemoryAttributes>,
) -> Result<MemoryRegion> {
    if !matches!(parser.command_bytes().ok(), Some(b"ORIGIN" | b"org" | b"o")) {
        return Err(format!("memory region `{name}` expects ORIGIN before LENGTH").into());
    }
    memory_equals(parser)?;
    let origin = parser.expr()?;
    if parser.st.lld {
        parser.expect(",")?;
    } else {
        parser.eat(",");
    }
    if !matches!(parser.command_bytes().ok(), Some(b"LENGTH" | b"len" | b"l")) {
        return Err(format!("memory region `{name}` expects LENGTH after ORIGIN").into());
    }
    memory_equals(parser)?;
    let length = parser.expr()?;
    // GNU lexes the next token before leaving expression mode. An unseparated
    // `bad` or `faceh` is therefore an integer, not the next region's NAME.
    if !parser.st.lld && bald_script_parse_policy::numeric_region_lookahead(&parser.src[parser.pos..]) {
        return Err("expected MEMORY region name, found a numeric expression token".into());
    }
    Ok(MemoryRegion { command_index: 0, name, attributes, origin, length })
}
fn parse_top_include(parser: &mut Parser<'_>, acc: &mut Acc) -> Result<()> {
    let path = parser.file_word()?;
    parser.eat(";");
    parser.include(&path, |included, acc| included.script_into(acc), acc)
}
fn parse_region_alias(parser: &mut Parser<'_>, acc: &mut Acc) -> Result<()> {
    acc.include_implicit_regions(parser.st);
    parser.expect("(")?;
    let alias = parser.region_alias_name()?;
    parser.expect(",")?;
    let target = parser.script_name_bytes()?;
    parser.expect(")")?;
    parser.eat(";");
    acc.region_alias(alias.clone(), target)?;
    let target = acc.aliases.get(alias.as_bytes()).unwrap().as_ref().into();
    parser.st.fill_aliases.push((alias, target));
    Ok(())
}
fn parse_top_assignment(parser: &mut Parser<'_>, acc: &mut Acc, command_start: usize, command: &str) -> Result<()> {
    let command = &command[..command.floor_char_boundary(80.min(command.len()))];
    parser.pos = command_start;
    let name = parser.output_name()?;
    match parser.assign_rest(name, false, false)? {
        Some(assignment) => {
            parser.assignment_end()?;
            acc.commands.push(Command::Assign(assignment));
            Ok(())
        }
        None => Err(parser.unknown_command(command, command_start)),
    }
}
fn memory_equals(parser: &mut Parser<'_>) -> Result<()> {
    if parser.src.get(parser.pos) == Some(&b'=') {
        return Err("MEMORY field keyword must be separated from `=`".into());
    }
    parser.skip_ws();
    if parser.st.lld && parser.src.get(parser.pos + 1).is_some_and(|b| bald_script_name_lex::lld_script(*b)) {
        return Err("MEMORY `=` must be a separate token".into());
    }
    parser.expect("=")
}
fn header_colon(parser: &Parser<'_>) -> Result<()> {
    if parser.st.lld && parser.src.get(parser.pos).is_some_and(|b| bald_script_name_lex::lld_script(*b)) {
        return Err("output section `:` must be a separate token".into());
    }
    Ok(())
}
