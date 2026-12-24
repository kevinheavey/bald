//! What a target's C compiler and linker accept, for the relink fuzzer's
//! generated programs.
pub mod elf;
pub mod text;
pub mod wasm;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vis {
    Default,
    Hidden,
    Protected,
}

/// What a target's C compiler and linker accept.
#[derive(Clone, Debug)]
pub struct Dialect {
    pub tls: bool,
    pub weak: bool,
    pub visibilities: &'static [Vis],
    pub opt_levels: &'static [&'static str],
    /// Text after the hub's `fuzz_check`: the program's entry, which prints
    /// or returns its result.
    pub hub_tail: &'static str,
    /// A function every generated function calls (a stack walk).
    pub call_hook: Option<&'static str>,
    /// A function (`unsigned (const volatile void *)`) the hub passes the
    /// address of every writable global that is not thread-local, folding
    /// in what it answers: a check of where the data is, made by a library
    /// the link takes and does not make.
    pub data_hook: Option<&'static str>,
    /// A section named by an identifier, where every third unit keeps a
    /// word for each of its functions, which the function reads: a table
    /// the hub walks from `__start_` to `__stop_`, whose members a
    /// collecting link keeps by what reaches them.
    pub table: Option<&'static str>,
    /// A section attribute's argument (`__DATA,__fuzz` on Mach-O) for
    /// globals of the program's custom kind; none, no such globals.
    pub custom_section: Option<&'static str>,
    /// Functions of the C library (`int f(void)`) that some generated
    /// functions call, and some uncalled companions of theirs: a link that
    /// collects unused sections imports each only for code it keeps.
    pub imports: &'static [&'static str],
    /// Constructs a re-placing patch treats apart: a function that
    /// is one return while it has an even number of operations, too short
    /// to leave a jump where it was when it grows; a table of addresses
    /// beside a global, which the loader relocates and then protects and
    /// which grows with it; a tentative definition, which selects an
    /// archive's member as any definition does; a function's second name,
    /// its address, and a table of jumps in one.
    pub shapes: bool,
    /// Weak references to what only an archive's member defines, and
    /// code that tells which of two archives' copies of a member it is.
    pub archives: bool,
    /// What WebAssembly adds; none for other formats.
    pub wasm: Option<Wasm>,
    /// Units are C++, with `bald-test-support-relink-cxx`'s constructs.
    pub cxx: bool,
}

impl Dialect {
    /// Whether functions have what [`elf`] gives them: only ELF programs
    /// that are C have several archives.
    pub fn elf(&self) -> bool {
        self.archives && self.wasm.is_none()
    }
}

/// WebAssembly's own constructs, in units compiled as C++: inline functions
/// and their storage, which COMDATs hold once; strings a link merges;
/// constructors, which run in an order of the link's making; a tag to throw
/// with; globals; and custom sections. See [`wasm`].
#[derive(Clone, Copy, Debug)]
pub struct Wasm {
    /// Whether the hub calls through the function pointers it compares.
    /// Clang 18 indexes tables with 32 bits even for wasm64, whose table
    /// takes 64.
    pub indirect_calls: bool,
    /// Whether units may define globals, which Clang cannot use in
    /// position-independent code.
    pub globals: bool,
    /// Whether units have inline functions, which several define, and
    /// constructors.
    pub comdats: bool,
}

/// Visibilities for a target that has none to speak of.
pub const DEFAULT_ONLY: &[Vis] = &[Vis::Default];
/// ELF's three.
pub const ELF_VISIBILITIES: &[Vis] = &[Vis::Default, Vis::Hidden, Vis::Protected];
/// Mach-O and Wasm: default or hidden.
pub const HIDDEN_VISIBILITIES: &[Vis] = &[Vis::Default, Vis::Hidden];
