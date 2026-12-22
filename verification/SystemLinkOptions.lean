import LinkReferenceDynamicVersionScript

/-! The command line that gcc, g++ and clang pass to an ELF linker.
Options which change the program are recorded. Those which only affect
speed, diagnostics or LTO scheduling are accepted by name in `inert`.
Everything else is an error. -/
namespace SystemLink

abbrev Result := Except String

def require (test : Bool) (reason : String) : Result Unit :=
  if test then .ok () else .error reason

inductive Output where
  | exec | pie | shared
  deriving DecidableEq, Repr

/-- Position independent output is rebased by the loader. -/
def Output.pic : Output → Bool
  | .exec => false
  | _ => true

/-- The switches in force where an input appears. -/
structure Mode where
  asNeeded : Bool := false
  whole : Bool := false
  static : Bool := false
  deriving Repr, Inhabited

inductive Item where
  | file (path : String) (mode : Mode)
  | library (name : String) (mode : Mode)
  | group (items : List Item)
  deriving Repr, Inhabited

inductive Symbolic where
  | none | functions | all
  deriving DecidableEq, Repr

/-- Patterns with a version for each name that they match. A dynamic list
has the same syntax without versions. -/
abbrev VersionScript := LinkReference.Dynamic.VersionScript

structure Options where
  output : String := "a.out"
  kind : Output := .exec
  interp : Option String := none
  /-- Set by -static or --no-dynamic-linker. -/
  static : Bool := false
  soname : Option String := none
  entry : Option String := none
  init : String := "_init"
  fini : String := "_fini"
  undefined : List String := []
  /-- In search order. -/
  dirs : List String := []
  /-- Whether to search the system directories after `dirs`. -/
  builtin : Bool := true
  sysroot : String := ""
  runpaths : List String := []
  newTags : Bool := true
  now : Bool := false
  relro : Bool := true
  relr : Bool := false
  gnuHash : Bool := true
  sysvHash : Bool := true
  frameHeader : Bool := false
  buildId : Bool := false
  gc : Bool := false
  exportDynamic : Bool := false
  symbolic : Symbolic := .none
  defs : Bool := false
  /-- Files to read before the link, and what they hold. -/
  versionFile : Option String := none
  listFiles : List String := []
  versions : VersionScript := {}
  dynamicList : VersionScript := {}
  /-- Each name that the version script spells out must be defined. -/
  versionsDefined : Bool := false
  /-- Whether libraries may keep unresolved references. By default only
  a shared object allows them. -/
  loose : Option Bool := none
  execStack : Bool := false
  pageSize : Nat := 4096
  /-- DT_FLAGS_1 bits and the matching DT_FLAGS ORIGIN bit. -/
  flags1 : Nat := 0
  origin : Bool := false
  items : List Item := []
  deriving Inhabited

/-- A program without a loader. Its startup code relocates it. -/
def Options.alone (o : Options) : Bool := o.kind == .pie && o.interp.isNone

/-- No effect on the linked program. Threads, statistics and the
plugin only change how the work is scheduled. LTO inputs are rejected
when they are read. -/
def inert : List String :=
  ["--no-fatal-warnings", "--no-warn-mismatch", "--no-warn-execstack", "--warn-execstack",
   "--no-warn-rwx-segments", "--warn-common", "--no-warn-common", "--warn-once", "--stats", "--threads", "--no-threads",
   "--no-map-whole-files", "--no-keep-memory", "--reduce-memory-overheads",
   "--no-copy-dt-needed-entries", "--no-add-needed", "--no-ld-generated-unwind-info",
   "--sort-common", "--no-relax", "--relax",
   "--color-diagnostics", "--error-unresolved-symbols"]

private def inertPrefixes := ["--threads=", "--thread-count=", "-plugin-opt=", "--plugin-opt=",
  "--color-diagnostics=", "--sort-common=", "-O", "--hash-size="]

def number? (s : String) : Option Nat :=
  let digits := fun base (cs : List Char) => cs.foldlM (init := 0) fun n c =>
    let d := if c.isDigit then c.toNat - 48
      else if 'a' ≤ c && c ≤ 'f' then c.toNat - 87
      else if 'A' ≤ c && c ≤ 'F' then c.toNat - 55 else 99
    if d < base then some (n*base+d) else none
  match s.toList with
  | [] => none
  | ['0'] => some 0
  | ['0','x'] | ['0','X'] => none
  | '0'::'x'::cs | '0'::'X'::cs => digits 16 cs
  | cs => digits 10 cs

private def keyword (o : Options) (arg : String) : Result Options :=
  match arg with
  | "now" => .ok {o with now := true}
  | "lazy" => .ok {o with now := false}
  | "relro" => .ok {o with relro := true}
  | "norelro" => .ok {o with relro := false}
  | "defs" => .ok {o with defs := true}
  | "undefs" => .ok {o with defs := false}
  | "execstack" => .ok {o with execStack := true}
  | "noexecstack" => .ok {o with execStack := false}
  | "pack-relative-relocs" => .ok {o with relr := true}
  | "nopack-relative-relocs" => .ok {o with relr := false}
  | "origin" => .ok {o with origin := true, flags1 := o.flags1 ||| 0x80}
  | "nodelete" => .ok {o with flags1 := o.flags1 ||| 0x8}
  | "initfirst" => .ok {o with flags1 := o.flags1 ||| 0x20}
  | "nodlopen" => .ok {o with flags1 := o.flags1 ||| 0x40}
  | "interpose" => .ok {o with flags1 := o.flags1 ||| 0x400}
  | "nodefaultlib" => .ok {o with flags1 := o.flags1 ||| 0x800}
  -- The PLT is always separate, starts with endbr64 and lies in its own
  -- code pages. These choices need no change to the output.
  | "separate-code" | "ibtplt" | "combreloc" | "text" => .ok o
  | _ =>
    match arg.dropPrefix? "max-page-size=" with
    | some n =>
      match number? n.toString with
      | some p => do
        require (4096 ≤ p && p ≤ 2^30 && 2^p.log2 == p) s!"invalid page size {n}"
        return {o with pageSize := p}
      | none => .error s!"invalid page size {n}"
    | none =>
      if (arg.dropPrefix? "common-page-size=").isSome then .ok o
      else .error s!"unsupported option -z {arg}"

private def hashStyle (o : Options) : String → Result Options
  | "gnu" => .ok {o with gnuHash := true, sysvHash := false}
  | "sysv" => .ok {o with gnuHash := false, sysvHash := true}
  | "both" => .ok {o with gnuHash := true, sysvHash := true}
  | s => .error s!"unknown hash style {s}"

/-- Long options taking a value, in both the joined and separate forms.
GNU ld also accepts a single dash. -/
private def valued : List String :=
  ["output", "dynamic-linker", "soname", "entry", "init", "fini", "undefined", "library-path",
   "library", "rpath", "rpath-link", "hash-style", "sysroot", "plugin", "z", "version-script", "dynamic-list"]

private def assign (o : Options) (mode : Mode) (name value : String) : Result (Options × Option Item) := do
  let only := fun (o : Options) => (pure (o,none) : Result _)
  match name with
  | "output" => only {o with output := value}
  | "dynamic-linker" => only {o with interp := some value}
  | "soname" => only {o with soname := some value}
  | "entry" => only {o with entry := some value}
  | "init" => only {o with init := value}
  | "fini" => only {o with fini := value}
  | "undefined" => only {o with undefined := o.undefined ++ [value]}
  | "library-path" => only {o with dirs := o.dirs ++ [value]}
  | "library" => pure (o,some (.library value mode))
  | "rpath" => only (if o.runpaths.contains value then o else {o with runpaths := o.runpaths ++ [value]})
  | "sysroot" => only {o with sysroot := if value == "/" then "" else value}
  | "version-script" => do
    require o.versionFile.isNone "more than one version script"
    only {o with versionFile := some value}
  | "dynamic-list" => only {o with listFiles := o.listFiles ++ [value]}
  | "hash-style" => do only (← hashStyle o value)
  | "z" => do only (← keyword o value)
  -- Dependencies of shared inputs are not searched, and LTO is rejected.
  | "rpath-link" | "plugin" => only o
  | _ => throw s!"unsupported option --{name}"

private def bare (o : Options) : String → Option Options
  | "-pie" | "--pie" | "--pic-executable" => some {o with kind := .pie}
  | "-no-pie" | "--no-pie" | "--no-pic-executable" => some {o with kind := .exec}
  | "-shared" | "--shared" | "-Bshareable" => some {o with kind := .shared}
  | "--eh-frame-hdr" => some {o with frameHeader := true}
  | "--no-eh-frame-hdr" => some {o with frameHeader := false}
  | "--build-id" | "--build-id=sha1" => some {o with buildId := true}
  | "--build-id=none" => some {o with buildId := false}
  | "--gc-sections" => some {o with gc := true}
  | "--no-gc-sections" => some {o with gc := false}
  | "-E" | "--export-dynamic" | "-export-dynamic" => some {o with exportDynamic := true}
  | "--no-export-dynamic" => some {o with exportDynamic := false}
  | "--no-undefined-version" => some {o with versionsDefined := true}
  | "--undefined-version" => some {o with versionsDefined := false}
  | "--no-undefined" => some {o with defs := true}
  | "--allow-shlib-undefined" => some {o with loose := some true}
  | "--no-allow-shlib-undefined" => some {o with loose := some false}
  | "--enable-new-dtags" => some {o with newTags := true}
  | "--disable-new-dtags" => some {o with newTags := false}
  | "-Bsymbolic" => some {o with symbolic := .all}
  | "-Bsymbolic-functions" => some {o with symbolic := .functions}
  | "-Bno-symbolic" => some {o with symbolic := .none}
  | "--no-dynamic-linker" | "-no-dynamic-linker" => some {o with interp := none, static := true}
  | "-nostdlib" => some {o with builtin := false}
  -- The output has no static symbols or debug sections to strip.
  | "-s" | "--strip-all" | "-S" | "--strip-debug" | "-x" | "--discard-all" | "-X" | "--discard-locals" => some o
  | _ => none

private def switch (m : Mode) : String → Option Mode
  | "--as-needed" => some {m with asNeeded := true}
  | "--no-as-needed" => some {m with asNeeded := false}
  | "--whole-archive" | "-whole-archive" => some {m with whole := true}
  | "--no-whole-archive" | "-no-whole-archive" => some {m with whole := false}
  | "-Bstatic" | "-dn" | "-non_shared" | "-static" => some {m with static := true}
  | "-Bdynamic" | "-dy" | "-call_shared" => some {m with static := false}
  | _ => none

/-- The short options with a value that can be joined to the letter. -/
private def short : List (Char × String) :=
  [('o',"output"),('L',"library-path"),('l',"library"),('e',"entry"),('u',"undefined"),
   ('h',"soname"),('I',"dynamic-linker"),('z',"z"),('R',"rpath")]

private structure State where
  opts : Options := {}
  mode : Mode := {}
  saved : List Mode := []
  /-- Reversed items, and the enclosing list inside a group. -/
  items : List Item := []
  outer : Option (List Item) := none

private def State.add (s : State) (r : Options × Option Item) : State :=
  {s with opts := r.1, items := r.2.toList ++ s.items}

/-- One option and the arguments left after it. -/
private def step (s : State) (arg : String) (rest : List String) : Result (State × List String) := do
  if let some o := bare s.opts arg then return ({s with opts := o},rest)
  if let some m := switch s.mode arg then
    let opts := if arg == "-static" then {s.opts with static := true} else s.opts
    return ({s with mode := m, opts},rest)
  match arg with
  | "--push-state" => return ({s with saved := s.mode :: s.saved},rest)
  | "--pop-state" =>
    let m::saved := s.saved | throw "--pop-state without --push-state"
    return ({s with mode := m, saved},rest)
  | "--start-group" | "-(" =>
    require s.outer.isNone "nested --start-group"
    return ({s with outer := some s.items, items := []},rest)
  | "--end-group" | "-)" =>
    let some outer := s.outer | throw "--end-group without --start-group"
    return ({s with outer := none, items := .group s.items.reverse :: outer},rest)
  | "-m" =>
    let some m := rest.head? | throw "missing value for -m"
    require (m == "elf_x86_64") s!"unsupported emulation {m}"
    return (s,rest.tail)
  | "-melf_x86_64" => return (s,rest)
  | _ => pure ()
  if inert.contains arg then return (s,rest)
  if !arg.startsWith "-" || arg == "-" then
    return ({s with items := .file arg s.mode :: s.items},rest)
  let long := if arg.startsWith "--" then (arg.drop 2).toString else (arg.drop 1).toString
  let (name,joined) := match long.splitOn "=" with
    | [n] => (n,none)
    | n::vs => (n,some ("=".intercalate vs))
    | [] => (long,none)
  if valued.contains name && (arg.startsWith "--" || name.length > 1) then
    match joined, rest with
    | some v, _ => return (s.add (← assign s.opts s.mode name v),rest)
    | none, v::rest => return (s.add (← assign s.opts s.mode name v),rest)
    | none, [] => throw s!"missing value for {arg}"
  -- Test these after the long names, which can also begin with -O or -z.
  if inertPrefixes.any fun p => arg.startsWith p then return (s,rest)
  if !arg.startsWith "--" then
    if let c::tail := long.toList then
      if let some name := short.lookup c then
        if !tail.isEmpty then return (s.add (← assign s.opts s.mode name (String.ofList tail)),rest)
        let v::rest := rest | throw s!"missing value for {arg}"
        return (s.add (← assign s.opts s.mode name v),rest)
  throw s!"unsupported option {arg}"

private partial def loop (s : State) : List String → Result State
  | [] => .ok s
  | arg::rest => do
    let (s,rest) ← step s arg rest
    loop s rest

def Options.parse (args : List String) : Result Options := do
  let s ← loop {} args
  require s.outer.isNone "missing --end-group"
  let o := s.opts
  if o.static then
    require (o.kind == .pie) "unsupported option -static without -pie"
    require o.interp.isNone "-static conflicts with --dynamic-linker"
  else
    require (o.kind == .shared || o.interp.isSome) "expected -shared, --dynamic-linker or -static"
  return {o with items := s.items.reverse}

end SystemLink
