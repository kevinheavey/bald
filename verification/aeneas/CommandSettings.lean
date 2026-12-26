import CommandRead

/-! What the reference and Bald's `step` do with the options in `CommandTables`: those that choose one setting,
and those whose value is a name that the link keeps. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandRead
open bald_args_tables.settings (Setting)
open bald_args_tables.named (Named)
open bald_args_tables.choice (Choice)
namespace CommandSettings
variable {σ : Type} [Foreign σ]

/-- What the reference does for the options in `settings`. -/
def applied : Setting → State → State
  | .ExportDynamic on, s => s.loading ({· with exportDynamic := on})
  | .RunPath on, s => s.output' ({· with newDtags := on})
  | .Symbolic .Off, s => s.loading ({· with binding := .ordinary})
  | .Symbolic .All, s => s.loading ({· with binding := .all, strongOnly := false})
  | .Symbolic .Functions, s => s.loading ({· with binding := .functions, strongOnly := false})
  | .Symbolic .NonWeak, s => s.loading ({· with binding := .all, strongOnly := true})
  | .Symbolic .NonWeakFunctions, s => s.loading ({· with binding := .functions, strongOnly := true})
  | .UniqueSymbols on, s => s.loading ({· with unique := on})
  | .StrictVersions on, s => s.loading ({· with strictVersions := on})
  | .OpenLibraries on, s => s.loading ({· with openLibraries := some on})
  | .Defined, s => s.undefined true
  | .MultipleDefinitions on, s => s.loading ({· with multiple := on})
  | .ArchiveCommons on, s => s.options ({· with archiveMode := if on then .fortran else .lazy})
  | .Relax on, s => s.relaxation ({· with relax := some on, fast := false})
  | .EmitRelocs, s => s.finishing ({· with emitRelocs := true})
  | .NoFolding, s => s.finishing ({· with icf := none})
  | .ReportFolds on, s => s.finishing ({· with printFolds := on})
  | .NoDynamicLinker, s => {s with dynamicLinker := false}
  | .Group, s => ((s.mark 0x4).undefined true).loading ({· with openLibraries := some false})
  | .WarnUndefined on, s => s.missing ({· with report := on})
  | .PrintMap, s => s.finishing ({· with map := some "-"})
  | .NoStandardLibraries, s => s.link ({· with systemDirs := false})
  | .SecurePlt, s => s

/-- What the reference notes, and what it does with a row. -/
local macro "long " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ => read_switch (n := $n) _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)
local macro "short " w:term : tactic => `(tactic| exact ⟨_,fun _ _ => read_short_switch (w := $w) _
  (by decide +kernel) (by decide +kernel) rfl rfl⟩)

set_option maxHeartbeats 1000000 in
theorem read_setting {w : String} {o} (h : (w,o) ∈ settings) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = parse (applied o (noted s n)) rest := by
  simp only [settings,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · short "-E"
  · long "export-dynamic"
  · long "export-dynamic"
  · long "no-export-dynamic"
  · long "enable-new-dtags"
  · long "disable-new-dtags"
  · long "Bno-symbolic"
  · long "Bsymbolic"
  · long "Bsymbolic-functions"
  · long "Bsymbolic-non-weak"
  · long "Bsymbolic-non-weak"
  · long "Bsymbolic-non-weak-functions"
  · long "Bsymbolic-non-weak-functions"
  · long "gnu-unique"
  · long "no-gnu-unique"
  · long "no-undefined-version"
  · long "undefined-version"
  · long "allow-shlib-undefined"
  · long "no-allow-shlib-undefined"
  · long "no-undefined"
  · long "no-undefined"
  · long "allow-multiple-definition"
  · long "no-allow-multiple-definition"
  · long "fortran-common"
  · long "no-fortran-common"
  · long "relax"
  · long "no-relax"
  · short "-q"
  · long "emit-relocs"
  · long "no-icf"
  · long "print-icf-sections"
  · long "no-print-icf-sections"
  · long "no-dynamic-linker"
  · long "Bgroup"
  · long "warn-unresolved-symbols"
  · long "error-unresolved-symbols"
  · short "-M"
  · long "print-map"
  · long "nostdlib"
  · long "secure-plt"


def tagged_with (s : State) (tag : Nat) (x : String) : State :=
  s.loading fun l => {l with tags := l.tags ++ [(tag,x)]}

/-- What the reference does for the options in `names`, following GNU ld. -/
def taken : Named → State → String → LinkObjects.ResultOf State
  | .RunPath, s, x => pure (s.loading fun l => {l with rpaths := l.rpaths ++ [x]})
  | .LinkPath, s, x => pure (s.loading fun l => {l with nearby := l.nearby ++ [x]})
  | .Initializer, s, x => pure (s.loading ({· with init := x}))
  | .Finalizer, s, x => pure (s.loading ({· with fini := x}))
  | .Audit, s, x => pure (tagged_with s 0x6ffffefc x)
  | .DependencyAudit, s, x => pure (tagged_with s 0x6ffffefb x)
  | .Filter, s, x => pure (tagged_with (if s.job.options.flavor == some .lld then s else
      s.loading fun l => {l with tags := l.tags.filter (·.1 != 0x7fffffff)}) 0x7fffffff x)
  | .Auxiliary, s, x => pure (tagged_with s 0x7ffffffd x)
  | .SystemRoot, s, x => pure (s.link ({· with sysroot := if x == "/" then "" else x}))
  | .Overlooked, s, x => pure (s.missing fun m => {m with names := x::m.names})
  | .Required, s, x => do
    let n ← symbol x
    return (s.options fun o => {o with forced := o.forced ++ [n]}).loading fun l => {l with required := l.required ++ [x]}
  | .Unfolded, s, x => pure (s.finishing fun o => {o with keepUnique := o.keepUnique ++ [LinkEdit.ascii x]})
  | .Wrapped, s, x => do
    if x.isEmpty then invalid "empty name for --wrap"
    return s.finishing fun o => {o with wrap := o.wrap ++ [LinkEdit.ascii x]}
  | .SharedName, s, x => pure (if x.isEmpty then
      if s.job.options.flavor == some .lld then s.loading ({· with soname := none}) else s
    else s.loading ({· with soname := some x}))
  | .Dependencies, s, x => pure (s.link ({· with dependencies := some x}))
  | .Map, s, x => do
    if x.isEmpty then invalid "missing file name for -Map"
    return s.finishing ({· with map := some x})
  | .Traced, s, x => pure (s.link fun j => {j with traced := j.traced ++ [x]})
  | .Architecture, s, x => do
    unless ["elf64-x86-64","i386:x86-64","elf","default"].contains x do invalid s!"unsupported --architecture={x}"
    return s

local macro "apart " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ _ => read_valued (n := $n) _ _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)
local macro "letter " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ _ => read_short_valued (n := $n) _ _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl⟩)

theorem read_named {w : String} {o} (h : (w,o) ∈ names) :
    ∃ n, ∀ (s : State) (x : String) (rest : List String),
      parse s (w::x::rest) = taken o (noted s n) x >>= (parse · rest) := by
  simp only [names,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · apart "rpath"
  · apart "rpath"
  · apart "rpath-link"
  · apart "rpath-link"
  · apart "init"
  · apart "init"
  · apart "fini"
  · apart "fini"
  · apart "audit"
  · letter "depaudit"
  · apart "depaudit"
  · apart "filter"
  · letter "auxiliary"
  · apart "auxiliary"
  · apart "sysroot"
  · apart "ignore-unresolved-symbol"
  · apart "require-defined"
  · apart "keep-unique"
  · apart "wrap"
  · apart "soname"
  · apart "soname"
  · letter "soname"
  · apart "dependency-file"
  · apart "Map"
  · apart "Map"
  · letter "trace-symbol"
  · apart "trace-symbol"
  · letter "architecture"
  · apart "architecture"

/-- What the reference does for the options in `choices`. It cannot compress with zstd. -/
def chose : Choice → State → LinkObjects.ResultOf State
  | .Folding mode, s => pure (s.finishing ({· with icf := folding (.Mode mode)}))
  | .Hash h, s => pure (s.output' ({· with hashStyle := style h}))
  | .Orphans policy, s => pure (s.options ({· with orphanPolicy := some (placed policy)}))
  | .Undefined .IgnoreAll, s => pure ((s.undefined false).loading ({· with openLibraries := some true}))
  | .Undefined .IgnoreInObjectFiles, s => pure ((s.undefined false).loading ({· with openLibraries := some false}))
  | .Undefined .IgnoreInSharedLibs, s => pure ((s.undefined true).loading ({· with openLibraries := some true}))
  | .Undefined .ReportAll, s => pure ((s.undefined true).loading ({· with openLibraries := some false}))
  | .Undefined .Default, _ => invalid "no word asks for this"
  | .Identity x, s => pure (s.finishing ({· with buildId := match x with
      | .Off => none
      | .Random => some .uuid
      | .Hash h => hashed h}))
  | .Compression .None, s => pure (s.finishing ({· with compress := false}))
  | .Compression .Zlib, s => pure (s.finishing ({· with compress := true}))
  | .Compression .Zstd, _ => invalid "zstd"
  | .Packing on, s => pure (s.output' ({· with packRelative := on}))
  | .Commons .None, _ => invalid "no word asks for this"
  | .Commons _, s | .Mangled _, s => pure s
  | .Sections .SortByName, s => pure (s.loading ({· with order := some .name}))
  | .Sections .SortByAlignment, s => pure (s.loading ({· with order := some .alignment}))
  | .Sections _, _ => invalid "no word asks for this"
  | .Base address, s => pure (s.loading ({· with base := some address.val}))
  | .Text address, s => pure (s.loading fun l => {l with starts := (".text",address.val)::l.starts})
  | .Data address, s => pure (s.loading fun l => {l with starts := (".data",address.val)::l.starts})
  | .Bss address, s => pure (s.loading fun l => {l with starts := (".bss",address.val)::l.starts})

/-- An option with its value after `=`. -/
local macro "equal " raw:term ", " n:term ", " x:term : tactic => `(tactic| exact ⟨$n,fun _ _ =>
  read_joined (raw := $raw) (n := $n) (x := $x) _ (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)

theorem read_choice {w x : String} {c} (h : choice w x = some c) :
    ∃ n, ∀ (s : State) (rest : List String), parse s ((w ++ "=" ++ x)::rest) = chose c (noted s n) >>= (parse · rest) := by
  obtain ⟨other,rows,option,value⟩ := of_choice h
  replace option := lookup_mem option
  replace value := lookup_mem value
  simp only [choices,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at option
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := option <;>
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at value
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "icf=none", "icf", "none"
    · equal "icf=safe", "icf", "safe"
    · equal "icf=all", "icf", "all"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "hash-style=sysv", "hash-style", "sysv"
    · equal "hash-style=gnu", "hash-style", "gnu"
    · equal "hash-style=both", "hash-style", "both"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "orphan-handling=place", "orphan-handling", "place"
    · equal "orphan-handling=warn", "orphan-handling", "warn"
    · equal "orphan-handling=error", "orphan-handling", "error"
    · equal "orphan-handling=discard", "orphan-handling", "discard"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "unresolved-symbols=ignore-all", "unresolved-symbols", "ignore-all"
    · equal "unresolved-symbols=report-all", "unresolved-symbols", "report-all"
    · equal "unresolved-symbols=ignore-in-object-files", "unresolved-symbols", "ignore-in-object-files"
    · equal "unresolved-symbols=ignore-in-shared-libs", "unresolved-symbols", "ignore-in-shared-libs"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "build-id=none", "build-id", "none"
    · equal "build-id=uuid", "build-id", "uuid"
    · equal "build-id=sha1", "build-id", "sha1"
    · equal "build-id=tree", "build-id", "tree"
    · equal "build-id=md5", "build-id", "md5"
    · equal "build-id=fast", "build-id", "fast"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "compress-debug-sections=none", "compress-debug-sections", "none"
    · equal "compress-debug-sections=zlib", "compress-debug-sections", "zlib"
    · equal "compress-debug-sections=zlib-gabi", "compress-debug-sections", "zlib-gabi"
    · exact (other rfl).elim
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "pack-dyn-relocs=none", "pack-dyn-relocs", "none"
    · equal "pack-dyn-relocs=relr", "pack-dyn-relocs", "relr"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "demangle=none", "demangle", "none"
    · equal "demangle=auto", "demangle", "auto"
    · equal "demangle=gnu-v3", "demangle", "gnu-v3"
    · equal "demangle=java", "demangle", "java"
    · equal "demangle=gnat", "demangle", "gnat"
    · equal "demangle=dlang", "demangle", "dlang"
    · equal "demangle=rust", "demangle", "rust"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "sort-common=descending", "sort-common", "descending"
    · equal "sort-common=ascending", "sort-common", "ascending"
  · obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := value
    · equal "sort-section=name", "sort-section", "name"
    · equal "sort-section=alignment", "sort-section", "alignment"

/-- What the reference does for the options in `bases`. LLD's flavor reads a decimal number after `--image-base`. -/
def based (w : String) (s : State) (x : String) : LinkObjects.ResultOf State := do
  let address ← if w == "--image-base" && s.job.options.flavor == some .lld then numeral x else hexadecimal x
  return s.loading fun l =>
    if w = "-Ttext" then {l with starts := (".text",address)::l.starts} else if w = "-Tdata" then {l with starts := (".data",address)::l.starts}
    else if w = "-Tbss" then {l with starts := (".bss",address)::l.starts} else {l with base := some address}

/-- What such an option asks for. -/
def placement (w : String) (n : Std.U64) : Choice :=
  if w = "-Ttext" then .Text n else if w = "-Tdata" then .Data n else if w = "-Tbss" then .Bss n else .Base n

theorem based_gnu {w x : String} {s : State} {n : Nat} {base : Std.U64} (h : w ∈ bases) (gnu : s.job.options.flavor = some .gnu)
    (read : hexadecimal x = .ok n) (is : base.val = n) : based w s x = chose (placement w base) s := by
  have other : (some LinkObjects.Flavor.gnu == some LinkObjects.Flavor.lld) = false := rfl
  simp only [based,gnu,other,Bool.and_false,Bool.false_eq_true,↓reduceIte,read]
  subst is
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain rfl | rfl | rfl | rfl | rfl := h <;> simp only [placement,String.reduceEq,↓reduceIte] <;> rfl

theorem read_base {w : String} (h : w ∈ bases) : ∃ n, ∀ (s : State) (x : String) (rest : List String),
    parse s (w::x::rest) = based w (noted s n) x >>= (parse · rest) ∧
    parse s ((w ++ "=" ++ x)::rest) = based w (noted s n) x >>= (parse · rest) := by
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain rfl | rfl | rfl | rfl | rfl := h
  · refine ⟨"image-base",fun s x rest => ?_⟩
    have one : parse s ("--image-base"::x::rest) = based "--image-base" (noted s "image-base") x >>= (parse · rest) :=
      (read_valued (n := "image-base") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl
    exact ⟨one,(read_long (n := "image-base") _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel)).trans one⟩
  · refine ⟨"Ttext-segment",fun s x rest => ?_⟩
    have one : parse s ("-Ttext-segment"::x::rest) = based "-Ttext-segment" (noted s "Ttext-segment") x >>= (parse · rest) :=
      (read_valued (n := "Ttext-segment") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl
    exact ⟨one,(read_dash (n := "Ttext-segment") _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans one⟩
  · refine ⟨"Ttext",fun s x rest => ?_⟩
    have one : parse s ("-Ttext"::x::rest) = based "-Ttext" (noted s "Ttext") x >>= (parse · rest) :=
      (read_valued (n := "Ttext") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl
    exact ⟨one,(read_dash (n := "Ttext") _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans one⟩
  · refine ⟨"Tdata",fun s x rest => ?_⟩
    have one : parse s ("-Tdata"::x::rest) = based "-Tdata" (noted s "Tdata") x >>= (parse · rest) :=
      (read_valued (n := "Tdata") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl
    exact ⟨one,(read_dash (n := "Tdata") _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans one⟩
  · refine ⟨"Tbss",fun s x rest => ?_⟩
    have one : parse s ("-Tbss"::x::rest) = based "-Tbss" (noted s "Tbss") x >>= (parse · rest) :=
      (read_valued (n := "Tbss") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl
    exact ⟨one,(read_dash (n := "Tbss") _ _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans one⟩

#print axioms read_choice
#print axioms read_base

#print axioms read_setting
#print axioms read_named
end CommandSettings
