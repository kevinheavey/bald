import CommandLine

/-! An option and its value in one word, such as `-L/usr/lib` or `--output=x`.
The reference reads it like two words. Bald's driver splits it before `step`. -/
open LinkReference.Command CommandWords CommandTables CommandOptions CommandLine CommandRead CommandSettings
namespace CommandSpelled

/-- The options of `choices` that also take the value from the next word. LLD and gold only know
`--icf=MODE`, and the value of `--build-id` is optional. -/
def separate : List String :=
  ["--hash-style","--orphan-handling","--unresolved-symbols","--compress-debug-sections","--pack-dyn-relocs","--sort-section"]

/-- The words that Bald reads without a value in the same word, except files. -/
def tableWords : List String := ["-","-z","-m","-plugin","--dll"] ++ choices.map (·.1) ++ bases ++ askers ++
  requests.map (·.1) ++ scopes.map (·.1) ++ sections.map (·.1) ++ removals.map (·.1) ++ kinds.map (·.1) ++ modes.map (·.1) ++
  operands.map (·.1) ++ settings.map (·.1) ++ names.map (·.1)

/-- Names of other linkers and ports. -/
def foreign : List String :=
  ["-emit-stub-syms","-enable-extra-pe-debug","-end-lib","-error-limit","-execute-only","-extend-branches","-undefined-glob",
   "-use-android-relr-tags","-use-blx","-optimize-bb-jumps","-opt-remarks-","-opt-remarks-filename","-opt-remarks-format",
   "-opt-remarks-hotness-threshold","-opt-remarks-passes","-opt-remarks-with-hotness","-hash-bucket-empty-fraction","-help-all",
   "-help-hidden","-fat-lto-objects","-filler","-fix-arm1176","-fix-cortex-a8","-fix-stm32l4xx-629360","-fix-v4bx",
   "-fix-v4bx-interworking","-flavor","-forceinteg","-fork","-fortran-common","-full-shutdown","-base_file",
   "-basic-block-sections","-be32","-be8","-bp-compression-sort","-bp-compression-sort-section",
   "-bp-compression-sort-startup-functions","-bp-startup-sort","-branch-to-branch","-bss-plt",
   "-build-id-chunk-size-for-treehash","-build-id-min-file-size-for-treehash"]

/-- GNU ld completes the start of such a name. -/
def completions : List String :=
  ["-eh-frame-hdr","-embedded-relocs","-emit-relocs","-enable-linker-version","-enable-new-dtags",
   "-enable-non-contiguous-regions-warnings","-end-group","-entry","-error-execstack","-error-handling-script",
   "-error-rwx-segments","-error-unresolved-symbols","-exclude-libs","-export-dynamic-symbol-list","-undefined-version",
   "-unique","-unresolved-symbols","-orphan-handling","-out-implib","-hash-size","-hash-style","-help","-fatal-warnings",
   "-filter","-fini","-fix-cortex-a53-835769","-fix-cortex-a53-843419","-flto-partition","-force-exe-suffix",
   "-force-group-allocation","-format","-fuse-ld","-build-id"]

def starts (n w : String) : Bool := n.toByteArray.data.toList.isPrefixOf w.toByteArray.data.toList

/-- The words of the tables that start with one of `glueing`. -/
def letterWords : List String :=
  ["-z","-flto","-u","-I","-o","-e","-L","-l","-export-dynamic","-fini","-P","-f","-h","-y","-A",
   "-build-id","-eh-frame-hdr","-emit-relocs","-enable-new-dtags","-end-group","-end-lib","-error-execstack",
   "-error-rwx-segments","-error-unresolved-symbols","-fat-lto-objects","-fatal-warnings","-force-exe-suffix",
   "-fork","-fortran-common","-b","-F","-G","-entry","-exclude-libs","-filter","-flto-partition","-hash-size",
   "-hash-style","-orphan-handling","-undefined","-unresolved-symbols","-R"]

/-- The other letters. GNU ld has long names that start with them. -/
def opening : List String := ["-e","-u","-o","-h","-f","-A","-b","-G"]

/-- Bald leaves a word such as `-library` or `-eh` to its handlers of long names. -/
def clash (w x : String) : Bool := letterWords.contains (w ++ x) ||
  w == "-l" && ["-library","-library-path","-large-address-aware"].contains (cut (w ++ x)).1 ||
  opening.contains w && (foreign.contains (cut (w ++ x)).1 || completions.any (starts (cut (w ++ x)).1 ·))

/-- The reference knows this long option, and it can have a value. -/
def pairs (w : String) : Bool := match longName w with
  | some n => (valued n).isSome
  | none => false

/-- The reference knows this word as a long option that never takes the next word. -/
def flag (w : String) : Bool := match longName w with
  | some n => (nullary n).isSome && ((valued n).isNone || optionalValue.contains n)
  | none => false

/-- The first line spells some options of the second, a covered one, with their value in the same word. -/
inductive Spelled : List String → List String → Prop
  | nil : Spelled [] []
  | file {w raw ws} : isFile w = true → Spelled raw ws → Spelled (w::raw) (w::ws)
  | scope {w o raw ws} : scopes.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | kept {w o raw ws} : sections.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | removal {w o raw ws} : removals.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | kind {w m raw ws} : kinds.lookup w = some m → Spelled raw ws → Spelled (w::raw) (w::ws)
  | value {w o x raw ws} : operands.lookup w = some o → Spelled raw ws → Spelled (w::x::raw) (w::x::ws)
  | keyword {w k raw ws} : Keyword w k → Spelled raw ws → Spelled ("-z"::w::raw) ("-z"::w::ws)
  | machine {w target raw ws} : targets.lookup w = some target → Spelled raw ws → Spelled ("-m"::w::raw) ("-m"::w::ws)
  | setting {w o raw ws} : settings.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | named {w o x raw ws} : names.lookup w = some o → Spelled raw ws → Spelled (w::x::raw) (w::x::ws)
  | choice {w x c raw ws} : choice w x = some c → Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) ((w ++ "=" ++ x)::ws)
  | divided {w x c raw ws} : choice w x = some c → w ∈ separate → Spelled raw ws → Spelled (w::x::raw) ((w ++ "=" ++ x)::ws)
  | base {w x n raw ws} : w ∈ bases → hexadecimal x = .ok n → Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) ((w ++ "=" ++ x)::ws)
  | away {w x n raw ws} : w ∈ bases → hexadecimal x = .ok n → Spelled raw ws → Spelled (w::x::raw) ((w ++ "=" ++ x)::ws)
  | request {w o raw ws} : requests.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | asked {w x raw ws} : w ∈ askers → CommandRequests.fine w x → Spelled raw ws → Spelled (w::x::raw) (w::x::ws)
  | equal {w x raw ws} : w ∈ askers → CommandRequests.fine w x → Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) (w::x::ws)
  | identity {x id raw ws} : LinkFinish.hexBytes x = .ok id → Spelled raw ws →
      Spelled (("--build-id" ++ "=" ++ ("0x" ++ x))::raw) (("--build-id" ++ "=" ++ ("0x" ++ x))::ws)
  | level {x n raw ws} : numeral x = .ok n → Spelled raw ws → Spelled (("-O" ++ x)::raw) (("-O" ++ x)::ws)
  /-- Only files can follow this word. -/
  | last : Spelled ["--"] []
  | plugin {x raw ws} : Spelled raw ws → Spelled ("-plugin"::x::raw) ("-plugin"::x::ws)
  | hint {x raw ws} : ("jobs=".toList.isPrefixOf x.toList) = false → Spelled raw ws → Spelled (("-plugin-opt=" ++ x)::raw) (("-plugin-opt=" ++ x)::ws)
  | long {w o x raw ws} : operands.lookup w = some o → w ∈ ["--undefined","--output","--entry","--library-path","--library","--dynamic-linker","-dynamic-linker"] →
      Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) (w::x::ws)
  | apart {w o x raw ws} : names.lookup w = some o → w ∈ joining → Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) (w::x::ws)
  /-- A name such as `-undefined` is a long option with one dash. -/
  | short {w o x raw ws} : operands.lookup w = some o → w ∈ letters → x ≠ "" → clash w x = false → longName (w ++ x) = none →
      abbreviates (w ++ x) = false → Spelled raw ws → Spelled ((w ++ x)::raw) (w::x::ws)
  /-- `-yNAME`, `-PNAME`, `-FNAME`, `-hNAME`, `-fNAME` and `-ANAME`. -/
  | tight {w o x raw ws} : w ∈ ["-y","-P","-F","-h","-f","-A"] → names.lookup ((aliases.lookup w).getD w) = some o → x ≠ "" → clash w x = false →
      longName (w ++ x) = none → abbreviates (w ++ x) = false → Spelled raw ws → Spelled ((w ++ x)::raw) ((aliases.lookup w).getD w::x::ws)
  /-- `-bbinary` and `-G8`. -/
  | joint {w d x raw ws} : aliases.lookup w = some d → d ∈ askers → CommandRequests.fine d x → x ≠ "" → clash w x = false →
      longName (w ++ x) = none → abbreviates (w ++ x) = false → Spelled raw ws → Spelled ((w ++ x)::raw) (d::x::ws)
  /-- `-znow`. -/
  | key {w k raw ws} : Keyword w k → w ≠ "" → clash "-z" w = false → longName ("-z" ++ w) = none → abbreviates ("-z" ++ w) = false →
      Spelled raw ws → Spelled (("-z" ++ w)::raw) ("-z"::w::ws)
  /-- `-R/lib`. -/
  | folder {x raw ws} : x ≠ "" → clash "-R" x = false → longName ("-R" ++ x) = none → abbreviates ("-R" ++ x) = false →
      Spelled raw ws → Spelled (("-R" ++ x)::raw) ("--just-symbols"::x::ws)
  /-- `-melf_x86_64`. -/
  | emulation {w target raw ws} : targets.lookup w = some target → Spelled raw ws → Spelled (("-m" ++ w)::raw) ("-m"::w::ws)
  /-- `-hash-style=gnu` for `--hash-style=gnu`. -/
  | joined {d w x raw ws} : dashes.lookup d = some w → aliases.lookup d = none → pairs w = true → (w ++ "=" ++ x).toByteArray.size < 2^31 → Spelled ((w ++ "=" ++ x)::raw) ws →
      Spelled ((d ++ "=" ++ x)::raw) ws
  | package {x raw ws} : ("--package-metadata" ++ "=" ++ x).toByteArray.size < 2^31 → Spelled raw ws →
      Spelled (("--package-metadata" ++ "=" ++ x)::raw) (("--package-metadata" ++ "=" ++ x)::ws)
  | runpath {d x raw ws} : runpaths.lookup d = some "--rpath" → Spelled raw ws → Spelled (d::x::raw) ("--just-symbols"::x::ws)
  | running {d x raw ws} : d ∈ ["--just-symbols","-just-symbols"] → (d ++ "=" ++ x).toByteArray.size < 2^31 → Spelled raw ws →
      Spelled ((d ++ "=" ++ x)::raw) ("--just-symbols"::x::ws)
  | plugged {x raw ws} : Spelled raw ws → Spelled (("-plugin" ++ "=" ++ x)::raw) ("-plugin"::x::ws)
  /-- `-gc-sections` for `--gc-sections`, or `-F` for `--filter`. -/
  | dashed {d w raw ws} : dashes.lookup d = some w → (raw = [] → flag w = true) → Spelled (w::raw) ws → Spelled (d::raw) ws

theorem covered {raw ws : List String} (h : Spelled raw ws) : Covered ws := by
  induction h with
  | nil => exact .nil
  | file a _ ih => exact .file a ih
  | scope a _ ih => exact .scope a ih
  | kept a _ ih => exact .kept a ih
  | removal a _ ih => exact .removal a ih
  | kind a _ ih => exact .kind a ih
  | value a _ ih => exact .value a ih
  | keyword a _ ih => exact .keyword a ih
  | machine a _ ih => exact .machine a ih
  | setting a _ ih => exact .setting a ih
  | named a _ ih => exact .named a ih
  | choice a _ ih => exact .choice a ih
  | divided a _ _ ih => exact .choice a ih
  | request a _ ih => exact .request a ih
  | asked a f _ ih => exact .asked a f ih
  | equal a f _ ih => exact .asked a f ih
  | identity a _ ih => exact .identity a ih
  | base a n _ ih => exact .base a n ih
  | away a n _ ih => exact .base a n ih
  | apart a _ _ ih => exact .named a ih
  | level a _ ih => exact .level a ih
  | last => exact .nil
  | joint _ a f _ _ _ _ _ ih => exact .asked a f ih
  | plugin _ ih => exact .plugin ih
  | hint a _ ih => exact .hint a ih
  | long a _ _ ih => exact .value a ih
  | short a _ _ _ _ _ _ ih => exact .value a ih
  | tight _ a _ _ _ _ _ ih => exact .named a ih
  | key a _ _ _ _ _ ih => exact .keyword a ih
  | folder _ _ _ _ _ ih => exact .runpath ih
  | emulation a _ ih => exact .machine a ih
  | package _ _ ih => exact .package ih
  | runpath _ _ ih => exact .runpath ih
  | running _ _ _ ih => exact .runpath ih
  | plugged _ ih => exact .plugin ih
  | joined _ _ _ _ _ ih => exact ih
  | dashed _ _ _ ih => exact ih

/-- The reference finds this long option behind one dash too. -/
def alike (n : String) : Bool := cut n = (n,none) && !(n.length < 2) && !n.startsWith "-" && !attaches n && !misread.contains n &&
  !n.toList.contains '=' &&
  match valued n with
  | some _ => !optionalValue.contains n || (nullary n).isSome
  | none => (nullary n).isSome

theorem long_two (n : String) : longName ("--" ++ n) = some n := by
  have text : (("--" ++ n).drop 2).toString = n := String.toList_inj.mp (by simp)
  have two : ("--" ++ n).startsWith "--" = true := by simp
  simp only [longName,two,text,↓reduceIte]

theorem long_one {r n : String} (size : ¬ r.length < 2) (first : r.startsWith "-" = false) (front : (cut r).1 = n)
    (free : attaches n = false ∧ misread.contains n = false) (known : ((nullary n).isSome || (valued n).isSome) = true) :
    longName ("-" ++ r) = some r := by
  have text : (("-" ++ r).drop 1).toString = r := String.toList_inj.mp (by simp)
  have two : ("-" ++ r).startsWith "--" = false := by
    cases l : r.toList with
    | nil => simp [← String.length_toList,l] at size
    | cons d ds =>
      have : d ≠ '-' := by
        rintro rfl
        simp only [String.startsWith_string_eq_false_iff,show "-".toList = ['-'] from rfl,l] at first
        exact first ⟨ds,rfl⟩
      simp only [String.startsWith_string_eq_false_iff,String.toList_append,l,show "-".toList = ['-'] from rfl,
        show "--".toList = ['-','-'] from rfl]
      rintro ⟨r,e⟩
      simp only [List.cons_append,List.nil_append,List.cons.injEq,true_and] at e
      exact this e.1.symm
  have one : ("-" ++ r).startsWith "-" = true := by simp
  have three : ¬ ("-" ++ r).length < 3 := by
    simp only [String.length_append,show "-".length = 1 from rfl]; omega
  unfold longName
  simp only [text,two,one,three,front,free.1,free.2]
  simp [known]

theorem read_alike {s : State} {n : String} (h : alike n = true) {raw : List String}
    (more : raw = [] → flag ("--" ++ n) = true) : parse s (("-" ++ n)::raw) = parse s (("--" ++ n)::raw) := by
  simp only [alike,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨whole_,size⟩,first⟩,free⟩,free'⟩,_⟩,known⟩ := h
  have named_ : ((nullary n).isSome || (valued n).isSome) = true := by
    revert known
    cases valued n <;> simp
  have one := long_one size first (by rw [whole_]) ⟨free,free'⟩ named_
  have long := long_two n
  cases v : (valued n).isSome && !optionalValue.contains n with
  | false =>
    have some_ : (nullary n).isSome = true := by
      revert known v
      cases valued n <;> cases optionalValue.contains n <;> simp
    obtain ⟨f,read⟩ := Option.isSome_iff_exists.mp some_
    rw [read_switch raw one whole_ size v read,read_switch raw long whole_ size v read]
  | true =>
    rw [Bool.and_eq_true,Bool.not_eq_true'] at v
    obtain ⟨f,read⟩ := Option.isSome_iff_exists.mp v.1
    cases raw with
    | nil =>
      have := more rfl
      unfold flag at this
      rw [long] at this
      simp only [read,v.2,Option.isNone_some,Bool.or_self,Bool.and_false,Bool.false_eq_true] at this
    | cons x raw => rw [read_valued x raw one whole_ size v.2 read,read_valued x raw long whole_ size v.2 read]

theorem singles_alike : ∀ n ∈ singles, alike n = true := List.all_eq_true.mp (by decide +kernel)

/-- The reference reads these alike with any number of dashes. -/
theorem flips_alike : ∀ n ∈ flips, alike n = true ∧ flag ("-" ++ n) = flag ("--" ++ n) ∧
    (pairs ("-" ++ n) = true → pairs ("--" ++ n) = true) := by decide +kernel

theorem read_double {s : State} {d w : String} (row : dashes.lookup d = some w) {raw : List String}
    (more : raw = [] → flag w = true) : parse s (d::raw) = parse s (w::raw) := by
  rcases in_dashes (lookup_mem row) with m | m | m
  rotate_right
  · obtain ⟨n,k,e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨same,flags,_⟩ := flips_alike n k
    exact (read_alike same fun e => flags.symm.trans (more e)).symm
  · cases raw with
    | nil =>
      have no : ∀ r ∈ aliases, flag r.2 = false := by decide +kernel
      cases (no _ m).symm.trans (more rfl)
    | cons x raw =>
      simp only [aliases,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
      obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := m
      · exact (read_short_valued (n := "format") x raw (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) rfl).trans (read_valued (n := "format") x raw (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) rfl).symm
      · exact (read_short_valued (n := "filter") x raw (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) rfl).trans (read_valued (n := "filter") x raw (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) rfl).symm
      · exact (read_short_valued (n := "gpsize") x raw (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (by decide +kernel) (by decide +kernel) rfl).trans (read_valued (n := "gpsize") x raw (by decide +kernel) (by decide +kernel)
            (by decide +kernel) (by decide +kernel) rfl).symm
  obtain ⟨n,k,e⟩ := List.mem_map.mp m
  cases e
  exact read_alike (singles_alike n k) more

theorem targets_alike : ∀ r ∈ targets, r.1 ≠ "" ∧ longName ("-m" ++ r.1) = none ∧ abbreviates ("-m" ++ r.1) = false ∧
    shortNullary.lookup ("-m" ++ r.1) = none := by
  have all : ∀ w ∈ targets.map (·.1), w ≠ "" ∧ longName ("-m" ++ w) = none ∧ abbreviates ("-m" ++ w) = false ∧
      shortNullary.lookup ("-m" ++ w) = none := by decide +kernel
  exact fun r m => all _ (List.mem_map_of_mem m)

theorem read_emulation {s : State} {w : String} {target} (row : targets.lookup w = some target) {raw : List String} :
    parse s (("-m" ++ w)::raw) = parse s ("-m"::w::raw) := by
  obtain ⟨some_,other,full,no⟩ := targets_alike _ (lookup_mem row)
  exact read_attached (n := "m") (d := 'm') _ _ some_ rfl other (by decide) (by decide) no (by decide +kernel) rfl
    (by decide +kernel) (by decide +kernel) full

/-- The same with a value after `=`. -/
theorem read_twin {s : State} {n x : String} (h : alike n = true) (value : pairs ("--" ++ n) = true) {raw : List String} :
    parse s (("-" ++ n ++ "=" ++ x)::raw) = parse s (("--" ++ n ++ "=" ++ x)::raw) := by
  simp only [alike,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨⟨⟨⟨whole_,size⟩,first⟩,free⟩,free'⟩,plain⟩,_⟩ := h
  simp only [pairs,long_two] at value
  obtain ⟨f,read⟩ := Option.isSome_iff_exists.mp value
  have cutting : cut (n ++ "=" ++ x) = (n,some x) := cut_joined x (by simpa using plain)
  have front : (n ++ "=" ++ x).startsWith "-" = false := by
    cases l : n.toList with
    | nil => simp [← String.length_toList,l] at size
    | cons c cs => simpa [String.toList_append,l] using first
  have long : ¬ (n ++ "=" ++ x).length < 2 := by
    simp only [String.length_append]; omega
  have one := long_one long front (by rw [cutting]) ⟨free,free'⟩ (by simp [read])
  have two := long_two (n ++ "=" ++ x)
  rw [show "-" ++ n ++ "=" ++ x = "-" ++ (n ++ "=" ++ x) by simp only [String.append_assoc],
    show "--" ++ n ++ "=" ++ x = "--" ++ (n ++ "=" ++ x) by simp only [String.append_assoc],
    read_joined raw one cutting size read,read_joined raw two cutting size read]
theorem read_pair {s : State} {d w x : String} (row : dashes.lookup d = some w) (long : aliases.lookup d = none) (value : pairs w = true)
    {raw : List String} : parse s ((d ++ "=" ++ x)::raw) = parse s ((w ++ "=" ++ x)::raw) := by
  rcases in_dashes (lookup_mem row) with m | m | m
  · have found : ∀ r ∈ aliases, (aliases.lookup r.1).isSome = true := by decide +kernel
    have := found _ m
    rw [long] at this
    cases this
  · obtain ⟨n,k,e⟩ := List.mem_map.mp m
    cases e
    exact read_twin (singles_alike n k) value
  · obtain ⟨n,k,e⟩ := List.mem_map.mp m
    cases e
    obtain ⟨same,_,two⟩ := flips_alike n k
    exact (read_twin same (two value)).symm

-- A single table check supplies the premises common to both spellings.
private theorem read_joined {s : State} {w : String} (n x : String) (rest : List String)
    (h : '=' ∉ n.toList ∧ ¬ n.length < 2 ∧ optionalValue.contains n = false ∧
      (valued n).isSome = true ∧ cut n = (n,none))
    (spell : w = "--" ++ n ∨ w = "-" ++ n ∧ n.startsWith "-" = false ∧ attaches n = false ∧ misread.contains n = false) :
    parse s ((w ++ "=" ++ x)::rest) = parse s (w::x::rest) := by
  obtain ⟨plain,size,v,k,whole⟩ := h
  obtain ⟨f,read⟩ := Option.isSome_iff_exists.mp k
  rcases spell with rfl | ⟨rfl,first,free⟩
  · exact read_long _ _ rfl plain size v read (long_two n) whole
  · have one := long_one size first (congrArg Prod.fst whole) free (by simp [read])
    exact read_dash _ _ rfl plain size v read one whole first free

local macro "in_dash " n:term : tactic => `(tactic| exact read_joined $n _ _ (by decide +kernel) (.inr ⟨rfl, by decide +kernel⟩))
local macro "in_long " n:term : tactic => `(tactic| exact read_joined $n _ _ (by decide +kernel) (.inl rfl))

theorem read_plugged (s : State) (x : String) (rest : List String) :
    parse s (("-plugin" ++ "=" ++ x)::rest) = parse s ("-plugin"::x::rest) := by
  in_dash "plugin"

theorem read_running {d : String} (named : d ∈ ["--just-symbols","-just-symbols"]) (s : State) (x : String) (rest : List String) :
    parse s ((d ++ "=" ++ x)::rest) = parse s ("--just-symbols"::x::rest) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  obtain rfl | rfl := named
  rotate_left
  · refine Eq.trans ?_ ((read_runpath (d := "-just-symbols") rfl s x rest).trans (read_runpath rfl s x rest).symm)
    in_dash "just-symbols"
  in_long "just-symbols"

set_option maxHeartbeats 1000000 in
/-- The reference reads both lines alike. -/
theorem same_line {raw ws : List String} (h : Spelled raw ws) : ∀ s, parse s raw = parse s ws := by
  have none_ {w x : String} (two : w.length = 2) (some_ : x ≠ "") : shortNullary.lookup (w ++ x) = none := by
    have keys : ∀ r ∈ shortNullary, r.1.length = 2 := by decide +kernel
    cases e : shortNullary.lookup (w ++ x) with
    | none => rfl
    | some n =>
      have := keys _ (lookup_mem e)
      have more : x.length ≠ 0 := by simpa using some_
      simp only [String.length_append,two] at this
      omega
  induction h with
  | nil => exact fun _ => rfl
  | file a _ ih => intro s; rw [read_file _ a,read_file _ a,ih]
  | scope a _ ih => intro s; obtain ⟨n,read⟩ := read_scope (lookup_mem a); rw [read,read,funext ih]
  | kept a _ ih => intro s; obtain ⟨n,read⟩ := read_section (lookup_mem a); rw [read,read,ih]
  | removal a _ ih => intro s; obtain ⟨n,read⟩ := read_removal (lookup_mem a); rw [read,read,ih]
  | kind a _ ih => intro s; obtain ⟨n,read⟩ := read_kind (lookup_mem a); rw [read,read,funext ih]
  | value a _ ih => intro s; obtain ⟨n,read⟩ := read_value (lookup_mem a); rw [read,read,funext ih]
  | keyword a _ ih => intro s; rw [read_keyword a,read_keyword a,ih]
  | machine a _ ih => intro s; rw [read_machine (lookup_mem a),read_machine (lookup_mem a),ih]
  | setting a _ ih => intro s; obtain ⟨n,read⟩ := read_setting (lookup_mem a); rw [read,read,ih]
  | named a _ ih => intro s; obtain ⟨n,read⟩ := read_named (lookup_mem a); rw [read,read,funext ih]
  | choice a _ ih => intro s; obtain ⟨n,read⟩ := read_choice a; rw [read,read,funext ih]
  | request a _ ih => intro s; obtain ⟨n,read⟩ := CommandRequests.read_request (lookup_mem a); rw [read,read,funext ih]
  | asked a f _ ih => intro s; obtain ⟨n,read⟩ := CommandRequests.read_asked a; rw [(read _ _ _ f).1,(read _ _ _ f).1,funext ih]
  | equal a f _ ih => intro s; obtain ⟨n,read⟩ := CommandRequests.read_asked a; rw [(read _ _ _ f).2,(read _ _ _ f).1,funext ih]
  | identity a _ ih => intro s; rw [CommandIdentity.read_identity _ _ _ a,CommandIdentity.read_identity _ _ _ a,ih]
  | base a _ _ ih => intro s; obtain ⟨n,read⟩ := read_base a; rw [(read _ _ _).2,(read _ _ _).2,funext ih]
  | away a _ _ ih => intro s; obtain ⟨n,read⟩ := read_base a; rw [(read _ _ _).1,(read _ _ _).2,funext ih]
  | divided o a _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_choice o
    refine Eq.trans (Eq.symm ?_) (((read s _).trans (congrArg _ (funext ih))).trans (read s _).symm)
    simp only [separate,List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl | rfl := a
    · in_long "hash-style"
    · in_long "orphan-handling"
    · in_long "unresolved-symbols"
    · in_long "compress-debug-sections"
    · in_long "pack-dyn-relocs"
    · in_long "sort-section"
  | apart o a _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_named (lookup_mem o)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    simp only [joining,List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl := a
    · cases o
    · cases o
    · cases o
    · cases o
    · cases o
    · cases o
    · cases o
    · in_long "rpath"
    · in_dash "rpath"
    · in_long "rpath-link"
    · in_dash "rpath-link"
    · in_long "init"
    · in_dash "init"
    · in_long "fini"
    · in_dash "fini"
    · in_long "audit"
    · in_long "depaudit"
    · in_long "filter"
    · in_long "auxiliary"
    · in_long "sysroot"
    · in_long "ignore-unresolved-symbol"
    · in_long "require-defined"
    · in_long "keep-unique"
    · in_long "wrap"
    · in_long "soname"
    · in_dash "soname"
    · in_long "dependency-file"
    · in_long "trace-symbol"
    · in_long "architecture"
    · in_dash "Map"
    · in_long "Map"
  | level number _ ih => intro s; rw [read_level number,read_level number,ih]
  | last => intro s; simp [parse]
  | @joint w d x raw _ row a f some_ _ other full _ ih =>
    intro s
    obtain ⟨n,read⟩ := CommandRequests.read_asked a
    refine Eq.trans ?_ ((read s _ _ f).1.trans ((congrArg _ (funext ih)).trans (read s _ _ f).1.symm))
    have m := lookup_mem row
    simp only [aliases,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := m
    · exact (read_attached (n := "format") (d := 'b') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full).trans (read_double (d := "-b") (w := "--format") rfl nofun)
    · exact absurd a (by decide +kernel)
    · exact (read_attached (n := "gpsize") (d := 'G') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full).trans (read_double (d := "-G") (w := "--gpsize") rfl nofun)
  | plugin _ ih => intro s; rw [read_plugin,read_plugin,ih]
  | hint _ _ ih => intro s; rw [read_hint,read_hint,ih]
  | long o a _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_value (lookup_mem o)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := a
    · in_long "undefined"
    · in_long "output"
    · in_long "entry"
    · in_long "library-path"
    · in_long "library"
    · in_long "dynamic-linker"
    · in_dash "dynamic-linker"
  | @short _ _ _ raw _ o a some_ _ other full _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_value (lookup_mem o)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    have at_once := fun n d letters dash plain b h c {f} (k : valued n = some f) =>
      read_attached (s := s) (n := n) (d := d) _ raw some_ letters other dash plain
        (none_ (by rw [← String.length_toList,letters]; rfl) some_) b k h c full
    simp only [CommandTables.letters,List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := a
    · exact at_once "library-path" 'L' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · exact at_once "library" 'l' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · exact at_once "entry" 'e' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · exact at_once "undefined" 'u' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · cases o
    · cases o
    · exact at_once "I" 'I' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · exact at_once "output" 'o' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · cases o
    · cases o
    · cases o
  | @tight w o x raw _ m look some_ _ other full _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_named (lookup_mem look)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    obtain rfl | rfl | rfl | rfl | rfl | rfl := m
    rotate_right 3
    · exact read_attached (n := "soname") (d := 'h') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full
    · exact read_attached (n := "auxiliary") (d := 'f') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full
    · exact read_attached (n := "architecture") (d := 'A') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full
    · exact read_attached (n := "trace-symbol") (d := 'y') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full
    · exact read_attached (n := "depaudit") (d := 'P') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full
    · exact (read_attached (n := "filter") (d := 'F') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
        (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full).trans (read_double (d := "-F") (w := "--filter") rfl nofun)
  | @key w _ raw _ a some_ _ other full _ ih =>
    intro s
    exact (read_attached (n := "z") (d := 'z') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full).trans (by rw [read_keyword a,read_keyword a,ih])
  | @folder x raw _ some_ _ other full _ ih =>
    intro s
    exact (read_attached (n := "just-symbols") (d := 'R') _ raw some_ rfl other (by decide) (by decide) (none_ (by decide +kernel) some_)
      (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) full).trans (by rw [read_runpath (d := "-R") rfl,read_runpath rfl,funext ih])
  | emulation a _ ih =>
    intro s
    rw [read_emulation a]
    rw [read_machine (lookup_mem a),read_machine (lookup_mem a),ih]
  | package _ _ ih => intro s; rw [read_package,read_package,funext ih]
  | runpath row _ ih => intro s; rw [read_runpath row,read_runpath rfl,funext ih]
  | plugged _ ih => intro s; rw [read_plugged,read_plugin,read_plugin,ih]
  | running a _ _ ih => intro s; rw [read_running a,read_runpath rfl,read_runpath rfl,funext ih]
  | joined row long value _ _ ih => intro s; rw [read_pair row long value,ih]
  | dashed row more _ ih => intro s; rw [read_double row more,ih]

/-- What a word after `-z` with a number asks for. -/
def sized (w : String) : Option Word := if w = "start-stop-visibility=hidden" then some (.feature .HiddenMarkers) else match cut w with
  | (_,none) => none
  | (key,some x) => match numeral x with
    | .error _ => none
    | .ok n =>
      if key = "max-page-size" ∧ 4096 ≤ n ∧ n ≤ 2^30 ∧ 2^n.log2 = n then some (.page n)
      else if key = "stack-size" ∧ n < 2^63 then some (.stack n) else none

theorem of_sized {w k} (h : sized w = some k) : Keyword w k := by
  unfold sized at h
  split at h
  · rename_i is
    subst is
    cases h
    exact .hidden
  split at h
  · cases h
  rename_i key x e
  obtain rfl := of_cut e
  split at h
  · cases h
  rename_i n read
  split at h
  · rename_i f
    obtain ⟨rfl,a,b,c⟩ := f
    cases h
    exact .page read a b c
  split at h
  · rename_i f
    obtain ⟨rfl,a⟩ := f
    cases h
    exact .stack read a
  · cases h

/-- The option in `bases` and its value, if the value is an address. -/
def based? (w : String) : Option (String × String) := match cut w with
  | (n,some x) => if n ∈ bases ∧ (hexadecimal x).toOption.isSome then some (n,x) else none
  | _ => none

theorem address_some {x : String} (h : (hexadecimal x).toOption.isSome = true) : ∃ n, hexadecimal x = .ok n := by
  cases e : hexadecimal x with
  | ok n => exact ⟨n,rfl⟩
  | error _ => rw [e] at h; cases h

theorem number_some {x : String} (h : (numeral x).toOption.isSome = true) : ∃ n, numeral x = .ok n := by
  cases e : numeral x with
  | ok n => exact ⟨n,rfl⟩
  | error _ => rw [e] at h; cases h

theorem of_based {w p} (h : based? w = some p) : w = p.1 ++ "=" ++ p.2 ∧ p.1 ∈ bases ∧ ∃ n, hexadecimal p.2 = .ok n := by
  unfold based? at h
  split at h
  · rename_i n x e
    split at h
    · rename_i f
      cases h
      exact ⟨of_cut e,f.1,address_some f.2⟩
    · cases h
  · cases h

/-- The option in `askers` and its value, if they are in one word. -/
def equals (w : String) : Option (String × String) := match cut w with
  | (n,some x) => if n ∈ askers ∧ CommandRequests.fine n x then some (n,x) else none
  | _ => none

theorem of_equals {w p} (h : equals w = some p) : w = p.1 ++ "=" ++ p.2 ∧ p.1 ∈ askers ∧ CommandRequests.fine p.1 p.2 := by
  unfold equals at h
  split at h
  · rename_i n x e
    split at h
    · rename_i f
      cases h
      exact ⟨of_cut e,f⟩
    · cases h
  · cases h

/-- The digits of a build ID, if the word has one. -/
def digits? (w : String) : Option String := match cut w with
  | ("--build-id",some v) =>
    let x := String.ofList (v.toList.drop 2)
    if "0x" ++ x = v ∧ (LinkFinish.hexBytes x).toOption.isSome then some x else none
  | _ => none

theorem of_digits {w x : String} (h : digits? w = some x) :
    w = "--build-id" ++ "=" ++ ("0x" ++ x) ∧ ∃ id, LinkFinish.hexBytes x = .ok id := by
  unfold digits? at h
  split at h
  · rename_i v e
    simp only at h
    split at h
    · rename_i f
      cases h
      refine ⟨by rw [f.1]; exact of_cut e,?_⟩
      cases made : LinkFinish.hexBytes (String.ofList (v.toList.drop 2)) with
      | ok id => exact ⟨id,rfl⟩
      | error _ => rw [made] at f; cases f.2
    · cases h
  · cases h

/-- The option in `choices` and its value, if the word is one of them. -/
def paired (w : String) : Option (String × String) :=
  ((choices.flatMap fun r => r.2.map (r.1,·.1)).filter (·.2 ≠ "zstd")).find? fun p => decide (p.1 ++ "=" ++ p.2 = w)

theorem of_paired {w n x} (h : paired w = some (n,x)) : w = n ++ "=" ++ x ∧ (choice n x).isSome = true := by
  have all : ∀ p ∈ (choices.flatMap fun r => r.2.map (r.1,·.1)).filter (·.2 ≠ "zstd"), (choice p.1 p.2).isSome = true := by decide +kernel
  exact ⟨(by simpa using List.find?_some h : n ++ "=" ++ x = w).symm,all _ (List.mem_of_find?_eq_some h)⟩

/-- The option and the value in a word, if `Spelled` splits it. -/
def parts (w : String) : Option (String × String) :=
  if "-plugin=".toList.isPrefixOf w.toList then some ("-plugin",String.ofList (w.toList.drop 8)) else match joining.find? fun n => (n ++ "=").toList.isPrefixOf w.toList with
  | some n =>
    let x := String.ofList (w.toList.drop (n.length + 1))
    some (n,x)
  | none => match glueing.find? fun n => n.toList.isPrefixOf w.toList with
    | some n =>
      let x := String.ofList (w.toList.drop 2)
      if x ≠ "" ∧ clash n x = false ∧ longName (n ++ x) = none ∧ abbreviates (n ++ x) = false then
        if n ∈ ["-y","-P","-F","-h","-f","-A"] then
          some ((aliases.lookup n).getD n,x)
        else if n ∈ ["-b","-G"] then
          let d := (aliases.lookup n).getD n
          if CommandRequests.fine d x then some (d,x) else none
        else if n = "-z" then if (keywords.lookup x).isSome ∨ (sized x).isSome then some ("-z",x) else none
        else if n = "-R" then some ("--just-symbols",x)
        else some (n,x)
      else none
    | none => none

def hinted (w : String) : Bool := "-plugin-opt=".toList.isPrefixOf w.toList &&
  !"jobs=".toList.isPrefixOf (String.ofList (w.toList.drop 12)).toList

/-- The spelling that the tables have. -/
def undash (d : String) : String := if !d.startsWith "-" then d else match dashes.lookup d with
  | some w => w
  | none => match cut d with
    | (n,some x) => match dashes.lookup n with
      | some w => if (aliases.lookup n).isNone && pairs w && (w ++ "=" ++ x).toByteArray.size < 2^31 then w ++ "=" ++ x else d
      | none => d
    | _ => d

theorem of_undash {d : String} {raw ws : List String} (more : (raw.isEmpty && (dashes.lookup d).any (!flag ·)) = false)
    (h : Spelled (undash d::raw) ws) : Spelled (d::raw) ws := by
  unfold undash at h
  split at h
  · exact h
  split at h
  · rename_i w row
    refine .dashed row (fun e => ?_) h
    simpa [row,e] using more
  · split at h
    · rename_i n x e
      split at h
      · rename_i w row
        split at h
        · rename_i value
          rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Option.isNone_iff_eq_none] at value
          rw [of_cut e]
          exact .joined row value.1.1 value.1.2 value.2 h
        · exact h
      · exact h
    · exact h

/-- The option and the directory in a word such as `--just-symbols=/lib`. -/
def directory (w : String) : Option (String × String) := match cut w with
  | (n,some x) => if n ∈ ["--just-symbols","-just-symbols"] ∧ w.toByteArray.size < 2^31 then some (n,x) else none
  | _ => none

theorem of_directory {w : String} {p} (h : directory w = some p) :
    w = p.1 ++ "=" ++ p.2 ∧ p.1 ∈ ["--just-symbols","-just-symbols"] ∧ w.toByteArray.size < 2^31 := by
  unfold directory at h
  split at h
  · rename_i e
    split at h
    · rename_i f; cases h; exact ⟨of_cut e,f⟩
    · cases h
  · cases h

/-- Whether the word has a text that describes the package. -/
def note? (w : String) : Option String := match cut w with
  | ("--package-metadata",some x) => if w.toByteArray.size < 2^31 then some x else none
  | _ => none

theorem of_note {w x : String} (h : note? w = some x) :
    w = "--package-metadata" ++ "=" ++ x ∧ w.toByteArray.size < 2^31 := by
  unfold note? at h
  split at h
  · rename_i e
    split at h
    · cases h; exact ⟨of_cut e,‹_›⟩
    · cases h
  · cases h

/-- The machine in a word such as `-melf_x86_64`. -/
def emulated (w : String) : Option String :=
  let x := String.ofList (w.toList.drop 2)
  if "-m".toList.isPrefixOf w.toList && (targets.lookup x).isSome then some x else none

/-- The level in a word such as `-O2`. -/
def leveled (w : String) : Option String :=
  if "-O".toList.isPrefixOf w.toList && (numeral (String.ofList (w.toList.drop 2))).toOption.isSome then some (String.ofList (w.toList.drop 2))
  else none

/-- The words of `Spelled`, if it covers the line. -/
def spell : List String → Option (List String)
  | [] => some []
  | d::raw =>
    let w := undash d
    if raw.isEmpty && (dashes.lookup d).any (!flag ·) then none
    else if d = "--" ∧ raw = [] then some []
    else if let some (n,v) := equals w then (spell raw).map (n::v::·)
    else if (note? w).isSome then (spell raw).map (w::·)
    else if let some (_,x) := directory w then (spell raw).map ("--just-symbols"::x::·)
    else if let some x := emulated w then (spell raw).map ("-m"::x::·)
    else if isFile w || (scopes.lookup w).isSome || (sections.lookup w).isSome || (removals.lookup w).isSome ||
        (kinds.lookup w).isSome || (settings.lookup w).isSome || (leveled w).isSome || hinted w ||
        (paired w).isSome || (based? w).isSome || (requests.lookup w).isSome || (digits? w).isSome then (spell raw).map (w::·)
    else match raw with
      | x::rest =>
        if (operands.lookup w).isSome || (names.lookup w).isSome || w = "-plugin" || w = "-m" ∧ (targets.lookup x).isSome ||
            w = "-z" ∧ ((keywords.lookup x).isSome ∨ (sized x).isSome) || w ∈ askers ∧ CommandRequests.fine w x then (spell rest).map fun ws => w::x::ws
        else if runpaths.lookup w = some "--rpath" then (spell rest).map fun ws => "--just-symbols"::x::ws
        else if w ∈ bases ∧ (hexadecimal x).toOption.isSome then (spell rest).map fun ws => (w ++ "=" ++ x)::ws
        else if (choice w x).isSome ∧ w ∈ separate then (spell rest).map fun ws => (w ++ "=" ++ x)::ws
        else match parts w with
          | some (n,v) => (spell (x::rest)).map fun ws => n::v::ws
          | none => none
      | [] => (parts w).map fun (n,v) => [n,v]

theorem of_prefix {n w : String} (h : n.toList.isPrefixOf w.toList = true) :
    n ++ String.ofList (w.toList.drop n.length) = w := by
  obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp h
  apply String.toList_inj.mp
  rw [String.toList_append,← e,← String.length_toList]
  simp

theorem of_parts {w n x : String} {raw ws} (h : parts w = some (n,x)) (rest : Spelled raw ws) :
    Spelled (w::raw) (n::x::ws) := by
  unfold parts at h
  split at h
  · rename_i front
    cases h
    have e := of_prefix front
    rw [show "-plugin=".length = 8 from rfl,show "-plugin=" = "-plugin" ++ "=" from rfl] at e
    conv => arg 1; rw [← e]
    exact .plugged rest
  split at h
  · rename_i m found
    cases h
    have named := List.mem_of_find?_eq_some found
    have front := List.find?_some found
    have e := of_prefix front
    rw [String.length_append,show "=".length = 1 from rfl] at e
    conv => arg 1; rw [← e]
    have all : ∀ n ∈ joining, (names.lookup n).isSome = true ∨ (operands.lookup n).isSome = true ∧
        n ∈ ["--undefined","--output","--entry","--library-path","--library","--dynamic-linker","-dynamic-linker"] := by
      decide +kernel
    rcases all _ named with some_ | ⟨some_,long⟩
    · obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact .apart look named rest
    · obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact .long look long rest
  · split at h
    · rename_i m found
      have named := List.mem_of_find?_eq_some found
      have front := List.find?_some found
      have e := of_prefix front
      have all : ∀ n ∈ glueing, n.length = 2 ∧ (n ∈ letters ∧ (operands.lookup n).isSome ∨ n ∈ ["-y","-P","-F","-h","-f","-A"] ∨ n ∈ ["-b","-G"] ∨ n = "-z" ∨ n = "-R") := by decide +kernel
      obtain ⟨two,sort⟩ := all _ named
      rw [two] at e
      simp only at h
      split at h
      swap
      · cases h
      rename_i free
      conv => arg 1; rw [← e]
      split at h
      · rename_i kind
        cases h
        have rows : ∀ n ∈ ["-y","-P","-F","-h","-f","-A"], (names.lookup ((aliases.lookup n).getD n)).isSome = true := by decide +kernel
        obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp (rows _ kind)
        exact .tight kind look free.1 free.2.1 free.2.2.1 free.2.2.2 rest
      rename_i no
      split at h
      · rename_i kind
        split at h
        · rename_i good
          cases h
          have rows : ∀ n ∈ ["-b","-G"], aliases.lookup n = some ((aliases.lookup n).getD n) ∧ (aliases.lookup n).getD n ∈ askers := by decide +kernel
          exact .joint (rows _ kind).1 (rows _ kind).2 good free.1 free.2.1 free.2.2.1 free.2.2.2 rest
        · cases h
      rename_i no0
      split at h
      · rename_i is
        subst is
        split at h
        · rename_i known
          cases h
          have : ∃ k, Keyword _ k := known.elim
            (fun k => let ⟨_,e⟩ := Option.isSome_iff_exists.mp k; ⟨_,.listed (lookup_mem e)⟩)
            fun k => let ⟨_,e⟩ := Option.isSome_iff_exists.mp k; ⟨_,of_sized e⟩
          obtain ⟨k,known⟩ := this
          exact .key known free.1 free.2.1 free.2.2.1 free.2.2.2 rest
        · cases h
      rename_i no'
      split at h
      · rename_i is
        subst is
        cases h
        exact .folder free.1 free.2.1 free.2.2.1 free.2.2.2 rest
      rename_i no''
      cases h
      obtain ⟨lies,some_⟩ := sort.resolve_right fun k => k.elim no fun k => k.elim no0 fun k => k.elim no' no''
      obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact .short look lies free.1 free.2.1 free.2.2.1 free.2.2.2 rest
    · cases h

theorem of_spell : ∀ {raw ws : List String}, spell raw = some ws → Spelled raw ws
  | [],_,h => by cases h; exact .nil
  | d::raw,ws,h => by
    have get {α : Type} {o : Option α} (h : o.isSome = true) := Option.isSome_iff_exists.mp h
    rw [spell.eq_def] at h
    simp only at h
    split at h
    · cases h
    rename_i more
    split at h
    · rename_i is
      obtain ⟨rfl,rfl⟩ := is
      cases h
      exact .last
    refine of_undash (by simpa using more) ?_
    clear more
    generalize undash d = w at h ⊢
    split at h
    · rename_i joined
      obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,named,fine⟩ := of_equals joined
      exact .equal named fine (of_spell rest)
    split at h
    · rename_i known
      obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_,known⟩ := get known
      obtain ⟨rfl,size⟩ := of_note known
      exact .package size (of_spell rest)
    split at h
    · rename_i x known
      obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,named,size⟩ := of_directory known
      exact .running named size (of_spell rest)
    split at h
    · rename_i x known
      obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [emulated,Bool.and_eq_true] at known
      split at known
      · rename_i both
        cases known
        obtain ⟨t,row⟩ := get both.2
        have e := of_prefix both.1
        rw [show "-m".length = 2 from rfl] at e
        conv => arg 1; rw [← e]
        exact .emulation row (of_spell rest)
      · cases known
    split at h
    · rename_i one
      obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      have rest := of_spell rest
      simp only [Bool.or_eq_true] at one
      obtain ((((((((((one | one) | one) | one) | one) | one) | one) | one) | one) | one) | one) | one := one
      · exact .file one rest
      · obtain ⟨_,e⟩ := get one; exact .scope e rest
      · obtain ⟨_,e⟩ := get one; exact .kept e rest
      · obtain ⟨_,e⟩ := get one; exact .removal e rest
      · obtain ⟨_,e⟩ := get one; exact .kind e rest
      · obtain ⟨_,e⟩ := get one; exact .setting e rest
      · obtain ⟨x,e⟩ := get one
        unfold leveled at e
        split at e
        · rename_i both
          rw [Bool.and_eq_true] at both
          have whole := of_prefix both.1
          rw [show "-O".length = 2 from rfl] at whole
          conv => arg 1; rw [← whole]
          conv => arg 2; rw [← whole]
          obtain ⟨_,read⟩ := number_some both.2
          exact .level read rest
        · cases e
      · unfold hinted at one
        rw [Bool.and_eq_true,Bool.not_eq_true'] at one
        rw [← of_prefix one.1]; exact .hint one.2 rest
      · obtain ⟨⟨n,x⟩,e⟩ := get one
        obtain ⟨rfl,some_⟩ := of_paired e
        obtain ⟨_,look⟩ := get some_
        exact .choice look rest
      · obtain ⟨p,e⟩ := get one
        obtain ⟨rfl,named,_,read⟩ := of_based e
        exact .base named read rest
      · obtain ⟨_,e⟩ := get one; exact .request e rest
      · obtain ⟨_,e⟩ := get one; obtain ⟨rfl,_,made⟩ := of_digits e; exact .identity made rest
    · split at h
      · rename_i x rest
        split at h
        · rename_i two
          obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
          have rest := of_spell rest
          simp only [Bool.or_eq_true,decide_eq_true_eq] at two
          obtain ((((two | two) | rfl) | ⟨rfl,two⟩) | ⟨rfl,two | two⟩) | two := two
          · obtain ⟨_,e⟩ := get two; exact .value e rest
          · obtain ⟨_,e⟩ := get two; exact .named e rest
          · exact .plugin rest
          · obtain ⟨_,e⟩ := get two; exact .machine e rest
          · obtain ⟨_,e⟩ := get two; exact .keyword (.listed (lookup_mem e)) rest
          · obtain ⟨_,e⟩ := get two; exact .keyword (of_sized e) rest
          · exact .asked two.1 two.2 rest
        split at h
        · rename_i two
          obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
          exact .runpath two (of_spell rest)
        split at h
        · rename_i two
          obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,read⟩ := address_some two.2
          exact .away two.1 read (of_spell rest)
        split at h
        · rename_i two
          obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,look⟩ := get two.1
          exact .divided look two.2 (of_spell rest)
        · split at h
          · rename_i split_
            obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
            exact of_parts split_ (of_spell rest)
          · cases h
      · obtain ⟨⟨n,v⟩,split_,rfl⟩ := Option.map_eq_some_iff.mp h
        exact of_parts split_ .nil

private theorem spelled_of_some {raw : List String} (h : (spell raw).isSome = true) :
    ∃ words, Spelled raw words :=
  (Option.isSome_iff_exists.mp h).imp fun _ => of_spell

/-- What Clang 18 runs on Ubuntu for `clang -static main.o`. -/
def clang : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-static","-o","a.out",
   "/lib/x86_64-linux-gnu/crt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginT.o","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","main.o","--start-group","-lgcc",
   "-lgcc_eh","-lc","--end-group","/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtend.o",
   "/lib/x86_64-linux-gnu/crtn.o"]

/-- What the same Clang runs for `clang main.o`: a PIE that uses shared libraries. -/
def clang_pie : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-pie","-dynamic-linker",
   "/lib64/ld-linux-x86-64.so.2","-o","a.out","/lib/x86_64-linux-gnu/Scrt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","main.o","-lgcc","--as-needed",
   "-lgcc_s","--no-as-needed","-lc","-lgcc","--as-needed","-lgcc_s","--no-as-needed",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtendS.o","/lib/x86_64-linux-gnu/crtn.o"]

/-- What GCC 13 runs on Ubuntu for `gcc main.o`. -/
def gcc_pie : List String :=
  ["-plugin","/usr/libexec/gcc/x86_64-linux-gnu/13/liblto_plugin.so",
   "-plugin-opt=/usr/libexec/gcc/x86_64-linux-gnu/13/lto-wrapper","-plugin-opt=-fresolution=/tmp/ccIpYLMJ.res",
   "-plugin-opt=-pass-through=-lgcc","-plugin-opt=-pass-through=-lgcc_s","-plugin-opt=-pass-through=-lc",
   "-plugin-opt=-pass-through=-lgcc","-plugin-opt=-pass-through=-lgcc_s","--build-id","--eh-frame-hdr","-m",
   "elf_x86_64","--hash-style=gnu","--as-needed","-dynamic-linker","/lib64/ld-linux-x86-64.so.2","-pie","-z","now",
   "-z","relro","-o","a.out","/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/Scrt1.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crti.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/usr/lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu","-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../../lib",
   "-L/lib/x86_64-linux-gnu","-L/lib/../lib","-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../..","main.o","-lgcc","--push-state","--as-needed","-lgcc_s",
   "--pop-state","-lc","-lgcc","--push-state","--as-needed","-lgcc_s","--pop-state",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtendS.o","/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crtn.o"]

/-- What it runs for `gcc -static main.o`. -/
def gcc : List String :=
  ["-plugin","/usr/libexec/gcc/x86_64-linux-gnu/13/liblto_plugin.so",
   "-plugin-opt=/usr/libexec/gcc/x86_64-linux-gnu/13/lto-wrapper","-plugin-opt=-fresolution=/tmp/cc25kQEi.res",
   "-plugin-opt=-pass-through=-lgcc","-plugin-opt=-pass-through=-lgcc_eh","-plugin-opt=-pass-through=-lc","--build-id",
   "-m","elf_x86_64","--hash-style=gnu","--as-needed","-static","-z","relro","-o","a.out",
   "/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crt1.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crti.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtbeginT.o","-L/usr/lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu","-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../../lib",
   "-L/lib/x86_64-linux-gnu","-L/lib/../lib","-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../..","main.o","--start-group","-lgcc","-lgcc_eh","-lc","--end-group",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtend.o","/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crtn.o"]

/-- What it runs for `rustc main.rs`, with shorter paths and three of the libraries of `std`. -/
def rust_debug : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-pie","-dynamic-linker",
   "/lib64/ld-linux-x86-64.so.2","-o","main","/lib/x86_64-linux-gnu/Scrt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/tmp/rustc/raw-dylibs",
   "-L/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","/tmp/rustc/symbols.o",
   "main.0.rcgu.o","main.1.rcgu.o","--as-needed","-Bstatic",
   "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib/libstd.rlib",
   "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib/libcore.rlib",
   "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib/libcompiler_builtins.rlib","-Bdynamic","-lgcc_s","-lutil",
   "-lrt","-lpthread","-lm","-ldl","-lc","--eh-frame-hdr","-z","noexecstack","--gc-sections","-z","relro","-z",
   "now","/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtendS.o","/lib/x86_64-linux-gnu/crtn.o"]

-- Check complete invocations together so the kernel can share reductions for common words.
-- Clang and rustc share search paths. GCC uses a different set.
private theorem clang_rust_checks :
    (spell clang).isSome = true ∧
    (spell clang_pie).isSome = true ∧
    (spell rust_debug).isSome = true ∧
    (spell (rust_debug ++ ["-O1","--strip-debug"])).isSome = true := by decide +kernel

/-- The theorems cover it. -/
theorem clang_spelled : ∃ words, Spelled clang words :=
  spelled_of_some clang_rust_checks.1

theorem clang_pie_spelled : ∃ words, Spelled clang_pie words :=
  spelled_of_some clang_rust_checks.2.1

theorem rust_debug_spelled : ∃ words, Spelled rust_debug words :=
  spelled_of_some clang_rust_checks.2.2.1

/-- `rustc -O` adds these after the libraries. -/
theorem rust_release_spelled : ∃ words, Spelled (rust_debug ++ ["-O1","--strip-debug"]) words :=
  spelled_of_some clang_rust_checks.2.2.2

private theorem gcc_checks :
    (spell gcc_pie).isSome = true ∧
    (spell gcc).isSome = true := by decide +kernel

theorem gcc_pie_spelled : ∃ words, Spelled gcc_pie words :=
  spelled_of_some gcc_checks.1

theorem gcc_spelled : ∃ words, Spelled gcc words :=
  spelled_of_some gcc_checks.2

local macro "spelled" : tactic => `(tactic| exact spelled_of_some (by decide +kernel))

theorem last_spelled : ∃ words, Spelled ["-bbinary","a.o","--"] words := by spelled

/-- GNU ld takes these names with one dash too. -/
theorem dashed_spelled : ∃ words, Spelled
    ["-eh-frame-hdr","-hash-style","gnu","-require-defined","main","-no-warn-mismatch","main.o","-gc-sections","-melf_x86_64",
     "-emain","-u_start","-version-script=x.map","-entry=main","--dynamic-linker=/lib/ld.so","-flto",
     "-R","/opt/lib","-F","libreal.so","-b","elf64-x86-64","--just-symbols=/usr/lib","-v","--stats","-sort-common",
     "-package-metadata={\"type\":\"deb\"}","--sort-common=ascending","-ofoo","-hlibx.so","-G8","-O2","-package-metadata"] words := by spelled

#print axioms covered
#print axioms read_double
#print axioms read_pair
#print axioms same_line
#print axioms clang_spelled
#print axioms clang_pie_spelled
#print axioms gcc_pie_spelled
#print axioms gcc_spelled
#print axioms rust_debug_spelled
#print axioms rust_release_spelled
#print axioms dashed_spelled
end CommandSpelled
