import CommandNamed
import CommandNumbers
import CommandArchives

/-! Options about warnings and exports, which Bald's `request` notes for the parser. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandTables CommandInputs CommandOptions CommandRead CommandNamed
open bald_args_tables.request (Request)
open bald_args_tables.hint (Hint)
namespace CommandRequests
variable {σ : Type} [Foreign σ]

/-- What the reference does for the options in `hints`. It ignores all but these. -/
def hinted : Hint → State → State
  | .ListInputs, s => s.reports fun r => {r with trace := r.trace + 1}
  | .ListCollected, s => s.reports ({· with collected := true})
  | .HideCollected, s => s.reports ({· with collected := false})
  | .ListMemory, s => s.reports ({· with memory := true})
  | .CrossReference on, s => s.reports ({· with cross := on})
  | .WarnStack, s | .WarnStackObjects, s => s.reports ({· with stackWarning := true})
  | .AllowStack, s => s.reports ({· with stackWarning := false})
  | .StackIsNoError, s => s.reports ({· with stackError := false})
  | .WarnWritableCode on, s => s.reports ({· with codeWarning := on})
  | .WritableCodeIsNoError, s => s.reports ({· with codeError := false})
  | .OwnLibraries, s => {s with flags.copyNeeded := false}
  | _, s => s

/-- What the reference does for the options in `requests`. -/
def answered : Request → State → State
  | .Quiet, s => s.missing ({· with quiet := true})
  | .FatalWarnings on, s => s.missing ({· with fatal := on})
  | .ListData, s => (s.listed []).loading ({· with exportData := true})
  | .ListCppNew, s => s.listed ["_Znw*","_Zna*","_Zdl*","_Zda*"]
  | .ListCppTypeinfo, s => s.listed ["_ZTI*","_ZTS*"]
  | .KeepExported, s => s.loading ({· with keepExported := true})
  | .Pages false true, s => {s.packed (if s.job.loading.magic == .omagic && s.job.options.flavor == some .lld then .omagic else .nmagic) with
      flags.static := true}
  | .Pages true true, s => {s.packed .omagic with flags.static := true}
  | .Pages false false, s => if s.job.loading.magic == .nmagic then s.packed .demand else s
  | .Pages true false, s => if s.job.loading.magic == .omagic || s.job.options.flavor != some .lld then s.packed .demand else s
  | .NoPackage, s => s.described none ""
  | .StackIsError, s => s.reports ({· with stackError := true})
  | .WritableCodeIsError, s => s.reports ({· with codeError := true})
  | .AllLibraries, s => {s with flags.copyNeeded := true}
  | .Hint x, s => hinted x s

/-- LLD has no `--package-metadata` without a text, and neither the two errors nor `--copy-dt-needed-entries`. -/
def demanded : Request → State → LinkObjects.ResultOf State
  | .NoPackage, s => if s.job.options.flavor == some .lld then invalid "--package-metadata needs =JSON in the same word"
    else pure (answered .NoPackage s)
  | .StackIsError, s => if s.job.options.flavor == some .lld then invalid "LLD has no option --error-execstack"
    else pure (answered .StackIsError s)
  | .WritableCodeIsError, s => if s.job.options.flavor == some .lld then invalid "LLD has no option --error-rwx-segments"
    else pure (answered .WritableCodeIsError s)
  | .AllLibraries, s => if s.job.options.flavor == some .lld then invalid "LLD has no option --copy-dt-needed-entries"
    else pure (answered .AllLibraries s)
  | o, s => pure (answered o s)

theorem demanded_ok {o : Request} {s t : State} (h : demanded o s = .ok t) : t = answered o s := by
  cases o with
  | NoPackage | StackIsError | WritableCodeIsError | AllLibraries =>
    simp only [demanded] at h
    split at h <;> cases h
    rfl
  | _ => cases h; rfl

/-- What `-n`, `-N` and the words that take them back do in GNU ld's mode. -/
def paging (omagic on : Bool) (old : bald_args_elf.Magic) : bald_args_elf.Magic := match omagic,on,old with
  | true,true,_ => .OMagic
  | false,true,_ => .NMagic
  | false,false,.OMagic => .OMagic
  | _,false,_ => .Normal

theorem paged (omagic on : Bool) (layout : bald_args_state.ElfLayoutState) :
    ∃ n, bald_args_values.magic_mode omagic on layout false =
      ok {layout with lld_nmagic := n, args := {layout.args with magic := paging omagic on layout.args.magic}} := by
  obtain ⟨⟩ | ⟨⟩ := omagic <;> obtain ⟨⟩ | ⟨⟩ := on <;> cases h : layout.args.magic <;>
    exact ⟨_,by simp [bald_args_values.magic_mode,bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq,Discriminant.read_discriminant,
      bald_args_elf.Magic.read_discriminant,h,paging]; rfl⟩

local macro "long " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ => read_switch (n := $n) _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)

set_option maxHeartbeats 4000000 in
theorem read_hint : ∀ r ∈ hints, ∃ n, ∀ (s : State) (rest : List String), parse s (r.1::rest) = parse (hinted r.2 (noted s n)) rest := by
  simp only [hints,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · long "Qy"
  · long "flto"
  · long "no-android-memtag-note"
  · long "accept-unknown-input-arch"
  · long "no-accept-unknown-input-arch"
  · long "check-uleb128"
  · long "no-check-uleb128"
  · long "ctf-variables"
  · long "no-ctf-variables"
  · long "ctors-in-init-array"
  · long "detach"
  · long "no-detach"
  · long "disable-linker-version"
  · long "disable-multiple-abs-defs"
  · long "keep-files-mapped"
  · long "no-keep-files-mapped"
  · long "keep-memory"
  · long "no-keep-memory"
  · long "map-whole-files"
  · long "no-map-whole-files"
  · long "mmap-output-file"
  · long "no-mmap-output-file"
  · long "no-detect-odr-violations"
  · long "no-enum-size-warning"
  · long "no-wchar-size-warning"
  · long "no-print-map-discarded"
  · long "no-print-map-locals"
  · long "posix-fallocate"
  · long "no-posix-fallocate"
  · long "preread-archive-symbols"
  · long "reduce-memory-overheads"
  · long "strip-discarded"
  · long "no-strip-discarded"
  · long "strip-lto-sections"
  · long "text-reorder"
  · long "no-text-reorder"
  · long "vs-diagnostics"
  · long "warn-alternate-em"
  · long "warn-constructors"
  · long "no-warn-constructors"
  · long "warn-drop-version"
  · long "no-warn-drop-version"
  · long "warn-ifunc-textrel"
  · long "no-warn-ifunc-textrel"
  · long "warn-multiple-gp"
  · long "warn-once"
  · long "warn-search-mismatch"
  · long "xosegment"
  · long "no-xosegment"
  · long "no-copy-dt-needed-entries"
  · long "no-add-needed"
  · long "no-dependent-libraries"
  · long "verbose"
  · long "no-print-gc-sections"
  · long "quick-exit"
  · long "no-quick-exit"
  · long "fork"
  · long "no-warn-mismatch"
  · long "check-sections"
  · long "no-check-sections"
  · long "no-call-graph-profile-sort"
  · long "EL"
  · long "no-execute-only"
  · long "warn-symbol-ordering"
  · long "no-warn-symbol-ordering"
  · long "no-apply-dynamic-relocs"
  · long "rosegment"
  · long "no-rosegment"
  · long "ld-generated-unwind-info"
  · long "no-ld-generated-unwind-info"
  · long "fat-lto-objects"
  · long "no-fat-lto-objects"
  · long "ignore-function-address-equality"
  · long "ignore-data-address-equality"
  · long "warn-common"
  · long "no-warn-common"
  · long "warn-execstack"
  · long "warn-execstack-objects"
  · long "no-warn-execstack"
  · long "no-error-execstack"
  · long "warn-rwx-segments"
  · long "no-warn-rwx-segments"
  · long "no-error-rwx-segments"
  · long "gdb-index"
  · long "no-gdb-index"
  · long "debug-names"
  · long "no-debug-names"
  · long "no-warn-search-mismatch"
  · long "cref"
  · long "no-cref"
  · long "warn-textrel"
  · long "warn-shared-textrel"
  · long "no-warn-textrel"
  · long "no-warn-shared-textrel"
  · long "warn-backrefs"
  · long "no-warn-backrefs"
  · long "demangle"
  · long "no-demangle"
  · long "traditional-format"
  · long "warn-section-align"
  · long "verbose-bp-section-orderer"
  · long "no-bp-compression-sort-startup-functions"
  · long "no-threads"
  · long "no-color-diagnostics"
  · long "force-exe-suffix"
  · exact ⟨_,fun _ _ => read_short_switch (w := "-g") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · exact ⟨_,fun _ _ => read_short_switch (w := "-v") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "stats"
  · exact ⟨_,fun _ _ => read_short_switch (w := "-t") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "trace"
  · long "print-gc-sections"
  · long "print-memory-usage"
  · long "sort-common"
  · long "sort_common"
  · long "incremental"
  · long "no-incremental"

theorem read_request {w : String} {o} (h : (w,o) ∈ requests) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = demanded o (noted s n) >>= (parse · rest) := by
  rcases List.mem_append.mp h with h | h
  rotate_left
  · obtain ⟨r,row,e⟩ := List.mem_map.mp h
    cases e
    obtain ⟨n,read⟩ := read_hint r row
    exact ⟨n,fun s rest => (read s rest).trans rfl⟩
  simp only [demands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · exact ⟨_,fun _ _ => read_short_switch (w := "-w") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "no-warnings"
  · long "fatal-warnings"
  · long "no-fatal-warnings"
  · long "dynamic-list-data"
  · long "dynamic-list-cpp-new"
  · long "dynamic-list-cpp-typeinfo"
  · long "gc-keep-exported"
  · exact ⟨_,fun _ _ => read_short_switch (w := "-n") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "nmagic"
  · exact ⟨_,fun _ _ => read_short_switch (w := "-N") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "omagic"
  · long "no-nmagic"
  · long "no-omagic"
  · refine ⟨"package-metadata",fun s rest => (read_switch (n := "package-metadata") rest (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl).trans ?_⟩
    change ((do
      if (noted s "package-metadata").job.options.flavor == some .lld then invalid "--package-metadata needs =JSON in the same word"
      return (noted s "package-metadata").described none "" : LinkObjects.ResultOf State) >>= _) = _
    simp only [demanded]
    cases (noted s "package-metadata").job.options.flavor == some LinkObjects.Flavor.lld <;> rfl
  · exact ⟨"error-execstack",fun s rest => read_switch (n := "error-execstack") rest (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl⟩
  · exact ⟨"error-rwx-segments",fun s rest => read_switch (n := "error-rwx-segments") rest (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl⟩
  · exact ⟨"copy-dt-needed-entries",fun s rest => read_switch (n := "copy-dt-needed-entries") rest (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl⟩
  · exact ⟨"add-needed",fun s rest => read_switch (n := "add-needed") rest (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) rfl⟩

/-- A byte that a name after `--defsym` can have. -/
def letter (b : Nat) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90) || (48 ≤ b && b ≤ 57) || b == 95 || b == 46 || b == 36

/-- An ordinary name for `--defsym`. -/
def ordinary (key : String) : Bool :=
  let bytes := key.toByteArray.data.toList.map UInt8.toNat
  !bytes.isEmpty && bytes.all letter && !(48 ≤ bytes.headD 0 && bytes.headD 0 ≤ 57)

/-- `NAME=NUMBER`. Bald sends other definitions to other handlers. -/
def defines (x : String) : Bool := match cut x with
  | (key,some value) => ordinary key && (numeral value).toOption.isSome
  | _ => false

/-- Bald's table takes the value. -/
def fine (w x : String) : Prop :=
  (w = "--defsym" → defines x = true) ∧ (w = "--gpsize" ∨ w = "--max-cache-size" → (numeral x).toOption.isSome = true) ∧
  (w = "--hash-size" → (numeral x).toOption.any (· != 0) = true)

instance (w x : String) : Decidable (fine w x) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the reference does for the options in `askers`. -/
def asked (w : String) (s : State) (x : String) : LinkObjects.ResultOf State :=
  if w = "--version-script" then do
    if s.job.loading.versionScript.isSome then invalid "only one version script is supported"
    return s.loading ({· with versionScript := some x})
  else if w = "--dynamic-list" then pure (s.loading fun l => {l with lists := l.lists ++ [(x,true)]})
  else if w = "--export-dynamic-symbol-list" then pure (s.loading fun l => {l with lists := l.lists ++ [(x,false)]})
  else if w = "--exclude-libs" then pure (s.finishing fun o => {o with excludeLibs := o.excludeLibs ++ CommandArchives.archives x})
  else if w = "--format" then do
    let own := if s.job.options.flavor == some .lld then "elf" else "elf64-x86-64"
    unless x == own || x == "default" do invalid s!"unsupported --format={x}"
    return s
  else if w = "--oformat" then do
    let other := if s.job.options.flavor == some .lld then "elf" else "default"
    unless x == "elf64-x86-64" || x == other do invalid s!"unsupported --oformat={x}"
    return s
  else if w = "--defsym" then do
    let d ← definition x
    let s := s.loading fun l => {l with definitions := l.definitions ++ [d]}
    if d.target.isSome then return s.asking d.target.toList
    let a : LinkObjects.Assignment := ⟨← symbol d.name,d.value.toNat,none⟩
    return s.options fun o => {o with definitions := o.definitions ++ [a]}
  else if w = "--gpsize" ∨ w = "--max-cache-size" then do
    let _ ← numeral x
    return s
  else if w = "--hash-size" then do
    if (← numeral x) == 0 then invalid "--hash-size needs a number other than 0"
    return s
  else if w = "--flto-partition" then pure s
  else pure (s.loading fun l => {l with exports := l.exports ++ [x]})

local macro "whole " n:term : tactic => `(tactic| (refine ⟨$n,fun s x rest _ => ?_⟩
                                                   refine (fun one => ⟨one,(read_long (n := $n) _ _ rfl (by decide +kernel)
                                                     (by decide +kernel) (by decide +kernel) rfl (by decide +kernel)
                                                     (by decide +kernel)).trans one⟩) ?_
                                                   exact (read_valued (n := $n) _ _ (by decide +kernel) (by decide +kernel)
                                                     (by decide +kernel) (by decide +kernel) rfl).trans rfl))

theorem read_asked {w : String} (h : w ∈ askers) : ∃ n, ∀ (s : State) (x : String) (rest : List String), fine w x →
    parse s (w::x::rest) = asked w (noted s n) x >>= (parse · rest) ∧
    parse s ((w ++ "=" ++ x)::rest) = asked w (noted s n) x >>= (parse · rest) := by
  simp only [askers,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := h
  rotate_right 7
  · whole "format"
  · whole "oformat"
  · whole "defsym"
  · whole "gpsize"
  · whole "max-cache-size"
  · whole "hash-size"
  · whole "flto-partition"
  · whole "version-script"
  · whole "dynamic-list"
  · whole "export-dynamic-symbol-list"
  · whole "export-dynamic-symbol"
  · whole "exclude-libs"

/-- One more in a byte, which stops at its largest value. -/
theorem counted {v : Std.U8} {n : Nat} (h : v.val = min n 255) : (core.num.U8.saturating_add v 1#u8).val = min (n+1) 255 := by
  have : (core.num.U8.saturating_add v 1#u8).val = min (v.val + 1) 255 := by
    show (BitVec.ofNat 8 _).toNat = _
    simp only [BitVec.toNat_ofNat]
    have : UScalar.max .U8 = 255 := by simp [U8.max_eq]
    rw [this,Nat.mod_eq_of_lt (by omega)]
    exact Nat.min_comm ..
  omega

set_option maxHeartbeats 1000000 in
/-- Bald's `Hint::set` keeps the two alike. -/
theorem set_hint (x : Hint) {s : State} {b : Bald σ} (h : Carries s b) :
    ∃ input common layout link optimization,
      Hint.set x b.input b.common b.layout b.link b.optimization = ok (input,common,layout,link,optimization) ∧
      Carries (hinted x s) {b with input, common, layout, link, optimization} ∧
      ∀ {m} k, Spare b k m → Spare {b with input, common, layout, link, optimization} k m := by
  have old := h.more
  cases x
  case WarnTextRelocations on policy =>
    have same (z) : Carries s {b with link := {b.link with
          z := {b.link.z with flags := {b.link.z.flags with notext := z}}, reports := {b.link.reports with text_relocations := some on}}} ∧
        ∀ {m} k, Spare b k m → Spare {b with link := {b.link with
          z := {b.link.z with flags := {b.link.z.flags with notext := z}}, reports := {b.link.reports with text_relocations := some on}}} k m :=
      ⟨carried% h h.switches (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    cases policy with
    | false => exact ⟨_,_,_,_,_,rfl,same b.link.z.flags.notext⟩
    | true =>
      rcases n : b.link.z.flags.notext with _ | _ | _
      · exact ⟨_,_,_,_,_,by simp [Hint.set,n],same none⟩
      · exact ⟨_,_,_,_,_,by simp [Hint.set,n],same none⟩
      · exact ⟨_,_,_,_,_,by simp [Hint.set,n],same (some true)⟩
  case ListInputs =>
    refine ⟨_,_,_,_,_,go (m := lift _) rfl rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    exact ⟨counted old.reports.1,old.reports.2⟩
  case ListCollected | HideCollected | ListMemory | WarnStack | WarnStackObjects | AllowStack | StackIsNoError | WritableCodeIsNoError =>
    refine ⟨_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    obtain ⟨r1,r2,r3,rc,r4,r5,r6,r7⟩ := old.reports
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> first | rfl | assumption
  case CrossReference on =>
    refine ⟨_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
    more old
    obtain ⟨r1,r2,r3,rc,r4,r5,r6,r7⟩ := old.reports
    exact ⟨r1,r2,r3,rfl,r4,r5,r6,r7⟩
  case WarnWritableCode on =>
    cases on
    all_goals
      refine ⟨_,_,_,_,_,rfl,carried% h h.switches ?_,fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
      more old
      obtain ⟨r1,r2,r3,rc,r4,r5,r6,r7⟩ := old.reports
      exact ⟨r1,r2,r3,rc,r4,r5,r6,rfl⟩
  case OwnLibraries =>
    exact ⟨_,_,_,_,_,rfl,Carries.mk
      ⟨h.inputs.argv,by simp [hinted,h.inputs.settings],h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
        h.inputs.matched,h.inputs.depth,h.inputs.items⟩
      ⟨h.elf.1,h.elf.2.1,h.elf.2.2⟩ h.kind h.output h.entry h.dirs h.forced h.gc h.header h.finish h.switches h.loader (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  case Incremental =>
    exact ⟨_,_,_,_,_,go (m := bald_args_state.ElfLinkState.set_incremental _ _) rfl rfl,carried% h h.switches (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩
  all_goals exact ⟨_,_,_,_,_,rfl,carried% h h.switches (kept% old),fun _ r => room r ⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩ rfl rfl ⟨rfl,rfl⟩ rfl⟩

/-- What the reference makes of these words in GNU ld's mode. -/
theorem answered_pages (omagic on : Bool) {s : State} (flavor : s.job.options.flavor = some .gnu) :
    ∃ m, pages m = paging omagic on (pages s.job.loading.magic) ∧
      answered (.Pages omagic on) s = {s.packed m with flags := {s.flags with static := s.flags.static || on}} := by
  have other : (some LinkObjects.Flavor.gnu == some LinkObjects.Flavor.lld) = false := rfl
  have foreign : (some LinkObjects.Flavor.gnu != some LinkObjects.Flavor.lld) = true := rfl
  cases on with
  | true =>
    cases omagic with
    | true => exact ⟨.omagic,rfl,by rw [Bool.or_true]; rfl⟩
    | false => exact ⟨.nmagic,by cases s.job.loading.magic <;> rfl,by rw [Bool.or_true]; simp only [answered,flavor,other,Bool.and_false]; rfl⟩
  | false =>
    cases omagic with
    | true => exact ⟨.demand,by cases s.job.loading.magic <;> rfl,by simp [answered,flavor,foreign]; rfl⟩
    | false =>
      cases m : s.job.loading.magic with
      | nmagic => exact ⟨.demand,rfl,by simp [answered,m]; rfl⟩
      | demand => exact ⟨.demand,rfl,by
          have : (s.job.loading.magic == .nmagic) = false := by rw [m]; rfl
          simp only [answered,this,Bool.false_eq_true,↓reduceIte,Bool.or_false]; rw [← m]; rfl⟩
      | omagic => exact ⟨.omagic,rfl,by
          have : (s.job.loading.magic == .nmagic) = false := by rw [m]; rfl
          simp only [answered,this,Bool.false_eq_true,↓reduceIte,Bool.or_false]; rw [← m]; rfl⟩

/-- Bald's `magic_mode` keeps the two alike. -/
theorem set_pages (omagic on : Bool) {s : State} {b : Bald σ} {k m : Nat} (h : Carries s b) (r : Spare b k m) :
    ∃ input common layout link dynamic optimization,
      Request.set (.Pages omagic on) b.input b.common b.layout b.link b.dynamic b.optimization = ok (input,common,layout,link,dynamic,optimization) ∧
      Carries (answered (.Pages omagic on) s) {b with input, common, layout, link, dynamic, optimization} ∧
      Spare {b with input, common, layout, link, dynamic, optimization} k m := by
  have old := h.more
  obtain ⟨g,mode,_⟩ := h.kind
  have lld : bald_args_output_mode.OutputMode.lld b.common.mode = ok false := by rw [mode]; rfl
  obtain ⟨n,made⟩ := paged omagic on b.layout
  obtain ⟨m,is,whole⟩ := answered_pages omagic on old.flavor
  rw [whole]
  refine ⟨{b.input with link_static := b.input.link_static || on},b.common,
    {b.layout with lld_nmagic := n, args := {b.layout.args with magic := paging omagic on b.layout.args.magic}},b.link,b.dynamic,b.optimization,?_,
    Carries.mk ⟨h.inputs.argv,by simp [h.inputs.settings],h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
      h.inputs.matched,h.inputs.depth,h.inputs.items⟩
    ⟨h.elf.1,h.elf.2.1,h.elf.2.2⟩ h.kind h.output h.entry h.dirs h.forced h.gc h.header h.finish h.switches h.loader ?_,
    ⟨⟨r.inputs.inputs,r.inputs.stack,r.inputs.ordinal,r.inputs.depth⟩,r.dirs,r.forced,r.plugins,r.names⟩⟩
  · cases omagic <;> cases on <;> simp [Request.set,lld,made]
  · more old
    refine ⟨fun whole => ?_,old.settled.2⟩
    exact (congrArg (paging omagic on) (old.settled.1 whole)).trans is.symm

set_option maxHeartbeats 1000000 in
/-- Bald's `Request::set` keeps the two alike. -/
theorem set_request (o : Request) {s : State} {b : Bald σ} {k m : Nat} (h : Carries s b) (r : Spare b (k+1) m) :
    ∃ input common layout link dynamic optimization,
      Request.set o b.input b.common b.layout b.link b.dynamic b.optimization = ok (input,common,layout,link,dynamic,optimization) ∧
      Carries (answered o s) {b with input, common, layout, link, dynamic, optimization} ∧
      Spare {b with input, common, layout, link, dynamic, optimization} k m := by
  have old := h.more
  have less := r.less (Nat.le_succ k)
  have fits : b.dynamic.exports.val.length < U32.max := by
    have := r.names.1 b.dynamic.exports.val.length (by simp [lengths])
    omega
  cases o with
  | Quiet =>
    refine ⟨_,_,_,_,_,_,go (m := bald_args_unresolved.DiagnosticPolicy.retain_output _) rfl rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    · rfl
    · intro no; cases no
    · exact ⟨old.settled.1,old.settled.2.1,old.settled.2.2.1,rfl,old.settled.2.2.2.2⟩
  | FatalWarnings on =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    exact fun _ => rfl
  | ListData =>
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.exports .Data fits
    refine ⟨_,_,_,_,_,_,go pushed rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,answered,State.listed,State.loading,State.link]
      · rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,answered,State.listed,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,answered,State.listed,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
      · rfl
      · exact ⟨old.settled.1,old.settled.2.1,old.settled.2.2.1,old.settled.2.2.2.1,fun _ => rfl,old.settled.2.2.2.2.2⟩
    · grown r val
  | ListCppNew =>
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.exports .CppNew fits
    refine ⟨_,_,_,_,_,_,go pushed rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,answered,State.listed,State.loading,State.link]
      · rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,answered,State.listed,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,answered,State.listed,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
      · exact ⟨old.settled.1,old.settled.2.1,old.settled.2.2.1,old.settled.2.2.2.1,fun _ => rfl,old.settled.2.2.2.2.2⟩
    · grown r val
  | ListCppTypeinfo =>
    obtain ⟨v,pushed,val⟩ := push_ok b.dynamic.exports .CppTypeinfo fits
    refine ⟨_,_,_,_,_,_,go pushed rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,answered,State.listed,State.loading,State.link]
      · rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,answered,State.listed,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,answered,State.listed,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
      · exact ⟨old.settled.1,old.settled.2.1,old.settled.2.2.1,old.settled.2.2.2.1,fun _ => rfl,old.settled.2.2.2.2.2⟩
    · grown r val
  | KeepExported =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    rfl
  | NoPackage =>
    exact ⟨_,_,_,_,_,_,rfl,settled% h (by simp only [answered,State.described,State.finishing,State.link,h.finish]; rfl) h.loader (kept% old),
      ⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
  | StackIsError =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    exact ⟨old.reports.1,old.reports.2.1,old.reports.2.2.1,old.reports.2.2.2.1,rfl,old.reports.2.2.2.2.2⟩
  | AllLibraries =>
    exact ⟨_,_,_,_,_,_,rfl,Carries.mk
      ⟨h.inputs.argv,by simp [answered,h.inputs.settings],h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
        h.inputs.matched,h.inputs.depth,h.inputs.items⟩
      ⟨h.elf.1,h.elf.2.1,h.elf.2.2⟩ h.kind h.output h.entry h.dirs h.forced h.gc h.header h.finish h.switches h.loader (kept% old),
      ⟨⟨less.inputs.inputs,less.inputs.stack,less.inputs.ordinal,less.inputs.depth⟩,less.dirs,less.forced,less.plugins,less.names⟩⟩
  | WritableCodeIsError =>
    refine ⟨_,_,_,_,_,_,rfl,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,less.names⟩⟩
    more old
    exact ⟨old.reports.1,old.reports.2.1,old.reports.2.2.1,old.reports.2.2.2.1,old.reports.2.2.2.2.1,old.reports.2.2.2.2.2.1,rfl,old.reports.2.2.2.2.2.2.2⟩
  | Pages omagic on => exact set_pages omagic on h less
  | Hint x =>
    obtain ⟨input,common,layout,link,optimization,made,same,room⟩ := set_hint x h
    exact ⟨_,_,_,_,_,_,go made rfl,same,room _ less⟩

local macro "differ" : tactic => `(tactic| (rw [str_lit (by decide +kernel),str_lit (by decide +kernel)]; decide +kernel))

/-- One byte of a name. -/
theorem plain_eq (b : Std.U8) : bald_args_tables.request.plain b = ok (letter b.val) := by
  unfold bald_args_tables.request.plain letter
  have lt (x y : Std.U8) : (x ≤ y) = (x.val ≤ y.val) := rfl
  simp only [lt]
  repeat' split
  all_goals simp_all
  all_goals first | omega | decide | (rename_i x y z; exact ⟨x,y,z⟩)

/-- `define` splits such a text, and reads the number. -/
theorem define_parts {x : String} {v : Str} (t : Text v x) (f : defines x = true) :
    ∃ key value p q, ∃ n : Std.U64, cut x = (key,some value) ∧ numeral value = .ok n.val ∧ Text p key ∧
      core.str.Str.split_once core.str.pattern.PatternChar v '=' = ok (some (p,q)) ∧
      bald_args_words.number.number q = ok (some n) ∧ p.val.all (letter ·.val) = true ∧
      ∃ c l, p.val = c::l ∧ ¬(48 ≤ c.val ∧ c.val ≤ 57) := by
  unfold defines at f
  split at f
  swap
  · cases f
  rename_i key value parts
  obtain ⟨plain,number⟩ := Bool.and_eq_true_iff.mp f
  obtain ⟨n,read⟩ : ∃ n, numeral value = .ok n := by
    cases e : numeral value with
    | ok n => exact ⟨n,rfl⟩
    | error _ => rw [e] at number; cases number
  have whole := t.bytes
  rw [of_cut parts,String.toByteArray_append,String.toByteArray_append,ByteArray.data_append,ByteArray.data_append,
    Array.toList_append,Array.toList_append,show "=".toByteArray.data.toList = [61] by decide +kernel,List.append_assoc] at whole
  obtain ⟨l,r,e,el,er⟩ := List.map_eq_append_iff.mp whole.symm
  obtain ⟨m,r',rfl,em,er'⟩ := List.map_eq_append_iff.mp er
  obtain ⟨d,rfl,ed⟩ : ∃ d : Std.U8, m = [d] ∧ d.val.toUInt8 = 61 := by
    obtain ⟨d,m,rfl,ed,em⟩ := List.map_eq_cons_iff.mp em
    obtain rfl := List.map_eq_nil_iff.mp em
    exact ⟨d,rfl,ed⟩
  obtain rfl : d = 61#u8 := byte (ed.trans (by decide))
  have back : ∀ x : Std.U8, x.val.toUInt8.toNat = x.val := fun x => Nat.mod_eq_of_lt (by scalar_tac)
  have nats : key.toByteArray.data.toList.map UInt8.toNat = l.map (·.val) := by
    rw [← el,List.map_map]
    exact List.map_congr_left fun x _ => back x
  unfold ordinary at plain
  simp only [nats,Bool.and_eq_true,List.all_map] at plain
  obtain ⟨⟨some_,letters⟩,first⟩ := plain
  have letters : l.all (letter ·.val) = true := letters
  have clear : (61#u8 : Std.U8) ∉ l := fun m => by
    have := List.all_eq_true.mp letters _ m
    revert this
    decide
  obtain ⟨o,made,cutting⟩ := CliText.split v '=' 61#u8 (by decide +kernel)
  have cutting : o.map (fun p => (p.1.val,p.2.val)) = CliText.partition 61#u8 v.val := cutting
  have before : ∀ c ∈ l, (c != 61#u8) = true := fun c m => by
    simp only [bne_iff_ne,ne_eq]
    rintro rfl
    exact clear m
  rw [e,CliText.partition,ite_eq_left (by simp),List.takeWhile_append_of_pos before,List.dropWhile_append_of_pos before] at cutting
  simp only [List.cons_append,List.nil_append,bne_self_eq_false,Bool.false_eq_true,not_false_eq_true,List.takeWhile_cons_of_neg,
    List.append_nil,List.dropWhile_cons_of_neg,List.drop_succ_cons,List.drop_zero] at cutting
  obtain ⟨⟨p,q⟩,rfl,same⟩ := Option.map_eq_some_iff.mp cutting
  obtain ⟨ep,eq⟩ := Prod.mk.inj same
  have ep : p.val = l := ep
  have eq : q.val = r' := eq
  have tp : Text p key := text_of_bytes (by rw [ep]; exact el)
  have tq : Text q value := text_of_bytes (by rw [eq]; exact er')
  obtain ⟨n',number,is⟩ := CommandNumbers.number_ok tq read
  refine ⟨key,value,p,q,n',parts,by rw [is]; exact read,tp,made,number,by rw [ep]; exact letters,?_⟩
  cases l with
  | nil => simp at some_
  | cons c l =>
    have : c.val < 48 ∨ 57 < c.val := by simpa using first
    exact ⟨c,l,ep,by omega⟩

theorem symbol_same {x : String} {n : LinkObjects.SymbolName} (h : symbol x = .ok n) :
    x.toByteArray.data.toList.map UInt8.toNat = n.bytes := by
  unfold symbol at h
  simp only at h
  split at h
  · cases h; rfl
  · cases h

/-- Bald's `request::define` keeps the two alike. -/
theorem set_defined {x : String} {v : Str} (t : Text v x) (f : defines x = true) {s u : State} {b : Bald σ} {k m : Nat}
    (h : Carries s b) (r : Spare b (k+1) m) (e : asked "--defsym" s x = .ok u) :
    ∃ dynamic, bald_args_tables.request.valued (str "--defsym") v b.input b.dynamic = ok (true,dynamic) ∧
      Carries u {b with dynamic} ∧ Spare {b with dynamic} k m := by
  have old := h.more
  have less := r.less (Nat.le_succ k)
  have fits : b.dynamic.exports.val.length < U32.max := by
    have := r.names.1 b.dynamic.exports.val.length (by simp [lengths])
    omega
  obtain ⟨key,value,p,q,n,parts,read,tp,made,number,letters,c,l,ep,first⟩ := define_parts t f
  obtain ⟨g,group⟩ : ∃ g, bald_args_state.InputState.group b.input = ok g := by
    obtain ⟨d,gnu,_⟩ := h.inputs.depth
    simp only [bald_args_state.InputState.group,bald_args_brackets.InputGroups.group,bald_args_brackets.InputGroups.grouped,gnu,
      bald_args_brackets.scan.Ordinal.get,bind_ok]
    split <;> exact ⟨_,rfl⟩
  have copied : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str p = ok key := tp
  obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.Definition ⟨key,n,alloc.vec.Vec.len b.input.inputs,g⟩) fits
  have defined : bald_args_tables.request.define v b.input b.dynamic = ok (true,{b.dynamic with exports := v'}) := by
    have full : core.str.Str.is_empty p = ok false := by simp [core.str.Str.is_empty,ep]
    have all : core.str.iter.IteratorBytes.all P.Insts.CoreOpsFunctionFnMutTupleU8Bool ⟨p.val⟩ bald_args_tables.request.plain =
        ok (true,⟨core.str.iter.Bytes.afterAll (letter ·.val) p.val⟩) := by
      rw [core.str.iter.IteratorBytes.all_eq _ _ _ (letter ·.val)]
      · simp only [letters]
      · intro x
        simp only [P.Insts.CoreOpsFunctionFnMutTupleU8Bool.call_mut,plain_eq,bind_ok]
    have at_ : Slice.index_usize p 0#usize = ok c := by
      obtain ⟨c',at_,is⟩ := Straight.result (Slice.index_usize_spec p 0#usize (by simp [ep]))
      rw [at_,is]
      simp [ep]
    have digit : core.num.U8.is_ascii_digit c = ok false := by simp [core.num.U8.is_ascii_digit,first]
    exact go made (go number (go full (go (m := core.str.Str.bytes p) rfl (go all (go (m := core.str.Str.as_bytes p) rfl
      (go at_ (go digit (go group (go copied (go pushed rfl))))))))))
  have mine : definition x = .ok ⟨key,none,n.val⟩ ∧ ∃ sym, symbol key = .ok sym := by
    have e := e
    unfold asked at e
    simp only [show "--defsym" ≠ "--version-script" by decide +kernel,show "--defsym" ≠ "--dynamic-list" by decide +kernel,
      show "--defsym" ≠ "--export-dynamic-symbol-list" by decide +kernel,show "--defsym" ≠ "--exclude-libs" by decide +kernel,
      show "--defsym" ≠ "--format" by decide +kernel,show "--defsym" ≠ "--oformat" by decide +kernel,
      ↓reduceIte] at e
    obtain ⟨d,made,_⟩ := then_ok e
    unfold definition at made ⊢
    simp only [parts] at made ⊢
    obtain ⟨sym,named,made⟩ := then_ok made
    refine ⟨?_,sym,named⟩
    split at made
    · rename_i plain
      simp only [named,read,plain,↓reduceIte]
      rfl
    · obtain ⟨_,no,_⟩ := then_ok made
      cases no
  obtain ⟨mine,sym,named⟩ := mine
  have reads : u = (s.loading fun l => {l with definitions := l.definitions ++ [⟨key,none,n.val⟩]}).options fun o =>
      {o with definitions := o.definitions ++ [⟨sym,n.val,none⟩]} := by
    unfold asked at e
    simp only [show "--defsym" ≠ "--version-script" by decide +kernel,show "--defsym" ≠ "--dynamic-list" by decide +kernel,
      show "--defsym" ≠ "--export-dynamic-symbol-list" by decide +kernel,show "--defsym" ≠ "--exclude-libs" by decide +kernel,
      show "--defsym" ≠ "--format" by decide +kernel,show "--defsym" ≠ "--oformat" by decide +kernel,
      ↓reduceIte,mine] at e
    obtain ⟨d,same,e⟩ := then_ok e
    cases same
    simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,named] at e
    cases e
    rfl
  subst reads
  refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
  · have other : ∀ w ∈ ["--version-script","--dynamic-list","--export-dynamic-symbol-list","--export-dynamic-symbol",
        "--exclude-libs","--format","--oformat","--gpsize","--max-cache-size","--hash-size","--flto-partition"], str "--defsym" ≠ str w := by
      have small : ∀ w ∈ ["--version-script","--dynamic-list","--export-dynamic-symbol-list","--export-dynamic-symbol",
        "--exclude-libs","--format","--oformat","--gpsize","--max-cache-size","--hash-size","--flto-partition"], w.toByteArray.size ≤ 64 ∧ lit "--defsym" ≠ lit w := by decide +kernel
      intro w m
      rw [str_lit (small w m).1,str_lit (by decide +kernel)]
      exact (small w m).2
    simp only [List.forall_mem_cons] at other
    simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,other,
      decide_false,Bool.false_eq_true,↓reduceIte,defined]
  · more old
    · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.options,State.link]
    · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.options,State.link]
    · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.options,State.link]
    · simp only [State.loading,State.options,State.link,old.definitions]; simp [val,defining]
    · have named : key.toByteArray.data.toList.map UInt8.toNat = sym.bytes := symbol_same named
      simp only [State.loading,State.options,State.link,List.map_append,old.assigned]
      simp [numbers,val,defining,named]
  · grown r val

/-- `ordinary` knows both names of the format. -/
theorem ordinary_eq {v : Str} {x : String} (t : Text v x) (h : x = "elf64-x86-64" ∨ x = "default") :
    bald_args_tables.request.ordinary v = ok true := by
  have small : ∀ x ∈ ["elf64-x86-64","default"], x.toByteArray.size ≤ 64 := by decide +kernel
  have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
  have other : str "default" ≠ str "elf64-x86-64" := by differ
  rcases h with rfl | rfl
  · obtain rfl := t.unique (text_str ((small _ (by simp)).trans max))
    simp only [bald_args_tables.request.ordinary,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,↓reduceIte]
  · obtain rfl := t.unique (text_str ((small _ (by simp)).trans max))
    simp only [bald_args_tables.request.ordinary,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,other,decide_false,
      Bool.false_eq_true,decide_true,↓reduceIte]

theorem kept_format {w x : String} {s u : State} (flavor : s.job.options.flavor = some .gnu) (e : asked w s x = .ok u)
    (h : w = "--format" ∨ w = "--oformat") : u = s ∧ (x = "elf64-x86-64" ∨ x = "default") := by
  have gnu : (s.job.options.flavor == some .lld) = false := by rw [flavor]; rfl
  rcases h with rfl | rfl
  all_goals
    simp only [asked,String.reduceEq,gnu,Bool.false_eq_true,↓reduceIte] at e
    split at e
    · rename_i known
      cases e
      exact ⟨rfl,by simpa using known⟩
    · exact (invalid_not e).elim

/-- `exclude` adds the names of a list in order. -/
theorem excluded_names (names : List String) : ∀ (rest : Str) (libs : alloc.vec.Vec String),
    (NameFields.fields [44#u8,58#u8] rest.val).map CommandArchives.raw = names.map (·.toByteArray.data.toList) →
    libs.val.length + names.length ≤ Usize.max →
    ∃ v, bald_args_words.list.exclude_loop libs rest = ok v ∧ v.val = libs.val ++ names := by
  have single : (Array.to_slice (Array.make 2#usize [',',':'])).val.map core.str.pattern.character =
      ([44#u8,58#u8] : List Std.U8).map ([·]) := by decide +kernel
  induction names with
  | nil =>
    intro rest libs same _
    obtain ⟨r,run,is⟩ := NameFields.next_field _ _ single rest
    have run : bald_args_words.list.next_name rest (Array.to_slice (Array.make 2#usize [',',':'])) = ok r := run
    have none_ : NameFields.fields [44#u8,58#u8] rest.val = [] := by simpa using same
    refine ⟨libs,?_,by simp⟩
    unfold bald_args_words.list.exclude_loop
    rw [loop.eq_def]
    cases r with
    | none => simp only [bald_args_words.list.exclude_loop.body,lift,bind_ok,run]
    | some p => exact absurd (none_.symm.trans is.1) (by simp)
  | cons n names ih =>
    intro rest libs same room
    obtain ⟨r,run,is⟩ := NameFields.next_field _ _ single rest
    have run : bald_args_words.list.next_name rest (Array.to_slice (Array.make 2#usize [',',':'])) = ok r := run
    cases r with
    | none =>
      have is : NameFields.fields [44#u8,58#u8] rest.val = [] := is
      rw [is] at same; cases same
    | some p =>
      obtain ⟨a,b⟩ := p
      have is : NameFields.fields [44#u8,58#u8] rest.val = a.val :: NameFields.fields [44#u8,58#u8] b.val := is.1
      rw [is,List.map_cons,List.map_cons,List.cons.injEq] at same
      have made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str a = ok n := text_of_bytes same.1
      rw [List.length_cons] at room
      obtain ⟨u,pushed,val⟩ : ∃ u, alloc.vec.Vec.push libs n = ok u ∧ u.val = libs.val ++ [n] := by
        unfold alloc.vec.Vec.push
        have : libs.val.length + 1 ≤ Usize.max := by omega
        simp only [this,decide_true,Bool.or_true,↓reduceDIte]
        exact ⟨_,rfl,by simp⟩
      obtain ⟨v,rest_,all⟩ := ih b u same.2 (by rw [val,List.length_append,List.length_singleton]; omega)
      refine ⟨v,?_,by rw [all,val,List.append_assoc]; rfl⟩
      have step : bald_args_words.list.exclude_loop.body libs rest = ok (.cont (u,b)) := by
        unfold bald_args_words.list.exclude_loop.body
        refine (bind_ok _ _).trans ?_
        rw [run]
        refine (bind_ok _ _).trans ?_
        change (core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str a >>= fun s1 => _) = _
        rw [made]
        refine (bind_ok _ _).trans ?_
        rw [pushed]
        exact bind_ok _ _
      unfold bald_args_words.list.exclude_loop at rest_ ⊢
      rw [loop.eq_def]
      dsimp only
      rw [step]
      exact (bind_ok _ _).trans rest_

/-- A request that names nothing. -/
theorem unnamed {s : State} {b : Bald σ} {v' : alloc.vec.Vec bald_args_exports.Export} {x : bald_args_exports.Export}
    (old : More s b) (val : v'.val = b.dynamic.exports.val ++ [x])
    (none_ : (exported x,listing x,versioning x,defining x) = ([],[],[],[])) :
    More s {b with dynamic := {b.dynamic with exports := v'}} := by
  simp only [Prod.mk.injEq] at none_
  obtain ⟨n1,n2,n3,n4⟩ := none_
  more old
  · exact old.shown.trans (by simp [val,n1])
  · exact old.lists.trans (by simp [val,n2])
  · exact old.versions.trans (by simp [val,n3])
  · exact old.definitions.trans (by simp [val,n4])
  · exact old.assigned.trans (by simp [numbers,val,n4])

theorem kept_tuning {w x : String} {s u : State} (h : w ∈ ["--gpsize","--max-cache-size","--hash-size","--flto-partition"]) (e : asked w s x = .ok u) : u = s := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  all_goals simp only [asked,String.reduceEq,↓reduceIte,or_true,true_or,or_self] at e
  · obtain ⟨_,_,e⟩ := then_ok e; cases e; rfl
  · obtain ⟨_,_,e⟩ := then_ok e; cases e; rfl
  · obtain ⟨_,_,e⟩ := then_ok e
    split at e
    · exact (invalid_not e).elim
    · cases e; rfl
  · cases e; rfl

/-- Bald only checks the values of these options. -/
theorem tuning {w x : String} (h : w ∈ ["--gpsize","--max-cache-size","--hash-size","--flto-partition"]) {v : Str} (t : Text v x) (f : fine w x) (input : bald_args_state.InputState)
    (dynamic : bald_args_state.ElfDynamicState (σ := σ)) : bald_args_tables.request.valued (str w) v input dynamic = ok (true,dynamic) := by
  have other : ∀ w ∈ ["--gpsize","--max-cache-size","--hash-size","--flto-partition"], ∀ o ∈ ["--version-script","--dynamic-list","--export-dynamic-symbol-list","--export-dynamic-symbol",
      "--exclude-libs","--format","--oformat"] ++ ["--gpsize","--max-cache-size","--hash-size","--flto-partition"], w ≠ o → str w ≠ str o := by
    have small : ∀ w ∈ ["--gpsize","--max-cache-size","--hash-size","--flto-partition"], ∀ o ∈ ["--version-script","--dynamic-list","--export-dynamic-symbol-list","--export-dynamic-symbol",
        "--exclude-libs","--format","--oformat"] ++ ["--gpsize","--max-cache-size","--hash-size","--flto-partition"], w.toByteArray.size ≤ 64 ∧ o.toByteArray.size ≤ 64 ∧ (w ≠ o → lit w ≠ lit o) := by decide +kernel
    intro w m o k ne
    obtain ⟨a,b,c⟩ := small w m o k
    rw [str_lit a,str_lit b]
    exact c ne
  have here := other w h
  have number {x : String} (t : Text v x) (some_ : (numeral x).toOption.isSome = true) :
      ∃ n : Std.U64, bald_args_words.number.number v = ok (some n) ∧ (numeral x).toOption = some n.val := by
    cases e : numeral x with
    | error _ => rw [e] at some_; cases some_
    | ok n =>
      obtain ⟨n',made,is⟩ := CommandNumbers.number_ok t e
      exact ⟨n',made,by rw [is]; rfl⟩
  simp only [List.cons_append,List.nil_append,List.forall_mem_cons] at here
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · obtain ⟨n,made,_⟩ := number t (f.2.1 (.inl rfl))
    simp [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,here,made]
  · obtain ⟨n,made,_⟩ := number t (f.2.1 (.inr rfl))
    simp [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,here,made]
  · have some_ := f.2.2 rfl
    obtain ⟨n,made,is⟩ := number t (Option.isSome_of_any some_)
    rw [is] at some_
    have ne : n ≠ 0#u64 := by
      rintro rfl
      simp at some_
    simp [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,here,made,core.option.Option.is_some_and,
      bald_args_tables.request.valued.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,ne]
  · simp [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,here]

/-- Bald's `request::valued` keeps the two alike. -/
theorem set_asked {w x : String} (m : w ∈ askers) {v : Str} (t : Text v x) (f : fine w x) {s u : State} {b : Bald σ} {k free : Nat}
    (h : Carries s b) (r : Spare b (k+1) (CommandArchives.parting x + 1 + free)) (e : asked w s x = .ok u) :
    ∃ dynamic, bald_args_tables.request.valued (str w) v b.input b.dynamic = ok (true,dynamic) ∧
      Carries u {b with dynamic} ∧ Spare {b with dynamic} k free := by
  have old := h.more
  have finish := h.finish
  have less : Spare b k free := (r.less (Nat.le_succ k)).fewer (Nat.le_add_left ..)
  have small : Spare b (k+1) free := r.fewer (Nat.le_add_left ..)
  have made : core.convert.IntoFrom.into alloc.string.String.Insts.CoreConvertFromShared0Str v = ok x := t
  have fits : b.dynamic.exports.val.length < U32.max := by
    have := r.names.1 b.dynamic.exports.val.length (by simp [lengths])
    omega
  simp only [askers,List.mem_cons,List.not_mem_nil,or_false] at m
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := m
  rotate_right 7
  · obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.InputFormat (alloc.vec.Vec.len b.input.inputs)) fits
    obtain ⟨rfl,known⟩ := kept_format old.flavor e (.inl rfl)
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches (unnamed old val rfl),
      ⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--format" ≠ str "--version-script"),(by differ : str "--format" ≠ str "--dynamic-list"),
        (by differ : str "--format" ≠ str "--export-dynamic-symbol-list"),
        (by differ : str "--format" ≠ str "--export-dynamic-symbol"),(by differ : str "--format" ≠ str "--exclude-libs"),
        decide_false,Bool.false_eq_true,↓reduceIte,ordinary_eq t known,pushed]
    · grown small val
  · obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.OutputFormat x) fits
    obtain ⟨rfl,known⟩ := kept_format old.flavor e (.inr rfl)
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches (unnamed old val rfl),
      ⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--oformat" ≠ str "--version-script"),(by differ : str "--oformat" ≠ str "--dynamic-list"),
        (by differ : str "--oformat" ≠ str "--export-dynamic-symbol-list"),
        (by differ : str "--oformat" ≠ str "--export-dynamic-symbol"),(by differ : str "--oformat" ≠ str "--exclude-libs"),
        (by differ : str "--oformat" ≠ str "--format"),
        decide_false,Bool.false_eq_true,↓reduceIte,ordinary_eq t known,made,pushed]
    · grown small val
  · exact set_defined t (f.1 rfl) h (r.fewer (Nat.le_add_left ..)) e
  iterate 4
    obtain rfl := kept_tuning (by simp) e
    exact ⟨b.dynamic,tuning (by simp) t f _ _,h,less⟩
  · simp only [asked,↓reduceIte] at e
    split at e
    · exact (invalid_not e).elim
    rename_i first
    cases e
    have first : s.job.loading.versionScript = none := by simpa using first
    have none_ := old.versions
    rw [first] at none_
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.Versions ⟨x,alloc.vec.Vec.len b.input.lib_dirs⟩) fits
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        ↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← none_]; simp [versioning,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
    · grown small val
  · cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.List ⟨x,alloc.vec.Vec.len b.input.lib_dirs⟩) fits
    refine ⟨{b.dynamic with args := {b.dynamic.args with dynamic_list_symbolic := true}, exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--dynamic-list" ≠ str "--version-script"),
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.link]
      · simp [State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
      · exact ⟨old.settled.1,old.settled.2.1,old.settled.2.2.1,old.settled.2.2.2.1,fun _ => rfl,old.settled.2.2.2.2.2⟩
    · grown small val
  · cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.List ⟨x,alloc.vec.Vec.len b.input.lib_dirs⟩) fits
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--export-dynamic-symbol-list" ≠ str "--version-script"),
        (by differ : str "--export-dynamic-symbol-list" ≠ str "--dynamic-list"),
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; simp [exported,State.loading,State.link]
      · simp only [← old.listed]; simp [State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
    · grown small val
  · cases e
    obtain ⟨v',pushed,val⟩ := push_ok b.dynamic.exports (.Pattern x) fits
    refine ⟨{b.dynamic with exports := v'},?_,carried% h h.switches ?_,⟨less.inputs,less.dirs,less.forced,less.plugins,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--export-dynamic-symbol" ≠ str "--version-script"),
        (by differ : str "--export-dynamic-symbol" ≠ str "--dynamic-list"),
        (by differ : str "--export-dynamic-symbol" ≠ str "--export-dynamic-symbol-list"),
        decide_false,Bool.false_eq_true,↓reduceIte,made,pushed]
    · more old
      · simp only [val,List.flatMap_append,← old.shown]; rfl
      · simp only [val,List.flatMap_append,← old.lists]; simp [listing,State.loading,State.link]
      · simp only [val,List.flatMap_append,← old.versions]; simp [versioning,State.loading,State.link]
      · exact old.definitions.trans (by simp [val,defining])
      · exact old.assigned.trans (by simp [numbers,val,defining])
    · grown small val
  · cases e
    obtain ⟨v',split,val⟩ := excluded_names (CommandArchives.archives x) v b.dynamic.args.exclude_libs
      (CommandArchives.archives_fields t) (by
        have := r.names.2
        have := CommandArchives.archives_few x
        omega)
    refine ⟨{b.dynamic with args := {b.dynamic.args with exclude_libs := v'}},?_,Carries.mk ⟨h.inputs.argv,h.inputs.settings,h.inputs.plain,h.inputs.saved,h.inputs.coff,h.inputs.lib,
        h.inputs.matched,h.inputs.depth,h.inputs.items⟩ ⟨h.elf.1,h.elf.2.1,h.elf.2.2⟩ h.kind h.output h.entry h.dirs h.forced
        h.gc h.header ?_ h.switches h.loader (kept% old),⟨less.inputs,less.dirs,less.forced,less.plugins,less.names.1,?_⟩⟩
    · simp only [bald_args_tables.request.valued,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,
        (by differ : str "--exclude-libs" ≠ str "--version-script"),
        (by differ : str "--exclude-libs" ≠ str "--dynamic-list"),
        (by differ : str "--exclude-libs" ≠ str "--export-dynamic-symbol-list"),
        (by differ : str "--exclude-libs" ≠ str "--export-dynamic-symbol"),
        decide_false,Bool.false_eq_true,↓reduceIte,bald_args_words.list.exclude,split]
    · simp only [State.finishing,State.link,finish,finishing,val]
    · have := r.names.2
      have := CommandArchives.archives_few x
      simp only [val,List.length_append]
      omega

#print axioms read_request
#print axioms read_asked
#print axioms excluded_names
#print axioms set_hint
#print axioms set_request
#print axioms set_defined
#print axioms set_asked
end CommandRequests
