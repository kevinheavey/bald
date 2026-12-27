import CommandRead
import Batteries.Tactic.OpenPrivate
open private unresolved from LinkReferenceOptions
/-! What `parse` does with one word, for every option that the reference knows. The two theorems about growth follow each
option once, so this file takes minutes. -/
open LinkReference.Command
namespace CommandComplete

/-- What a command asked for stays. Only `--flavor` changes the linker whose rules count. -/
structure Grows (s t : State) : Prop where
  given : s.job.given <+: t.job.given
  definitions : s.job.loading.definitions <+: t.job.loading.definitions
  inputs : s.job.inputs <+: t.job.inputs
  flavor : t.job.options.flavor = s.job.options.flavor

theorem Grows.refl (s : State) : Grows s s := ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl⟩
theorem Grows.trans {s t u : State} (a : Grows s t) (b : Grows t u) : Grows s u :=
  ⟨a.given.trans b.given,a.definitions.trans b.definitions,a.inputs.trans b.inputs,b.flavor.trans a.flavor⟩

theorem add_grows (s : State) (x : LinkReference.ScriptSource.Argument) : Grows s (s.addInput x) := by
  unfold State.addInput
  split
  · exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl⟩
  · exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_append _ _,rfl⟩

syntax "grown" : tactic
macro_rules | `(tactic| grown) => `(tactic| first
  | exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl⟩
  | exact ⟨List.prefix_append _ _,List.prefix_rfl,List.prefix_rfl,rfl⟩
  | exact ⟨List.prefix_rfl,List.prefix_append _ _,List.prefix_rfl,rfl⟩
  | exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_append _ _,rfl⟩
  | (split <;> grown)
  | (refine Grows.trans ?_ (add_grows _ _); exact ⟨List.prefix_rfl,List.prefix_rfl,List.prefix_rfl,rfl⟩))

/-- Follow each way in which `e` can succeed. -/
syntax "ways " ident : tactic
macro_rules | `(tactic| ways $e:ident) => `(tactic| first
  | exact (CommandInputs.invalid_not $e).elim
  | (cases $e:ident; done)
  | (split at $e:ident <;> ways $e:ident)
  | (obtain ⟨_,_,then_⟩ := CommandOptions.then_ok $e; clear $e:ident; rename' then_ => $e:ident; (try dsimp only at $e:ident); ways $e:ident)
  | (cases $e:ident; grown))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem nullary_grows {n : String} {f : State → LinkObjects.ResultOf State} (h : nullary n = some f) {s t : State} (e : f s = .ok t) :
    Grows s t := by
  have choose {k} (e : s.choose k = .ok t) : Grows s t := by unfold State.choose at e; ways e
  have partly (e : s.partly = .ok t) : Grows s t := by unfold State.partly at e; ways e
  unfold nullary at h
  dsimp only at h
  split at h
  all_goals first
    | (cases h; cases e; grown)
    | (cases h; first | exact choose e | exact partly e)
    | (cases h; dsimp only at e; split at e <;> first | (cases e; grown) | exact partly e | cases e)
    | (split at h <;> cases h; cases e; grown)
    | (cases h; dsimp only at e; ways e)

theorem keyword_grows {s t : State} {x : String} (e : keyword s x = .ok t) : Grows s t := by
  unfold keyword at e
  generalize cut x = c at e
  obtain ⟨key,value⟩ := c
  cases value <;> dsimp only at e <;> ways e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem valued_grows {n : String} {f : State → String → LinkObjects.ResultOf State} (h : valued n = some f) (other : n ≠ "flavor")
    {s t : State} {x : String} (e : f s x = .ok t) : Grows s t := by
  unfold valued at h
  split at h
  · cases h; cases e; exact .refl s
  dsimp only at h
  split at h
  all_goals cases h
  all_goals first
    | exact absurd rfl other
    | (cases e; grown)
    | exact keyword_grows e
    | (dsimp only at e; ways e)
    | (delta unresolved at e; ways e)

/-- All names of options without a value. -/
def lone : List String := 
  ["shared","Bshareable","pie","pic-executable","no-pie","nopie","no-pic-executable","static-pie","static","Bstatic","dn",
   "non_shared","Bdynamic","dy","call_shared","trace","print-gc-sections","no-print-gc-sections","print-memory-usage",
   "no-error-execstack","warn-execstack","warn-execstack-objects","no-warn-execstack","no-error-rwx-segments",
   "warn-rwx-segments","no-warn-rwx-segments","cref","no-cref","error-execstack","error-rwx-segments","default-symver",
   "noinhibit-exec","noinhibit_exec","nmagic","omagic","no-nmagic","no-omagic","no-dynamic-linker","as-needed",
   "no-as-needed","copy-dt-needed-entries","add-needed","no-copy-dt-needed-entries","no-add-needed","whole-archive",
   "no-whole-archive","push-state","pop-state","start-lib","end-lib","start-group","end-group","fortran-common",
   "no-fortran-common","eh-frame-hdr","no-eh-frame-hdr","nostdlib","fix-cortex-a53-843419","no-fix-cortex-a53-843419",
   "gc-sections","no-gc-sections","optimize-layout","extend-branches","relax-gp","no-relax-gp","relax-fast","relax",
   "no-relax","secure-plt","no-undefined","allow-shlib-undefined","no-allow-shlib-undefined","undefined-version",
   "no-undefined-version","export-dynamic","gc-keep-exported","no-export-dynamic","enable-new-dtags","disable-new-dtags",
   "Bsymbolic","Bsymbolic-functions","Bsymbolic-non-weak","Bsymbolic-non-weak-functions","Bno-symbolic","Bgroup",
   "dynamic-list-data","dynamic-list-cpp-new","dynamic-list-cpp-typeinfo","warn-unresolved-symbols",
   "error-unresolved-symbols","no-warnings","w","fatal-warnings","no-fatal-warnings","allow-multiple-definition",
   "no-allow-multiple-definition","gnu-unique","no-gnu-unique","relocatable","d","dc","dp","Ur","force-group-allocation",
   "unique","strip-all","strip-debug","discard-all","discard-locals","discard-none","build-id","no-build-id",
   "package-metadata","emit-relocs","print-map","icf","no-icf","print-icf-sections","no-print-icf-sections","no-pie-warning",
   "no-stats","EL","check-sections","no-check-sections","no-rosegment","rosegment","xosegment","no-xosegment",
   "no-strip-discarded","strip-discarded","ctors-in-init-array","text-reorder","no-text-reorder",
   "no-ld-generated-unwind-info","ld-generated-unwind-info","disable-linker-version","no-gdb-index","no-debug-names",
   "no-android-memtag-note","no-apply-dynamic-relocs","no-execute-only","incremental","no-incremental","sort_common",
   "sort-common","traditional-format","force-exe-suffix","Qy","no-dependent-libraries","ignore-function-address-equality",
   "ignore-data-address-equality","gdb-index","debug-names","no-warn-mismatch","no-warn-search-mismatch",
   "warn-search-mismatch","warn-common","no-warn-common","warn-once","warn-constructors","no-warn-constructors",
   "warn-multiple-gp","warn-alternate-em","warn-section-align","warn-shared-textrel","no-warn-shared-textrel","warn-textrel",
   "no-warn-textrel","warn-ifunc-textrel","no-warn-ifunc-textrel","warn-backrefs","no-warn-backrefs","warn-symbol-ordering",
   "no-warn-symbol-ordering","warn-drop-version","no-warn-drop-version","no-enum-size-warning","no-wchar-size-warning",
   "check-dynamic-relocations","no-check-dynamic-relocations","detect-odr-violations","no-detect-odr-violations",
   "accept-unknown-input-arch","no-accept-unknown-input-arch","disable-multiple-abs-defs","check-uleb128","no-check-uleb128",
   "demangle","no-demangle","color-diagnostics","no-color-diagnostics","vs-diagnostics","no-print-map-discarded",
   "no-print-map-locals","stats","perf","verbose","v","V","g","enable-non-contiguous-regions-warnings","threads",
   "no-threads","fork","no-fork","detach","no-detach","quick-exit","no-quick-exit","full-shutdown","map-whole-files",
   "no-map-whole-files","keep-files-mapped","no-keep-files-mapped","keep-memory","no-keep-memory","reduce-memory-overheads",
   "mmap-output-file","no-mmap-output-file","posix-fallocate","no-posix-fallocate","preread-archive-symbols",
   "call-graph-profile-sort","no-call-graph-profile-sort","bp-compression-sort-startup-functions",
   "no-bp-compression-sort-startup-functions","verbose-bp-section-orderer","flto","plugin-save-temps","save-temps",
   "disable-verify","lto-CGO2","lto-O2","lto-debug-pass-manager","no-lto-","lto-pgo-warn-mismatch",
   "no-lto-pgo-warn-mismatch","lto-whole-program-visibility","no-lto-whole-program-visibility",
   "lto-validate-all-vtables-have-type-infos","no-lto-validate-all-vtables-have-type-infos",
   "lto-unique-basic-block-section-names","no-lto-unique-basic-block-section-names","lto-basic-block-address-map",
   "no-lto-basic-block-address-map","lto-cs-profile-generate","opt-remarks-with-hotness","no-fat-lto-objects",
   "fat-lto-objects","strip-lto-sections","ctf-variables","no-ctf-variables"]
/-- All names of options with a value. -/
def valuing : List String := 
  ["gpsize","max-cache-size","hash-size","flto-partition","demangle","output","repair","entry","undefined","require-defined",
   "defsym","unresolved-symbols","ignore-unresolved-symbol","filter","auxiliary","audit","depaudit","image-base",
   "Ttext-segment","Tbss","Tdata","Ttext","section-start","Tldata-segment","Trodata-segment","architecture","format",
   "oformat","init","fini","sysroot","chroot","library-path","library","script","orphan-handling","flavor","archive-mode","z","m",
   "dynamic-linker","I","rpath-link","soname","sort-section","just-symbols","rpath","version-script","dynamic-list",
   "export-dynamic-symbol-list","export-dynamic-symbol","hash-style","pack-dyn-relocs","build-id","package-metadata",
   "sort-common","compress-debug-sections","wrap","exclude-libs","Map","icf","keep-unique","retain-symbols-file",
   "version-exports-section","undefined-glob","trace-symbol","unique","dependency-file","print-archive-stats","why-extract","plugin","plugin-opt",
   "hash-bucket-empty-fraction","thread-count","thread-count-initial","thread-count-middle","thread-count-final",
   "read-workers","spare-dynamic-tags","mllvm","lto","lto-O","lto-CGO","lto-partitions","lto-aa-pipeline","lto-newpm-passes",
   "lto-sample-profile","lto-cs-profile-file","cs-profile-path","lto-obj-path","lto-basic-block-sections",
   "lto-known-safe-vtables","lto-library","lto-adapter","load-pass-plugin","opt-remarks-filename","opt-remarks-format",
   "opt-remarks-passes","opt-remarks-hotness-threshold","thinlto-cache-dir","thinlto-cache-policy","thinlto-jobs",
   "thinlto-distributor","thinlto-distributor-arg","thinlto-remote-compiler","thinlto-remote-compiler-arg",
   "thinlto-remote-compiler-prepend-arg","thinlto-single-module","ctf-share-types","symbol-ordering-file",
   "call-graph-ordering-file","irpgo-profile","bp-startup-sort","bp-compression-sort","bp-compression-sort-section",
   "warn-backrefs-exclude","error-limit","build-id-chunk-size-for-treehash","build-id-min-file-size-for-treehash",
   "icf-iterations","cache","threads","color-diagnostics","save-temps","call-graph-profile-sort"]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem nullary_named {n : String} {f} (h : nullary n = some f) : n ∈ lone := by
  unfold nullary at h
  dsimp only at h
  split at h
  all_goals try decide +kernel
  split at h
  · rename_i m
    exact (by decide +kernel : ∀ n ∈ inert, n ∈ lone) _ (List.contains_iff_mem.mp m)
  · cases h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
theorem valued_named {n : String} {f} (h : valued n = some f) : n ∈ valuing := by
  unfold valued at h
  split at h
  · rename_i m
    rw [Bool.or_eq_true,Bool.and_eq_true] at m
    rcases m with m | ⟨m,o⟩
    · exact (by decide +kernel : ∀ n ∈ inertValue, n ∈ valuing) _ (List.contains_iff_mem.mp m)
    · exact (by decide +kernel : ∀ n ∈ optionalValue, n ∈ valuing) _ (List.contains_iff_mem.mp m)
  dsimp only at h
  split at h
  all_goals first
    | decide +kernel
    | cases h

open CommandOptions (then_ok)
open CommandInputs (invalid_not)

/-- How the reference takes the first word of a line. -/
inductive Reads (s : State) (arg : String) : List String → State → List String → Prop
  | joined {raw n x f u rest} : longName arg = some raw → cut raw = (n,some x) → ¬ n.length < 2 → valued n = some f →
      apply s n (f · x) = .ok u → Reads s arg rest u rest
  | next {raw n x f u rest} : longName arg = some raw → cut raw = (n,none) → ¬ n.length < 2 → valued n = some f → optionalValue.contains n = false →
      apply s n (f · x) = .ok u → Reads s arg (x::rest) u rest
  | alone {raw n f u rest} : longName arg = some raw → cut raw = (n,none) → ¬ n.length < 2 →
      ((valued n).isSome && !optionalValue.contains n) = false → nullary n = some f → apply s n f = .ok u → Reads s arg rest u rest
  | file {rest} : CommandWords.isFile arg = true → Reads s arg rest (s.add arg) rest
  | letter {n f u rest} : longName arg = none → shortNullary.lookup arg = some n → nullary n = some f → apply s n f = .ok u → Reads s arg rest u rest
  | level {n rest} : arg.startsWith "-O" = true → numeral (arg.drop 2).toString = .ok n → Reads s arg rest s rest
  | glued {c n f u rest} : longName arg = none → CommandWords.isFile arg = false → shortNullary.lookup arg = none → arg.startsWith "-O" = false →
      arg.toList[1]? = some c → short.lookup c = some n → valued n = some f → 2 < arg.length → abbreviates arg = false →
      apply s n (f · (arg.drop 2).toString) = .ok u → Reads s arg rest u rest
  | short {c n f x u rest} : longName arg = none → CommandWords.isFile arg = false → shortNullary.lookup arg = none → arg.startsWith "-O" = false →
      arg.toList[1]? = some c → short.lookup c = some n → valued n = some f → ¬ 2 < arg.length →
      apply s n (f · x) = .ok u → Reads s arg (x::rest) u rest

theorem reads_word {s t : State} {arg : String} {rest : List String} (h : parse s (arg::rest) = .ok t) :
    arg = "--" ∧ rest = [] ∧ s = t ∨ ∃ u tail, Reads s arg rest u tail ∧ parse u tail = .ok t := by
  by_cases last : arg = "--"
  · subst last
    rw [parse] at h
    split at h
    · exact (invalid_not h).elim
    · split at h
      · exact (invalid_not h).elim
      · rename_i e
        cases h
        refine .inl ⟨rfl,?_,rfl⟩
        cases rest with
        | nil => rfl
        | cons _ _ => exact (e rfl).elim
  right
  rw [parse] at h
  swap
  · exact last
  split at h
  · rename_i raw long
    generalize parts : cut raw = c at h
    obtain ⟨n,value⟩ := c
    dsimp only at h
    by_cases size : n.length < 2
    · rw [ite_eq_left size] at h
      exact (invalid_not h).elim
    rw [ite_eq_right size] at h
    split at h
    · rename_i x
      split at h
      · rename_i f known
        obtain ⟨u,run,h⟩ := then_ok h
        exact ⟨u,_,.joined long parts size known run,h⟩
      · exact (invalid_not h).elim
    · rename_i no
      obtain rfl : value = none := by
        cases value with
        | none => rfl
        | some x => exact (no x rfl).elim
      split at h
      · rename_i takes
        rw [Bool.and_eq_true,Bool.not_eq_true'] at takes
        split at h
        · rename_i f known
          split at h
          · obtain ⟨u,run,h⟩ := then_ok h
            exact ⟨u,_,.next long parts size known takes.2 run,h⟩
          · exact (invalid_not h).elim
        · exact (invalid_not h).elim
      · rename_i takes
        split at h
        · rename_i f known
          obtain ⟨u,run,h⟩ := then_ok h
          exact ⟨u,_,.alone long parts size (by simpa using takes) known run,h⟩
        · exact (invalid_not h).elim
  rename_i long
  dsimp only at h
  replace long : longName arg = none := by
    cases e : longName arg with
    | none => rfl
    | some raw => exact absurd e (long raw)
  split at h
  · rename_i file
    exact ⟨_,_,.file file,h⟩
  rename_i file
  replace file : CommandWords.isFile arg = false := by simpa [CommandWords.isFile] using file
  split at h
  · rename_i n row
    split at h
    · rename_i f known
      obtain ⟨u,run,h⟩ := then_ok h
      exact ⟨u,_,.letter long row known run,h⟩
    · exact (invalid_not h).elim
  rename_i none_
  replace none_ : shortNullary.lookup arg = none := by
    cases e : shortNullary.lookup arg with
    | none => rfl
    | some raw => exact absurd e (none_ raw)
  split at h
  · rename_i level
    obtain ⟨n,read,h⟩ := then_ok h
    exact ⟨_,_,.level level read,h⟩
  rename_i level
  replace level : arg.startsWith "-O" = false := by simpa using level
  split at h
  swap
  · exact (invalid_not h).elim
  rename_i n row
  obtain ⟨c,at_,row⟩ := Option.bind_eq_some_iff.mp row
  split at h
  swap
  · exact (invalid_not h).elim
  rename_i f known
  split at h
  · exact (invalid_not h).elim
  rename_i full
  split at h
  · rename_i more
    obtain ⟨u,run,h⟩ := then_ok h
    refine ⟨u,_,.glued long file none_ level at_ row known more ?_ run,h⟩
    simpa [more] using full
  · rename_i less
    split at h
    · obtain ⟨u,run,h⟩ := then_ok h
      exact ⟨u,_,.short long file none_ level at_ row known less run,h⟩
    · exact (invalid_not h).elim

#print axioms nullary_grows
#print axioms valued_grows
#print axioms reads_word
end CommandComplete
