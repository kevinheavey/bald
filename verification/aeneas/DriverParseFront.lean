import ArgsParser
import IteratorIndex

/-! GNU entry flags and the file-independent prefix. No path conversion,
chroot resolution or file test is needed when named yields no candidates. -/
open Aeneas Aeneas.Std Result bald_args_parser bald_args_pe_gnu
open bald_args_script_files.symbols core.iter.traits.iterator Relr.Dynamic.Extracted
namespace DriverParseFront

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem grammar (em : Emulation) (bfd aliasBit : Bool) :
    ParserDriver.of .Gnu em bfd aliasBit = ok .Gnu ∧
    ParserDriver.grammar .Gnu = ok .Gnu ∧
    ParserDriver.script_search .Gnu = ok .ParsedDirectories ∧
    ParserDriver.lld_semantics .Gnu = ok false ∧
    ParserDriver.elf_lld_syntax .Gnu = ok false ∧
    ParserDriver.is_pe .Gnu = ok false := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  cases em <;> simp [ParserDriver.of, Emulation.is_pe, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
    Emulation.Insts.CoreCmpPartialEqEmulation.eq]

/-- In caller order. Return _40 (early directories), _45 (lld), _46 (gnu).
Use the translated PartialEq implementations for both tests. -/
def flags (selected : ParserDriver) : Result (Bool × Bool × Bool) := do
  let driver ← selected.grammar
  let _ ← last_wins_grammar selected
  let _ ← selected.elf_lld_syntax
  let _ ← selected.is_pe
  let lld ← selected.lld_semantics
  let search ← selected.script_search
  let early ← ScriptSearch.Insts.CoreCmpPartialEqScriptSearch.eq search .BeforeParsing
  let gnu ← bald_driver_options.Driver.Insts.CoreCmpPartialEqDriver.eq driver .Gnu
  ok (early,lld,gnu)

theorem gnuFlags : flags .Gnu = ok (false,false,true) := by
  simp [flags, last_wins_grammar, ParserDriver.grammar, ParserDriver.lld_semantics,
    ParserDriver.is_pe, ParserDriver.elf_lld_syntax, ParserDriver.script_search,
    bald_driver_options.Driver.Insts.CoreCmpPartialEqDriver.eq,
    ScriptSearch.Insts.CoreCmpPartialEqScriptSearch.eq, Discriminant.read_discriminant,
    bald_driver_options.Driver.read_discriminant, ScriptSearch.read_discriminant]

def argv (strip : Bool) : List Str :=
  [toStr "-static"] ++ (if strip then [toStr "-s"] else []) ++
    [toStr "-z", toStr "noexecstack", toStr "-o", toStr "out", toStr "a.o", toStr "b.o"]

abbrev project := named.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0Shared1StrOptionPairUsizeShared2Str
abbrev indexed := IteratorEnumerate (IteratorSliceIter Str)

def Unnamed (x : Str) := ∀ (s : Slice Str) (i : Std.Usize),
  project.call_mut s (i,x) = ok (none,s)

theorem notIgnored (x : Str)
    (a : x ≠ toStr "--stats") (b : x ≠ toStr "-stats")
    (c : x ≠ toStr "-print_statistics") (d : x ≠ toStr "--no-fork")
    (e : core.str.Str.starts_with core.str.pattern.PatternStr x
      (toStr "-plugin-opt=-fresolution=") = ok false) :
    switch.ignore_in_relink x = ok false := by
  simp [switch.ignore_in_relink,core.str.traits.PartialEqStr.eq,a,b,c,d,e]

theorem output : switch.ignore_in_relink (toStr "-o") = ok false := by
  apply notIgnored <;> first | decide +kernel | (unfold core.str.Str.starts_with; congr 1; decide +kernel)

private theorem absent (x : Str)
    (a : x ≠ toStr "-R") (b : x ≠ toStr "-just-symbols")
    (c : x ≠ toStr "--just-symbols")
    (d : core.str.Str.starts_with core.str.pattern.PatternStr x (toStr "-R") = ok false)
    (e : core.str.Str.strip_prefix core.str.pattern.PatternStr x (toStr "--") = ok none)
    (f : ∃ y, core.str.Str.strip_prefix core.str.pattern.PatternChar x '-' = ok y ∧
      ∀ z, y = some z → core.str.Str.strip_prefix core.str.pattern.PatternStr z
        (toStr "just-symbols=") = ok none) : Unnamed x := by
  intro s i
  obtain ⟨y,hy,h⟩ := f
  simp [named.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared0Shared1StrOptionPairUsizeShared2Str.call_mut,
    core.str.traits.PartialEqStr.eq,a,b,c,d,e,core.option.Option.or_else,
    named.closure.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared5Str.call_once,
    hy,core.option.Try.branch,core.option.FromResidual.from_residual]

  cases y with
  | none => simp
  | some y => simp [h y rfl]

private theorem absentOf (x : Str)
    (a : x ≠ toStr "-R") (b : x ≠ toStr "-just-symbols")
    (c : x ≠ toStr "--just-symbols")
    (d : (core.str.pattern.width [(toStr "-R").val] x.val).isSome = false)
    (e : core.str.pattern.width [(toStr "--").val] x.val = none)
    (f : core.str.pattern.width [(toStr "just-symbols=").val] (x.val.drop 1) = none) :
    Unnamed x := by
  apply absent x a b c
  · exact congrArg ok d
  · change ok (Option.map _ (core.str.pattern.width [(toStr "--").val] x.val)) = _
    rw [e]; rfl
  · refine ⟨_,rfl,?_⟩
    intro z hz
    simp [core.str.pattern.width, core.str.pattern.character] at hz
    rw [← hz.2, show (toStr "-").val.length = 1 by decide +kernel]
    simp [core.str.Str.strip_prefix,Str.dropBytes]
    simpa using f

theorem ordinary (strip : Bool) : ∀ x ∈ argv strip,
    Unnamed x ∧ switch.ignore_in_relink x = ok false := by
  cases strip <;> simp only [argv, Bool.false_eq_true, ↓reduceIte, List.cons_append,
    List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  all_goals
    repeat' first
      | apply And.intro
      | apply absentOf <;> decide +kernel
      | apply notIgnored <;> first | decide +kernel | (unfold core.str.Str.starts_with; congr 1; decide +kernel)

theorem exhausted (s : Slice Str) (i : Std.Usize) (xs : List Str)
    (drop : s.val.drop i.val = xs) (clean : ∀ x ∈ xs, Unnamed x) :
    ∃ j, (IteratorFilterMap indexed project).next ⟨enumerate s i,s⟩ =
      ok (none,⟨enumerate s j,s⟩) := by
  induction xs generalizing i with
  | nil =>
    refine ⟨i,?_⟩
    have done := stop s i drop
    unfold advance at done
    change core.iter.adapters.filter_map.FilterMap.next _ _ _ = _
    unfold core.iter.adapters.filter_map.FilterMap.next
    rw [loop.eq_def]
    simp [done]
  | cons x xs ih =>
    obtain ⟨j,_,_,step,tail,_⟩ := stepEnum s i x xs drop
    obtain ⟨k,hk⟩ := ih j tail (fun y m => clean y (by simp [m]))
    refine ⟨k,?_⟩
    unfold advance at step
    have first := clean x (by simp) s i
    simp only at first
    change core.iter.adapters.filter_map.FilterMap.next _ _ _ = _
    unfold core.iter.adapters.filter_map.FilterMap.next
    rw [loop.eq_def]
    simp [step,first]
    exact hk

theorem symbols {σ : Type} [Foreign σ] [Calls σ] (root : Option std.path.Path)
    (s : Slice Str) (words : ∀ x ∈ s.val, Unnamed x) :
    before_symbols root s = ok s := by
  obtain ⟨j,h⟩ := exhausted s 0#usize s.val rfl words
  unfold before_symbols named
  simp only [core.slice.Slice.iter,Iterator.enumerate.trait_default,Iterator.enumerate.default,Iterator.filter_map.default,bind_ok]
  unfold Iterator.find.default
  rw [loop.eq_def]
  change core.iter.adapters.filter_map.FilterMap.next _ _ _ = _ at h
  unfold indexed project enumerate at h
  simp at h
  simp [h,core.option.Option.map_or]

#print axioms notIgnored
#print axioms exhausted
#print axioms grammar
#print axioms gnuFlags

#print axioms ordinary
#print axioms output
#print axioms symbols
end DriverParseFront
