import CliNamesRefines
import CliReaderRefines

/-! Connect the extracted single-group decision to the selector history.
The long-option exclusion predicate is supplied by the spelling tables. An option's values have already been partitioned. -/
open Aeneas Aeneas.Std Result bald_driver_options
open CliGroups CliDriver CliDriver.Extracted CliNumeric
namespace CliChoice.Extracted

set_option maxHeartbeats 1800000
attribute [local implicit_reducible] Str

variable {σ τ : Type} [scan.Arity σ] [scan.Spellings τ]

def label : Option Str → scan.EmulationOption
  | some s => .Named s
  | none => .Missing

theorem from_group (g : Grammar) (w : Str) (values : Slice Str) (valid : AsciiEdges w) :
    scan.EmulationOption.from_group (driver g) (w, values) =
      ok ((raw names g w values.val).map label) := by
  by_cases sep : w = toStr "-m"
  · subst w
    simp [scan.EmulationOption.from_group, raw, names, core.slice.Slice.first]
    cases values.val.head? <;> rfl
  · have separate : names.separate = toStr "-m" := rfl
    have hint : scan.gnu_cpu_hint w = ok (names.cpu w) := cpu w
    simp [scan.EmulationOption.from_group, raw, separate, sep, joined w valid, hint, llvm_syntax]
    cases g <;> simp [driver, Driver.Insts.CoreCmpPartialEqDriver.eq, Discriminant.read_discriminant,
      Driver.read_discriminant, llvm, elfSyntax]
    all_goals
      cases names.joined w <;> cases names.cpu w <;> simp [label]

private def choice (o : Origin) (fallback : Bool) : Classifier Str := fun d w values => do
  let option ← scan.EmulationOption.from_group d (w, values)
  match option with
  | none => ok none
  | some selected =>
    let value ← selected.name
    let pe ← core.option.Option.map_or
      scan.Options.selection.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrBool
      value fallback (origin o)
    ok (some ⟨pe, value⟩)

theorem one_group (o : Origin) (fallback : Bool) (g : Grammar) (w : Str) (values : Slice Str)
    (edges : ∀ s ∈ values.val, AsciiEdges s)
    (head : AsciiEdges w) :
    choice o fallback (driver g) w values =
      ok ((propose names (fun s => (classify (stripGld o s)).isPe) fallback g w values.val).map encode) := by
  have valid : ∀ s, raw names g w values.val = some (some s) → AsciiEdges s := by
    intro s h
    unfold raw at h
    split at h
    · have eq : values.val.head? = some s := Option.some.inj h
      exact edges s (List.mem_of_mem_head? eq)
    · split at h
      · contradiction
      · apply suffix head
        cases hi : names.joined w <;> simp_all
  unfold choice propose
  rw [from_group g w values head]
  cases h : raw names g w values.val with
  | none => simp
  | some value =>
    cases value with
    | none => simp [label, encode, scan.EmulationOption.name, core.option.Option.map_or]
    | some s =>
      simp [label, encode, scan.EmulationOption.name, core.option.Option.map_or,
        scan.Options.selection.closure.Insts.CoreOpsFunctionFnOnceTupleShared0StrBool.call_once,
        spelling o _ (valid s h), (emulation _).1]

private theorem single (o : Origin) (fallback : Bool) (args : Slice Str) (d : Driver) (i : Std.Usize) :
    scan.Options.selection ⟨args, i, d⟩ (origin o) fallback = readOne (choice o fallback) args d i := by
  unfold scan.Options.selection readOne advance
  congr 1
  funext pair
  rcases pair with ⟨_ | ⟨w, vs⟩, after⟩
  · rfl
  · simp [choice]
    congr 1
    funext opt
    cases opt <;> simp

def decode (word : String → Str) (o : Origin) (fallback : Bool) (g : Grammar) (group : Group) :=
  ballot names (fun v => (classify (stripGld o v)).isPe) fallback word g group

/-- The winner for one command line using the Rust reader and both
Rust searches. These two closure equations specify only which arguments
their callers forward. The decision logic is part of the conclusion. -/
theorem select {R S : Type} (read : Reader Str R) (r : R) (find : Searcher S) (s : S)
    (o : Origin) (fallback : Bool) (ws : List String) (word : String → Str) (args : Slice Str)
    (full : args.val = ws.map word) (sep : ∀ x, word x = toStr "--" ↔ x = "--")
    (width : Grammar → Arity)
    (tables : ∀ (g : Grammar) (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count (driver g) (word x) (y.map word) = ok n ∧ n.val = width g x y)
    (edges : ∀ x, AsciiEdges (word x))
    (one : ∀ d i, read.call r (d, i) = scan.Options.selection ⟨args, i, d⟩ (origin o) fallback)
    (query : ∀ d i j, find.call s (d, i, j) = scan.Options.seek args d i j) :
    scan.choose read find (origin o) (Slice.len args) fallback r s =
      ok (result o none (history (ofArgs ws width (decode word o fallback)) o fallback 0)) := by
  apply selected read r ws word args full sep width tables _ (choice o fallback) _ _ find s o fallback query
  · intro g x xs values given
    have all : ∀ v ∈ values.val, AsciiEdges v := by
      rw [given]
      intro v mem
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
      exact edges a
    simpa only [decode, ballot, given] using one_group o fallback g (word x) values all (edges x)
  · intro d i
    exact (one d i).trans (single o fallback args d i)

end CliChoice.Extracted
