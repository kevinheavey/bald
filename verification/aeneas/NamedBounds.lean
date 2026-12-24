import LayoutSymbolRange
import BaldJoinLayout
import Straight

/-! The two ends of a named output section, which names such as `__start_x` and `__init_array_start`
stand for. The table of output sections by name is arbitrary here. -/
open Aeneas Aeneas.Std Result
namespace NamedBounds
open bald_layout_symbol_range bald_layout_symbol_range.bald_layout_merge_types
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Outputs (σ : Type) [Foreign σ] := Slice (OutputSection (σ := σ))
abbrev Names := bald_layout_symbol_range.hashbrown_1.map.HashMap (Slice Std.U8) OutputSectionId
  bald_layout_symbol_range.rustc_hash.FxBuildHasher bald_layout_symbol_range.allocator_api2.stable.alloc.global.Global

/-- What the table has for a name. -/
def lookup (σ : Type) [Foreign σ] [Calls σ] (names : Names) (n : Slice Std.U8) : Result (Option OutputSectionId) :=
  hashbrown_1.map.HashMap.get (σ := σ) (Box.Insts.CoreCmpEq alloc.alloc.Global (Slice.Insts.CoreCmpEq core.cmp.EqU8))
    (Box.Insts.CoreHashHash alloc.alloc.Global (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)
    (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq core.cmp.EqU8)
      (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global)) names n

/-- Whether the table has the name. -/
def has (σ : Type) [Foreign σ] [Calls σ] (names : Names) (n : Slice Std.U8) : Result Bool :=
  hashbrown_1.map.HashMap.contains_key (σ := σ) (Box.Insts.CoreCmpEq alloc.alloc.Global (Slice.Insts.CoreCmpEq core.cmp.EqU8))
    (Box.Insts.CoreHashHash alloc.alloc.Global (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
    rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator
    (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)
    (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq core.cmp.EqU8)
      (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global)) names n

private theorem split {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

-- Additions are checked or wrap, depending on the build.
set_option linter.unusedSimpArgs false in
/-- A section that exists: the names stand for its start and its end. -/
theorem present {outs : Outputs σ} {names : Names} {n : Slice Std.U8} {dot : Option Std.U64} {id : OutputSectionId}
    {x : OutputSection (σ := σ)} (found : lookup σ names n = ok (some id)) (here : outs.val[id.val]? = some x)
    (room : x.addr.val + x.size.val < 2^64) {r : Std.U64 × Std.U64}
    (run : section_bounds outs names n false dot = ok r) : r.1 = x.addr ∧ r.2.val = x.addr.val + x.size.val := by
  have at_ : outs.index_usize (UScalar.cast .Usize id) = ok x := by
    have same : (UScalar.cast .Usize id : Std.Usize).val = id.val := by scalar_tac
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,same,here]
  unfold lookup at found
  unfold section_bounds at run
  obtain ⟨e,sum,wrap,value⟩ := Straight.plus64 x.addr x.size (by scalar_tac)
  have call : section_bounds.closure.Insts.CoreOpsFunctionFnOnceTupleShared3OutputSectionIdPairU64U64.call_once (outs,false) id =
      ok (x.addr,e) := by
    simp [section_bounds.closure.Insts.CoreOpsFunctionFnOnceTupleShared3OutputSectionIdPairU64U64.call_once,OutputSectionId.index,at_,
      sum,wrap,lift]
  simp [found,core.option.Option.map,call,core.option.Option.unwrap_or_else] at run
  subst run
  exact ⟨rfl,value⟩

/-- No such section: the names are zero. -/
theorem absent {outs : Outputs σ} {names : Names} {n : Slice Std.U8} (found : lookup σ names n = ok none)
    {r : Std.U64 × Std.U64} (run : section_bounds outs names n false none = ok r) : r = (0#u64,0#u64) := by
  unfold lookup at found
  unfold section_bounds at run
  simp only [found,bind_ok,core.option.Option.map,core.option.Option.unwrap_or_else,
    section_bounds.closure_1.Insts.CoreOpsFunctionFnOnceTuplePairU64U64.call_once,core.option.Option.filter,lift,
    core.option.Option.unwrap_or] at run
  simpa using run.symm

/-- An array that exists. -/
theorem array {outs : Outputs σ} {names : Names} {n : Slice Std.U8} {base : Std.U64} {gnu : Option (Std.U64 × Std.U64)}
    {id : OutputSectionId} {x : OutputSection (σ := σ)} (some_ : has σ names n = ok true) (found : lookup σ names n = ok (some id))
    (here : outs.val[id.val]? = some x)
    (room : x.addr.val + x.size.val < 2^64) {r : Std.U64 × Std.U64} (run : array_bounds outs names n base gnu = ok r) :
    r.1 = x.addr ∧ r.2.val = x.addr.val + x.size.val := by
  unfold has at some_
  unfold array_bounds at run
  simp only [some_,bind_ok,ite_true] at run
  exact present found here room run

/-- One that does not is empty: both of its names have one value. -/
theorem no_array {outs : Outputs σ} {names : Names} {n : Slice Std.U8} {base : Std.U64} {gnu : Option (Std.U64 × Std.U64)}
    (none_ : has σ names n = ok false) {r : Std.U64 × Std.U64} (run : array_bounds outs names n base gnu = ok r) : r.1 = r.2 := by
  unfold has at none_
  unfold array_bounds at run
  simp only [none_,bind_ok,Bool.false_eq_true,ite_false] at run
  obtain ⟨v,-,run⟩ := split run
  simp only [Result.ok.injEq] at run
  subst run
  rfl

/-! ## The reference -/
open LinkObjects LinkPlan LinkReference BaldStage

/-- The parts follow each other in an output section, from one offset to another. -/
def Follows (g : Plan) : Nat → List Part → Nat → Prop
  | n, [], stop => n = stop
  | n, p :: ps, stop => (g.place p.block.id).2 = Packing.roundTo (max 1 p.alignment) n ∧
      Follows g ((g.place p.block.id).2 + p.size) ps stop

private theorem shifted {a x n : Nat} (pos : 0 < a) (even : x % a = 0) : x + Packing.roundTo a n = Packing.roundTo a (x + n) := by
  obtain ⟨k,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  unfold Packing.roundTo
  rw [show a*k + n + a - 1 = (n + a - 1) + a*k by omega,Nat.add_mul_div_left _ _ pos,Nat.mul_add,Nat.add_comm]

theorem packed {a : Addresses} {g : Plan} {t : Target} {k : Nat} {o : bald_output_apply_types.bald_layout_merge_types.OutputSection}
    (there : a.outputs[k]? = some o) : ∀ (qs : List Part) (n stop : Nat),
      (∀ p ∈ qs, atId (g.layout a t) p.block.id = g.base a p ∧ (g.place p.block.id).1 = k ∧ o.addr.val % max 1 p.alignment = 0) →
      Follows g n qs stop → Named.Packed (g.layout a t) (o.addr.val + n) qs (o.addr.val + stop) := by
  intro qs
  induction qs with
  | nil => intro n stop _ run; exact congrArg _ run
  | cons p qs ih =>
    intro n stop all ⟨at_,run⟩
    obtain ⟨base,here,even⟩ := all p List.mem_cons_self
    have address : (atId (g.layout a t) p.block.id).address = o.addr.val + (g.place p.block.id).2 := by
      rw [base]; unfold Plan.base; rw [here,there]
    refine ⟨?_,?_⟩
    · rw [address,at_,shifted (by omega) even]
    · rw [address,Nat.add_assoc]
      exact ih _ _ (fun q m => all q (List.mem_cons_of_mem _ m)) run

/-- **The two names of a section serve the reference.** Stage 83 has to show that the section holds the inputs
in a row and nothing else (`Follows`), and `present` and `array` say what the names are. -/
theorem spans {a : Addresses} {g : Plan} {t : Target} {j : Job} {k : Nat}
    {o : bald_output_apply_types.bald_layout_merge_types.OutputSection} (there : a.outputs[k]? = some o)
    {x : SectionBounds.Binding} {qs : List Part}
    (inputs : let ps := j.parts.filter fun p => x.edge.ids.contains p.block.id
      qs.Perm ps ∨ qs.Perm (Named.leading ps))
    (all : ∀ p ∈ qs, atId (g.layout a t) p.block.id = g.base a p ∧ (g.place p.block.id).1 = k ∧ o.addr.val % max 1 p.alignment = 0)
    (row : Follows g 0 qs o.size.val) (value : x.target.value = if x.edge.stop then o.addr.val + o.size.val else o.addr.val)
    (bases : x.target.bases = x.edge.ids.map fun id => (id,(atId (g.layout a t) id).address)) :
    Named.Spans j (g.layout a t) x :=
  ⟨qs,o.addr.val,o.addr.val + o.size.val,inputs,fun p m => (all p m).2.2,packed there qs 0 _ all row,value,bases⟩

#print axioms present
#print axioms absent
#print axioms array
#print axioms no_array
#print axioms packed
#print axioms spans
end NamedBounds
