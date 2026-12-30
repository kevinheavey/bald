import SymbolRuns
import SymbolValues

/-! Four records in chunks of two positions, listed as 3, 1, 0, 2. Record 1 was skipped, and 0 and 3 are local. Also the value of an absolute symbol. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_symbols SymbolRuns
namespace SymbolRunsExample

def table : SymbolChunks Nat Unit :=
  ⟨.from [some 0,none,some 2,some 3] (by simp; scalar_tac),.from [3#usize,1#usize,0#usize,2#usize] (by simp; scalar_tac),()⟩
def loc (n : Nat) : Bool := n == 0 || n == 3
def told : core.ops.function.Fn Unit Nat Bool :=
  { FnMutInst := { FnOnceInst := ⟨fun _ n => ok (loc n)⟩, call_mut := fun _ n => ok (loc n,()) }, call := fun _ n => ok (loc n) }
def copies : core.marker.Copy Nat := { cloneInst := { clone := ok, clone_from := fun _ x => ok x } }

theorem reads : Reads told table loc where
  listed := by
    rw [show table.order.val = _ from Slice.from_val _ _,show table.records.val = _ from Slice.from_val _ _]
    decide +kernel
  tells _ := rfl

theorem rows_ : rows table = [some 3,none,some 0,some 2] := by
  unfold rows
  rw [show table.order.val = _ from Slice.from_val _ _,show table.records.val = _ from Slice.from_val _ _]
  decide +kernel

theorem counted (n : Std.Usize) (one : n.val = 1) : SymbolChunks.count 2#usize copies told table n = ok (2#usize,1#usize) := by
  obtain ⟨a,b,run,a_,b_⟩ := count_exact (N := 2#usize) (copies := copies) table reads n (by rw [one]; scalar_tac) (by rw [one]; simp; scalar_tac)
  rw [one] at a_ b_
  unfold chunk at a_ b_
  rw [rows_] at a_ b_
  rw [run,(UScalar.eq_of_val_eq a_ : a = 2#usize),(UScalar.eq_of_val_eq b_ : b = 1#usize)]

def counts : Slice (Std.Usize × Std.Usize) := .from [(1#usize,1#usize),(2#usize,1#usize)] (by simp; scalar_tac)
theorem counts_ : counts.val = [(1#usize,1#usize),(2#usize,1#usize)] := Slice.from_val _ _

/-- **Where the groups start**: the two local records, then the other one. -/
theorem starts : ∃ out, symbol_starts counts = ok out ∧ out.val.map UScalar.val = [0,1,2,2,3] := by
  obtain ⟨out,run,is⟩ := starts_exact counts (by rw [counts_]; decide +kernel) (by rw [counts_]; simp; scalar_tac) (by rw [counts_]; simp; scalar_tac)
  exact ⟨out,run,is.trans (by rw [counts_]; decide +kernel)⟩

/-- **The last group**: the record of the second chunk that isn't local. -/
theorem last : ∃ run start stop, Run.of 3#usize counts = ok run ∧ SymbolChunks.positions 2#usize copies told table run.chunk = ok ⟨start,stop⟩ ∧ run.local = false ∧
    takes copies told table stop run.whole run.local run.size.val start = ok [2] := by
  obtain ⟨run,start,stop,h1,h2,h3,h4⟩ := taken_in_order (N := 2#usize) (copies := copies) table reads counts 1 (by rw [counts_]; decide) false 3#usize (by rw [counts_]; rfl)
    (fun n one => (counted n one).trans (by simp [counts_])) (by scalar_tac) (by simp; scalar_tac)
  refine ⟨run,start,stop,h1,h2,h3,h4.trans ?_⟩
  unfold chunk
  rw [rows_]; rfl

macro "blank" : tactic => `(tactic| repeat' first
  | exact () | exact false | exact 0#u64 | exact 0#u32 | exact 0#u16 | exact 0#u8 | exact 0#usize | exact none | exact alloc.vec.Vec.new _ | exact Slice.new _ | constructor!)

set_option linter.unusedTactic false in
/-- Nothing here reads a foreign type. -/
instance : Foreign Unit := by
  constructor
  all_goals intros
  all_goals exact Unit

set_option linter.unusedTactic false in
/-- An absolute symbol calls none of these. -/
instance : ForeignCalls Unit := by
  constructor
  all_goals intros
  all_goals exact fail .panic

noncomputable def object : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Unit) :=
  { (by blank : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Unit)) with
    symbols := .from [(by blank : SymbolValues.Sym),{ (by blank : SymbolValues.Sym) with st_shndx := 0xfff1#u16, st_value := 0x1234#u64 }] (by simp; scalar_tac) }

/-- **An absolute symbol has its value**, whichever sections there are. -/
theorem absolute_value (placed outs merge del) : section_sym_value (σ := Unit) object ⟨0#u32,1#u32⟩ placed outs merge del = ok (.Ok 0x1234#u64) :=
  SymbolValues.absolute object ⟨0#u32,1#u32⟩ placed outs merge del (by rw [show object.symbols.val = _ from Slice.from_val _ _]; rfl) rfl

#print axioms starts
#print axioms last
#print axioms absolute_value
end SymbolRunsExample
