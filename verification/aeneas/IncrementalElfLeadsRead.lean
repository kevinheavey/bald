import IncrementalElfLeadsBatch
import IncrementalElfLeadsLayout
import IncrementalElfNamesReferences

/-! Read the final section for every occurrence of a file-local symbol.
The field reader uses neither the winner nor the writer's target. -/
open Aeneas Aeneas.Std Result IncrementalElfNames
namespace IncrementalElfLeads

structure Calls where
  site : Site
  strings : Strings
  section_ : Section
  base : Std.U64
  bytes : Data

def Calls.key (c : Calls) (r : Rel) : Spelling :=
  c.strings c.site.1 (UScalar.cast .Usize r.sym)

def Calls.named (c : Calls) (n : Spelling) :=
  c.section_.relas.val.filter fun r => decide (c.key r = n)

def observe (l : Layout) (c : Calls) (n : Spelling) : List (Option Meaning) :=
  (c.named n).map fun r => (destination c.base.val r.offset.val (octets c.bytes)).bind (follow l)

/-- ChangedNames has one result per spelling. The agreement theorem
below justifies using the first occurrence for this projection. -/
def leads (l : Layout) (c : Calls) (n : Spelling) := (observe l c n).head?.join

def Fixed (step : Step) (c : Calls) (target : Spelling → Std.U64) : Prop :=
  ∃ start, Batch step c.base (fun rel => target (c.key rel)) c.section_.relas.val start c.bytes

theorem agreement {step : Step} (spec : Exact step) {c : Calls} {n : Spelling}
    {l : Layout} {target : Spelling → Std.U64} {r : Row}
    (run : Fixed step c target) (body : Body l r) (entry : Entry l (target n) r) :
    observe l c n = List.replicate (c.named n).length (some r.place) := by
  obtain ⟨start,writes⟩ := run
  have all := each_call spec writes
  unfold observe
  rw [← List.map_const']
  apply List.map_congr_left
  intro rel mem
  obtain ⟨here,equal⟩ := List.mem_filter.mp mem
  have key : c.key rel = n := of_decide_eq_true equal
  have read := all rel here
  rw [key] at read
  rw [read]
  exact arrives body entry

theorem read_back {step : Step} (spec : Exact step) {c : Calls} {n : Spelling}
    {l : Layout} {target : Spelling → Std.U64} {r : Row}
    (run : Fixed step c target) (ref : Refers c.strings c.site c.section_ n)
    (body : Body l r) (entry : Entry l (target n) r) :
    leads l c n = some r.place := by
  obtain ⟨_,rel,mem,_,_,_,key⟩ := ref
  have inside : rel ∈ c.named n := List.mem_filter.mpr ⟨mem,decide_eq_true key⟩
  rw [leads,agreement spec run body entry]
  cases h : (c.named n).length with
  | zero => simp [List.length_eq_zero_iff.mp h] at inside
  | succ k => simp [List.replicate_succ]

#print axioms agreement
#print axioms read_back
end IncrementalElfLeads
