import IncrementalElfLeadsBytes
import SectionTargets

/-! Direct calls in one section. Thread the returned slice from one
relocation to the next. A later store must start after the entire earlier
field. Repeating a symbol is fine, overlapping its fields is not. -/
open Aeneas Aeneas.Std Result
namespace IncrementalElfLeads
abbrev Rel := SectionTargets.Rela
abbrev Data := Slice Std.U8

def octets (buf : Data) : List Nat := buf.val.map UScalar.val

def Effect (base : Std.U64) (i : Nat) (body : Std.U64) (src dst : Data) : Prop :=
  i + 4 ≤ (octets src).length ∧ LinkRepair.Mir.fitsSigned (delta base.val i body.val) = true ∧
  octets dst = (octets src).take i ++ encoded (delta base.val i body.val) ++ (octets src).drop (i + 4)

abbrev Step := Std.U64 → Rel → Std.U64 → Data → Data → Prop

def Exact (step : Step) : Prop :=
  ∀ {base rel body src dst}, step base rel body src dst → Effect base rel.offset.val body src dst

inductive Batch (step : Step) (base : Std.U64) (target : Rel → Std.U64) :
    List Rel → Data → Data → Prop where
  | nil {buf} : Batch step base target [] buf buf
  | cons {rel rest src mid dst}
      (run : step base rel (target rel) src mid)
      (apart : ∀ later ∈ rest, rel.offset.val + 4 ≤ later.offset.val)
      (tail : Batch step base target rest mid dst) :
      Batch step base target (rel :: rest) src dst

variable {step : Step} {base : Std.U64} {target : Rel → Std.U64} {rels : List Rel} {src dst : Data}

theorem frame (spec : Exact step) (run : Batch step base target rels src dst)
    (i : Nat) (prior : ∀ r ∈ rels, i + 4 ≤ r.offset.val) :
    field (octets dst) i = field (octets src) i := by
  induction run with
  | nil => rfl
  | @cons rel rest src mid dst write _ _ ih =>
    obtain ⟨room,_,bytes⟩ := spec write
    rw [ih (fun r hr => prior r (List.mem_cons_of_mem _ hr)),bytes]
    exact earlier _ room (prior rel List.mem_cons_self) _

theorem each_call (spec : Exact step) (run : Batch step base target rels src dst) :
    ∀ r ∈ rels, destination base.val r.offset.val (octets dst) = some (target r).val := by
  induction run with
  | nil => simp
  | @cons rel rest src mid dst write apart tail ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | later
    · obtain ⟨room,fits,bytes⟩ := spec write
      apply read_call (target _).bv.isLt fits
      rw [frame spec tail _ apart,bytes]
      exact stored _ room _
    · exact ih r later

#print axioms read_call
#print axioms frame
#print axioms each_call
end IncrementalElfLeads
