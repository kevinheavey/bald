import HistoryBounds
import Operands

/-! The cursor is an exclusive file position. Check each complete
field before committing the next boundary, with no wrapped endpoints. -/
open Aeneas Aeneas.Std Result operands
namespace Evidence.Field

def Local (cursor offset width len : Nat) : Option (Span × Span) → Prop
  | none => ¬(cursor ≤ offset ∧ offset + width ≤ len)
  | some (gap, field) => cursor ≤ offset ∧ offset + width ≤ len ∧
      interval cursor offset gap ∧ interval offset (offset + width) field

theorem span (cursor : Std.Usize) (offset : Std.U64) (width len : Std.Usize) :
    fields.spans cursor offset width len ⦃ result =>
      Local cursor.val offset.val width.val len.val result ⦄ := by
  have h : len.val ≤ Std.Usize.max := by scalar_tac
  unfold fields.spans
  rcases convert offset with ⟨hc,large⟩|⟨i,hc,hi,_⟩
  · simp [hc,core.option.Try.branch,core.option.FromResidual.from_residual,Local]
    omega
  have add := Std.Usize.checked_add_bv_spec i width
  cases ha : Std.Usize.checked_add i width with
  | none =>
    rw [ha] at add
    simp [hc, ha, lift, core.option.Try.branch, core.option.FromResidual.from_residual,Local]
    omega
  | some j =>
    rw [ha] at add
    have hj : j.val = offset.val + width.val := by rw [add.2.1,hi]
    simp [hc,ha,lift,core.option.Try.branch,core.bool.Bool.then_some]
    split_ifs <;> simp [Local, interval,hj] <;> try omega
    split_ifs <;> simp [hi,hj] <;> omega

abbrev Row := Std.U64 × Std.Usize
abbrev Parts := List (Span × Span) × Span

/-- The caller hands the end of each field to the next call. The
unrelocated suffix starts at the final cursor. -/
def scan (len : Std.Usize) (cursor : Std.Usize) : List Row → Result (Option Parts)
  | [] => ok (some ([],⟨cursor,len⟩))
  | (offset,width) :: tail => do
    let next ← fields.spans cursor offset width len
    match next with
    | none => ok none
    | some (gap,field) =>
      let parts ← scan len field.end tail
      ok (parts.map (fun (ps,s) => ((gap,field)::ps,s)))

def Ordered (len cursor : Nat) : List Row → Prop
  | [] => True
  | (o,w) :: tail =>
    cursor ≤ o.val ∧ o.val + w.val ≤ len ∧ Ordered len (o.val + w.val) tail

def Boundaries (len cursor : Nat) : List Row → Parts → Prop
  | [], ([],suffix) => interval cursor len suffix
  | (o,w)::tail, ((gap,field)::more,suffix) =>
    interval cursor o.val gap ∧ interval o.val (o.val + w.val) field ∧
      Boundaries len (o.val + w.val) tail (more,suffix)
  | _, _ => False

def visits (i : Nat) (r : Span) := if r.start.val ≤ i ∧ i < r.end.val then 1 else 0

def count (i : Nat) : Parts → Nat
  | ([],suffix) => visits i suffix
  | ((gap,field)::more,suffix) => visits i gap + visits i field + count i (more,suffix)
termination_by p => p.1.length
decreasing_by simp

def Partition (len cursor : Nat) (rows : List Row) : Option Parts → Prop
  | none => ¬ Ordered len cursor rows
  | some parts => Ordered len cursor rows ∧ Boundaries len cursor rows parts ∧
      ∀ i : Nat, count i parts = if cursor ≤ i ∧ i < len then 1 else 0

/-- X136, strengthened to arbitrary numbers and widths of fields.
Every byte belongs to exactly one unchanged interval or one relocation.
A refused scan means the sequence is out of order or out of bounds. -/
theorem partition (len cursor : Std.Usize) (rows : List Row) :
    scan len cursor rows ⦃ result => Partition len.val cursor.val rows result ⦄ := by
  induction rows generalizing cursor with
  | nil => simp [scan,Partition,Ordered,Boundaries,interval,count,visits]
  | cons head tail ih =>
    rcases head with ⟨o,w⟩
    rw [scan]
    apply WP.spec_bind (span cursor o w len)
    rintro (_ | ⟨gap,field⟩) h
    · simp [Partition,Ordered]
      simp only [Local] at h
      tauto
    obtain ⟨lo,hi,hg,hf⟩ := h
    dsimp only
    apply WP.spec_bind (ih field.end)
    rintro (_ | ⟨ps,last⟩) h
    · simp [Partition, Ordered,lo,hi]
      simpa [Partition,hf.2.1] using h
    simp only [WP.spec_ok,Option.map]
    obtain ⟨ord,exactly,covered⟩ := h
    rw [hf.2.1] at ord exactly covered
    refine ⟨⟨lo,hi,ord⟩,⟨hg,hf,exactly⟩,?_⟩
    intro i
    simp only [count, covered, visits, hg.1,hg.2.1,hf.1,hf.2.1]
    split_ifs <;> omega

/-- The original two-field test is independent of the host word
size. The length bound on the second field also bounds the first. -/
theorem twoFields (len : Std.Usize) (a b : Std.U64) (x y : Std.Usize) :
    scan len 0#usize [(a,x),(b,y)] ⦃ result =>
      (result.isSome ↔ a.val + x.val ≤ b.val ∧ b.val + y.val ≤ len.val) ∧
      ∀ parts, result = some parts →
        Boundaries len.val 0 [(a,x),(b,y)] parts ∧
        ∀ i : Nat, count i parts = if i < len.val then 1 else 0 ⦄ := by
  apply WP.spec_mono (partition len 0#usize [(a,x),(b,y)])
  rintro (_|p) h
  · simp [Partition,Ordered] at h
    simp
    omega
  obtain ⟨order,bounds,cover⟩ := h
  simp [Ordered] at order
  simp [cover,order]
  exact bounds

#print axioms span
#print axioms partition
#print axioms twoFields
end Evidence.Field
