import LinkHistoryAgreement
import LinkReferenceSpec

/-! An additional check for histories where every live input section
survives as a contiguous contribution, including CFI. The active FDE
can move past retired slots even when the caller did not change. -/
namespace LinkHistoryNative.Sections
open LinkObjects LinkReference LinkPlan LinkLayout Relr.Elf

/-- Use the index as a placement hint. A folded CIE shared by several
FDEs cannot stand for separate copies of all the original sections.
The entire mapping and all bytes must still pass `verifyAt`. -/
def locate (j : Job) (objects : List ByteArray) (b : ByteArray) (compact : Bool) :
    ResultOf Layout := do
  let base ← placements { j with parts := j.parts.filter (!·.block.unwind) } b
  let t ← Unwind.output b compact
  placementsWith (fun _ p _ => do
    if !p.block.unwind then return (atId base p.block.id).address
    let i := p.block.id / LinkIndex.stride
    let some obj := objects[i]? | throw "missing frame input"
    let some (id,size) ← Unwind.input i obj | throw "missing input CFI"
    let span : Unwind.Span := ⟨(atId base id).address,size⟩
    let [row] := t.index.filter (·.span == span) | throw "no unique live FDE"
    return row.fde - 24) j b

def audit (j : Job) (objects : List ByteArray) (b : ByteArray) (compact : Bool) :
    ResultOf Layout := do
  let l ← locate j objects b compact
  if verifyAt j l b then return l
  else throw "live sections do not match the loaded image"

theorem audited {j objects b compact l} (h : audit j objects b compact = .ok l) :
    locate j objects b compact = .ok l ∧ Implements j l b := by
  obtain ⟨x,found,valid⟩ := bind_read h
  split at valid
  · cases valid
    exact ⟨found,(verifyAt_iff ..).mp (by assumption)⟩
  · cases valid

/-- The translated replacement loop consumes RELA offsets directly.
It does not implement the legacy callback-list reversal. -/
def originalOffsets (obj : ByteArray) :=
  match Objects.readInfoAs 8 1 obj with
  | .error _ => true
  | .ok f => f.sections.toList.all fun s => !LinkLegacy.reversed obj f s

def inspect (v : Invocation) (b : ByteArray) : ResultOf Nat := do
  let r ← LinkHistoryReference.request v
  let ms ← r.members
  let j ← prepare r
  need (decide ((LinkResolve.surviving j.source.input).length ≤ 2^64)) "symbol index overflow"
  need (decide (∀ input ∈ r.regular ++ ms, input.size + 8 ≤ 2^32-1)) "section buffer overflow"
  need ((r.regular ++ ms).all originalOffsets) "section history requires original RELA offsets"
  -- The translated replacement writer handles only word and doubleword rows.
  need (decide (∀ a ∈ sites j.source (oracle j.source.input), a.kind ≠ .literal → 4 ≤ a.kind.form.width))
    "section history requires 32- or 64-bit relocation fields"
  let ref ← Runtime.link r
  let _ ← audit j (r.regular ++ ms) b false
  let _ ← audit j (r.regular ++ ms) ref true
  return j.parts.length

structure Checked (r : Request) (b ref : ByteArray) where
  job : Job
  native : Layout
  fresh : Layout
  ready : prepare r = .ok job
  small : (LinkResolve.surviving job.source.input).length ≤ 2^64
  fits : ∀ ms, r.members = .ok ms → ∀ input ∈ r.regular ++ ms, input.size + 8 ≤ 2^32-1
  offsets : ∀ ms, r.members = .ok ms → ∀ b ∈ r.regular ++ ms, ∀ f,
    Objects.readInfoAs 8 1 b = .ok f → ∀ s ∈ f.sections.toList, LinkLegacy.reversed b f s = false
  widths : ∀ a ∈ sites job.source (oracle job.source.input), a.kind ≠ .literal → 4 ≤ a.kind.form.width
  loaded : Implements job native b
  linked : Implements job fresh ref

variable {last v r record k p notes cache side file}

set_option maxHeartbeats 600000 in
theorem checked (c : Publication last v r record k p notes cache side file)
    {n} (ok : inspect v file = .ok n) :
    ∃ x : Checked c.request file c.fresh, x.job.parts.length = n := by
  obtain ⟨a,read,rest⟩ := bind_read ok
  obtain ⟨ms,members,rest⟩ := bind_read rest
  obtain ⟨j,ready,rest⟩ := bind_read rest
  obtain ⟨_,small,rest⟩ := bind_read rest
  obtain ⟨_,fits,rest⟩ := bind_read rest
  obtain ⟨_,offsets,rest⟩ := bind_read rest
  obtain ⟨_,widths,rest⟩ := bind_read rest
  obtain ⟨ref,built,rest⟩ := bind_read rest
  obtain ⟨l,one,rest⟩ := bind_read rest
  obtain ⟨u,two,done⟩ := bind_read rest
  have req : a = c.request := Except.ok.inj (read.symm.trans c.readRequest)
  subst a
  have fresh : ref = c.fresh := Except.ok.inj (built.symm.trans c.linked)
  subst ref
  cases done
  refine ⟨⟨j,l,u,ready,of_decide_eq_true (LinkObjects.checked small),?_,?_,
    of_decide_eq_true (LinkObjects.checked widths),(audited one).2,(audited two).2⟩,rfl⟩
  · intro xs hx
    rw [Except.ok.inj (hx.symm.trans members)]
    exact of_decide_eq_true (LinkObjects.checked fits)
  intro xs hx
  rw [Except.ok.inj (hx.symm.trans members)]
  intro obj mem f read s atRow
  have test := List.all_eq_true.mp (LinkObjects.checked offsets) obj mem
  simp only [originalOffsets,read] at test
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp test s atRow

def count (s : Sample) : ResultOf Nat :=
  match s.outcome with
  | .published _ _ _ _ b => inspect s.invocation b
  | .rejected .. => return 0

def replay : Option ByteArray → List Sample → ResultOf (Option ByteArray)
  | prev, [] => .ok prev
  | prev, s :: ss => do
    let _ ← verify prev s
    let _ ← count s
    replay (advance prev s) ss

theorem at_edit {initial final : Option ByteArray} {pre post : List Sample} {s : Sample}
    (ok : replay initial (pre ++ s :: post) = .ok final) :
    ∃ k n, Compared (pre.foldl advance initial) s k ∧ count s = .ok n := by
  induction pre generalizing initial with
  | nil =>
    rw [List.nil_append,replay] at ok
    obtain ⟨choice,_,rest⟩ := bind_read ok
    obtain ⟨n,passed,_⟩ := bind_read rest
    exact ⟨choice.val,n,choice.property.compared,passed⟩
  | cons a pre ih =>
    rw [List.cons_append,replay] at ok
    obtain ⟨_,_,rest⟩ := bind_read ok
    obtain ⟨_,_,tail⟩ := bind_read rest
    exact ih tail

theorem every_publication {initial final : Option ByteArray} {pre post : List Sample}
    (ok : replay initial (pre ++ ⟨v,r,record,.published p notes cache side file⟩ :: post) =
      .ok final) :
    ∃ k, ∃ c : Publication (pre.foldl advance initial) v r record k p notes cache side file,
      Nonempty (Checked c.request file c.fresh) := by
  obtain ⟨k,_,⟨c⟩,pass⟩ := at_edit ok
  obtain ⟨x,_⟩ := checked c pass
  exact ⟨k,c,⟨x⟩⟩

end LinkHistoryNative.Sections
