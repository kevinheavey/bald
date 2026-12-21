import LinkDeltaStatic
import LinkReferenceSpec

/-! Retain space for contributions between links. Old slots are hints:
the original current job decides input selection, addresses and bytes
to check. No input definitions, labels or bytes come from the hints. -/
namespace LinkRetained
open LinkObjects LinkPlan LinkReference

structure Room where
  id : Nat
  name : List Nat
  flags : Nat
  align : Nat
  zero : Bool
  capacity : Nat
  base : Base

structure Memo where
  rows : Cache := []
  rooms : List Room := []
  placement : Layout := []
  reserved : Bool := false

abbrev State := LinkDelta.State Memo

def Room.fits (r : Room) (p : Part) : Bool :=
  r.id == p.block.id && r.name == p.name && r.flags == p.flags &&
  r.align == p.alignment && r.zero == p.zeroFill && p.size ≤ r.capacity &&
  r.capacity ≤ p.size + 63

def previous (m : Memo) (p : Part) : Option Room := m.rooms.find? (·.fits p)

def remember (l : Layout) (p : Part) : Room :=
  ⟨p.block.id,p.name,p.flags,p.alignment,p.zeroFill,p.size,atId l p.block.id⟩

/-- Keep exact old coordinates when reusing a reservation. A section
which outgrows its room moves behind surviving contributions. -/
def Pinned (m : Memo) (j : Job) (l : Layout) :=
  ∀ p ∈ j.parts, ∀ r ∈ previous m p, atId l p.block.id = r.base

instance (m j l) : Decidable (Pinned m j l) := by
  unfold Pinned
  infer_instance

private def rank (m : Memo) (p : Part) :=
  m.rooms.findIdx (·.fits p)

/-- Leave a retired slot as padding to preserve the next survivor.
Only the distance within one output section is useful. Never let an
untrusted old address cause an unbounded allocation. -/
private def extend (m : Memo) (ps : List Part) (p : Part) (r : Room) :=
  let next := ps.findSome? fun q => do
    guard (Packing.joins p q)
    let t ← previous m q
    guard (r.base.address < t.base.address)
    return t.base.address - r.base.address
  match next with
  | some n => if r.capacity ≤ n ∧ n ≤ p.size+63 then n else r.capacity
  | none => r.capacity

def reserve (m : Memo) (ps : List Part) (p : Part) : Part :=
  let size := if p.block.unwind || p.size == 0 then p.size else match previous m p with
    | none => (p.size+31)/32*32
    | some r => extend m ps p r
  { p with size }

/-- Do not add space inside tables or records, or reorder a script.
The planner targets ordinary code, data and BSS with no merge semantics. -/
def ordinary (j : Job) :=
  j.options.script.isNone && (j.parts.filter (·.block.unwind)).length ≤ 1 && j.parts.all fun p =>
    if p.block.unwind then p.flags == 2 else
    let flags := p.flags - (p.flags &&& 0x200)  -- COMDAT selection is already complete.
    p.stride == 0 && (flags == 2 || flags == 3 || flags == 6) &&
    [".text",".rodata",".data",".bss"].any fun group =>
      let xs := group.toUTF8.data.toList.map UInt8.toNat
      p.name == xs || (xs ++ [46]).isPrefixOf p.name

/-- Keep the order of old rooms. For new contributions with the same
rank, put the most populated output section last, leaving room for it
to grow without shifting the smaller groups in the same segment. -/
def order (m : Memo) (j : Job) : List Part :=
  let ps := j.parts.map fun p =>
    (rank m p * (j.parts.length+1) + j.parts.countP (Packing.joins p),p)
  (ps.mergeSort fun a b => a.1 ≤ b.1).map Prod.snd

theorem permutation (m : Memo) (j : Job) : (order m j).Perm j.parts := by
  unfold order
  refine (List.Perm.map Prod.snd (List.mergeSort_perm ..)).trans ?_
  simp [List.map_map,Function.comp_def]

def propose (m : Memo) (j : Job) : Job :=
  let sorted := order m j
  { j with parts := sorted.map (reserve m sorted) }

/-- Only preflight the canonical image. The alternative path never
allocates, serializes or compares a second output. -/
def possible (j : Job) :=
  let l := layout j
  let d := directory j
  let fs := plan j.source l (oracle j.source.input)
  decide (d.Protected fs) && Cell.ready d.size 0 d.cells &&
    LinkResolve.valid j.source.input && covered j.source l && decide (LinkLayout.Allowed d.size fs)

theorem possible_iff (j : Job) : possible j = true ↔ ∃ b, build j = some b := by
  rw [build_iff]
  simp only [possible,Buildable,Feasible,Bool.and_eq_true,decide_eq_true_eq,Cell.ready_iff,
    LinkResolve.valid_exact,and_assoc]

variable {m : Memo} {p : Part} {r : Room}

private theorem bounded (m : Memo) (ps : List Part) (p : Part) (r : Room) :
    r.capacity ≤ extend m ps p r ∧ extend m ps p r ≤ max r.capacity (p.size+63) := by
  dsimp only [extend]
  split
  · split <;> omega
  · omega

theorem capacity (m : Memo) (ps : List Part) (p : Part) :
    p.size ≤ (reserve m ps p).size ∧ (reserve m ps p).size ≤ p.size+63 := by
  by_cases fixed : (p.block.unwind || p.size == 0) = true
  · simp [reserve,fixed]
  simp only [reserve,ite_eq_right fixed]
  split
  · have split := Nat.mod_add_div (p.size+31) 32
    have small := Nat.mod_lt (p.size+31) (by decide : 0 < 32)
    rw [Nat.mul_comm 32] at split
    change p.size ≤ (p.size+31)/32*32 ∧ (p.size+31)/32*32 ≤ p.size+63
    omega
  · rename_i t h
    have f := List.find?_some (show m.rooms.find? (·.fits p) = _ from h)
    simp only [Room.fits,Bool.and_eq_true,decide_eq_true_eq] at f
    obtain ⟨lo,hi⟩ := bounded m ps p t
    have bound := f.2
    exact ⟨Nat.le_trans f.1.2 lo, Nat.le_trans hi (by omega)⟩

theorem frame_size (m : Memo) (ps : List Part) (frame : p.block.unwind) :
    reserve m ps p = p := by simp [reserve,frame]

theorem empty_size (m : Memo) (ps : List Part) (empty : p.size = 0) :
    reserve m ps p = p := by
  have fixed : (p.block.unwind || p.size == 0) = true := by simp [empty]
  simp only [reserve,ite_eq_left fixed]

theorem retains (ps : List Part) (mem : previous m p = some r)
    (plain : ¬p.block.unwind) (nonempty : p.size ≠ 0) :
    r.capacity ≤ (reserve m ps p).size := by
  have changed : ¬(p.block.unwind || p.size == 0) = true := by simp [plain,nonempty]
  simp only [reserve,ite_eq_right changed,mem]
  exact (bounded m ps p r).1

end LinkRetained
