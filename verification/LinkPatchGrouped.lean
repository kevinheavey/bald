import LinkPatchMixedProofs

/-! The captured plan is a flat stream of raw copies. Retain an
independent header per Rust operation so that identical bytes cannot
hide a switch of mode, a different reservation or regrouping of runs.
Enumeration may vary, but the runs within a group keep their order. -/
namespace LinkPatch.Grouped
open Relr Relr.Elf Relr.Store Partition

structure Header where
  selective : Bool
  base : Nat
  last : Nat
  count : Nat
  deriving DecidableEq, Repr

structure Packet where
  header : Header
  copies : List Copy

def raw (w : Write) : Copy := ⟨w.offset,w.bytes,[]⟩

def pack (op : Mixed.Operation) : Packet :=
  let cs := match op.gaps with
    | none => [op.copy]
    | some ws => ws.map raw
  ⟨⟨op.gaps.isSome,op.copy.base,finish op.copy,cs.length⟩,cs⟩

def dirty (p : Packet) :=
  let full := (p.header.base,p.header.last)
  let ranges := if p.header.selective then p.copies.map (fun c => (c.base,finish c)) else []
  ranges ++ [full,full]

theorem recorded (op : Mixed.Operation) :
    dirty (pack op) = op.dirty := by
  cases h : op.gaps <;> simp [dirty,pack,Mixed.Operation.dirty,h,raw,finish,Function.comp_def]

def assemble : List Header → List Copy → Option (List Packet)
  | [],cs => if cs.isEmpty then some [] else none
  | h::hs,cs => do
    guard (h.count ≤ cs.length)
    let tail ← assemble hs (cs.drop h.count)
    return ⟨h,cs.take h.count⟩ :: tail

theorem joined {hs cs ps} (ok : assemble hs cs = some ps) :
    ps.map Packet.header = hs ∧ ps.flatMap Packet.copies = cs := by
  induction hs generalizing cs ps with
  | nil =>
    cases cs <;> simp [assemble] at ok
    subst ps
    exact ⟨rfl,rfl⟩
  | cons h hs ih =>
    simp only [assemble,guard] at ok
    split at ok
    · cases k : assemble hs (cs.drop h.count) with
      | none => simp [k] at ok
      | some tail =>
        simp [k] at ok
        subst ps
        obtain ⟨a,b⟩ := ih k
        simp [a,b]
    · contradiction

def ordered (ps : List Packet) := ps.mergeSort fun x y => x.header.base ≤ y.header.base

private def key (p : Packet) := (p.header,p.copies.map fun c =>
  (c.base,c.input,c.windows.map fun r => (r.start,r.stop)))

private def recover (d : Header × List (Nat × List Nat × List (Nat × Nat))) : Packet :=
  ⟨d.1,d.2.map fun c => ⟨c.1,c.2.1,c.2.2.map (fun r => ⟨r.1,r.2⟩)⟩⟩

def same (ps qs : List Packet) := (ordered ps).map key == (ordered qs).map key

theorem permutation {ps qs} (ok : same ps qs) : ps.Perm qs := by
  have eq := congrArg (List.map recover) (eq_of_beq ok)
  have round : recover ∘ key = id := by
    funext p
    simp [recover,key,List.map_map,Function.comp_def]
  simp only [List.map_map,round,List.map_id] at eq
  have left : (ordered ps).Perm ps := List.mergeSort_perm ..
  have right : (ordered qs).Perm qs := List.mergeSort_perm ..
  rw [eq] at left
  exact left.symm.trans right

theorem lift {ps qs : List Packet} {ops : List Mixed.Operation}
    (perm : ps.Perm qs) (eq : qs = ops.map pack) :
    ∃ xs : List Mixed.Operation, xs.Perm ops ∧ ps = xs.map pack := by
  induction perm generalizing ops with
  | nil =>
    cases ops with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons => contradiction
  | cons p _ ih =>
    cases ops with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨rfl,tail⟩ := List.cons.inj eq
      obtain ⟨ys,h,e⟩ := ih tail
      exact ⟨x::ys,h.cons _,by rw [e]; rfl⟩
  | swap p q ps =>
    cases ops with
    | nil => contradiction
    | cons x xs =>
      cases xs with
      | nil => simp at eq
      | cons y ys =>
        simp only [List.map_cons,List.cons.injEq] at eq
        obtain ⟨rfl,rfl,rfl⟩ := eq
        exact ⟨y::x::ys,.swap ..,rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨xs,first,e⟩ := ih₂ eq
    obtain ⟨ys,second,h⟩ := ih₁ e
    exact ⟨ys,second.trans first,h⟩

end LinkPatch.Grouped
