import DriverIpltRela

/-! Cursor projection of the active write_iplt path on a 64-bit host.
DriverRelaCursorMir checks the production MIR. Inputs are the selected
section offset, PLT population, optional plan count and IGOT base. The
resolver list and the serialization of each request come from DriverIpltRela. -/
namespace DriverRelaCursor
open DriverIpltRela Relr Relr.Dynamic

inductive Mode where
  | checked
  | wrapping

def narrow : Mode → Nat → Option Nat
  | .checked, n => if n < 2^64 then some n else none
  | .wrapping, n => some (n % 2^64)

private theorem fits (m : Mode) {n : Nat} (h : n < 2^64) : narrow m n = some n := by
  cases m <;> simp [narrow,h,Nat.mod_eq_of_lt h]

/-- map_or(0, |plan| plan.count), the count sum, stride product,
FileOffset addition and get() as usize. -/
def initial (m : Mode) (l : Layout) : Option Nat := do
  let desc := match l.tlsdesc with | none => 0 | some count => count
  let count ← narrow m (l.pltSymbols % 2^64 + desc)
  let span ← narrow m (count * 24)
  let pos ← narrow m (l.offset + span)
  return pos % 2^64

/-- One bound on the allocated table covers all intermediate operations. -/
def extent (l : Layout) (n : Nat) :=
  l.offset + 24 * (l.pltSymbols + l.tlsdesc.getD 0 + n)

theorem start (m : Mode) (l : Layout) (n : Nat) (bound : extent l n < 2^64) :
    initial m l = some l.start := by
  unfold extent at bound
  have h : l.pltSymbols < 2^64 := by omega
  have a : l.pltSymbols + l.tlsdesc.getD 0 < 2^64 := by omega
  have b : (l.pltSymbols + l.tlsdesc.getD 0)*24 < 2^64 := by omega
  have c : l.offset + (l.pltSymbols + l.tlsdesc.getD 0)*24 < 2^64 := by omega
  have eq : (match l.tlsdesc with | none => 0 | some count => count) = l.tlsdesc.getD 0 :=
    by cases l.tlsdesc <;> rfl
  simp [initial,eq,Nat.mod_eq_of_lt h,fits m a,fits m b,fits m c,
    Nat.mod_eq_of_lt c,Layout.start]

/-- The slice end and the subsequent update through &mut offset
are separate operations. A failed range check stops the projection. -/
def putLoop (m : Mode) (size p : Nat) : List Emit.Request → Option (List Writer.Copy × Nat)
  | [] => some ([],p)
  | x :: xs => do
    let stop ← narrow m (p+24)
    guard (p ≤ stop && stop ≤ size)
    let next ← narrow m (p+24)
    let (rest,last) ← putLoop m size next xs
    return (⟨p,stop,serialize 8 false (Emit.Mir.fields x)⟩ :: rest,last)

theorem copies (m : Mode) (size p : Nat) (xs : List Emit.Request)
    (room : p + 24*xs.length ≤ size) (host : size < 2^64) :
    putLoop m size p xs = some (Emit.Mir.stores p xs,p + 24*xs.length) := by
  induction xs generalizing p with
  | nil => simp [putLoop,Emit.Mir.stores]
  | cons x xs ih =>
    rw [List.length_cons] at room
    have h : p+24 ≤ size := by omega
    have assoc : p+24+24*xs.length = p+24*(xs.length+1) := by omega
    simp [putLoop,fits m (Nat.lt_of_le_of_lt h host),h,ih (p+24) (by omega),
      Emit.Mir.stores,assoc,guard]

def run (m : Mode) (l : Layout) (size : Nat) (rs : List Nat) := do
  let p ← initial m l
  putLoop m size p (DriverIpltRela.requests l.igot rs)

private theorem atIndex (xs : List Emit.Request) (p i : Nat) (x : Emit.Request)
    (hit : xs[i]? = some x) :
    (Emit.Mir.stores p xs)[i]? =
      some ⟨p+24*i,p+24*(i+1),serialize 8 false (Emit.Mir.fields x)⟩ := by
  induction xs generalizing p i with
  | nil => simp at hit
  | cons y ys ih =>
    cases i with
    | zero => simp at hit; subst y; simp [Emit.Mir.stores]
    | succ i =>
      simp only [List.getElem?_cons_succ] at hit
      rw [Emit.Mir.stores,List.getElem?_cons_succ,ih _ _ hit]
      congr 2 <;> omega

theorem offsets (m : Mode) (l : Layout) (size : Nat) (rs : List Nat)
    (room : extent l rs.length ≤ size) (host : size < 2^64) :
    ∃ ops : List Writer.Copy, run m l size rs = some (ops,extent l rs.length) ∧
      Writer.stores ops = writes l rs ∧
      ∀ (i r : Nat), rs[i]? = some r →
        ops[i]? = some (Writer.Copy.mk (l.start+24*i) (l.start+24*(i+1))
          (serialize 8 false (Emit.Mir.fields (.iplt l.igot i r)))) := by
  have endEq : l.start + 24*(DriverIpltRela.requests l.igot rs).length = extent l rs.length := by
    simp [DriverIpltRela.requests,Layout.start,extent]
    omega
  refine ⟨Emit.Mir.stores l.start (DriverIpltRela.requests l.igot rs),?_,rfl,?_⟩
  · rw [run,start m l rs.length (Nat.lt_of_le_of_lt room host)]
    exact (copies m size l.start _ (endEq ▸ room) host).trans (by rw [endEq])
  · intro i r hit
    apply atIndex
    simp [DriverIpltRela.requests,List.indexed,List.getElem?_indexedFrom,hit]

#print axioms start
#print axioms copies
#print axioms offsets
end DriverRelaCursor
