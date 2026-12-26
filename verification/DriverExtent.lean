import DriverExtentLayout
import DriverStages

/-! The size passed to map_output is also the size after all six groups
of stores. setIfInBounds silently drops bad writes, so size preservation
alone says nothing about whether a particular range fits. -/
namespace DriverExtent
open SystemLink.Stages LinkReference.Equivalence LinkRoutes

/-- The bytes between the loaded end and file_data_end (including debug
sections and gaps), and the tail from symtab_off through the last section
header. Both lengths are before narrowing to machine words. -/
structure ExtraBytes where
  unloaded : Nat
  tail : Nat

def base (i : LayoutImage) (e : ExtraBytes) := (i.finish + e.unloaded + 7) / 8 * 8

def extent (i : LayoutImage) (e : ExtraBytes) : Option Nat :=
  let n := base i e + e.tail
  if n < 2^64 then some n else none

/-- Every subrange, including an empty slice at the exclusive end. -/
def Fits (size off len : Nat) : Prop :=
  ∀ start count, start + count ≤ len → off + start + count ≤ size

theorem fits_iff {size off len : Nat} : Fits size off len ↔ off + len ≤ size := by
  constructor
  · intro h
    simpa using h 0 len (by simp)
  · intro h start count cut
    omega

structure Bounds (i : LayoutImage) (rooms : Array LayoutRoom) (e : ExtraBytes) (n : Nat) : Prop where
  exactSize : n = base i e + e.tail
  small : n < 2^64
  sorted : 64 + i.table.2 ≤ i.finish ∧ i.finish + e.unloaded ≤ base i e ∧ base i e ≤ n
  headers : Fits n 0 (64 + i.table.2)
  segments : ∀ h ∈ i.loads, 0 < h.1.filesz → Fits n h.1.offset h.1.filesz
  roomsFit : ∀ r p, (r,p) ∈ i.solid rooms → r.zero = false → p.offset + p.size ≤ i.finish
  filed : ∀ r p off len, (r,p) ∈ i.solid rooms → i.filed r p = some (off,len) → Fits n off len
  unloaded : Fits n i.finish e.unloaded
  tail : Fits n (base i e) e.tail

variable {i : LayoutImage} {rooms : Array LayoutRoom} {e : ExtraBytes}

theorem bounds {n : Nat} (ok : Checked i rooms) (size : extent i e = some n) : Bounds i rooms e n := by
  unfold extent at size
  dsimp only at size
  split at size
  · cases size
    have front := ok.front
    have pad : i.finish + e.unloaded ≤ base i e := by unfold base; omega
    refine ⟨rfl,by assumption,by omega,fits_iff.mpr (by omega),?_,fun _ _ => ok.fits,?_,
      fits_iff.mpr (by omega),fits_iff.mpr (Nat.le_refl _)⟩
    · intro h m pos
      have := load ok.paged m pos
      exact fits_iff.mpr (by omega)
    · intro r p off len m span
      have := ok.filed m span
      exact fits_iff.mpr (by omega)
  · contradiction

/-- A writer that reports a slice relative to its assigned span can
use setIfInBounds at every byte of that slice without losing a store. -/
theorem Fits.byte {size off len start count k : Nat} (h : Fits size off len)
    (slice : start + count ≤ len) (index : k < count) : off + start + k < size := by
  have := h start count slice
  omega

theorem write_size (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    change (write (store b w) ws).size = _
    rw [ih]
    change (b.data.setIfInBounds w.1 w.2).size = b.data.size
    simp

variable {a : Between} {c : Calls a.types} {x : Program a.types} {t : a.Slots}
  {l : a.Sections × a.Addresses} {b : ByteArray}

/-- Recover the actual extent call on exactly the final sections and
addresses supplied to write. This direction needs no layout assumptions. -/
theorem written (success : (driven c).write x t l = some b) :
    c.extent x.settings x.files x.binding l.1 l.2 = some b.size := by
  simp only [driven,LinkRoutes.Stage.extent,LinkRoutes.Stage.apply,LinkRoutes.Stage.rewrite,
    LinkRoutes.Stage.headers,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,
    Option.map_eq_some_iff,Option.some.injEq] at success
  obtain ⟨n,call,_,⟨_,_,_,_,rfl⟩,_,⟨_,_,rfl⟩,_,_,_,_,_,_,rfl⟩ := success
  simp only [write_size]
  have size : (zeros n).size = n := Array.size_replicate ..
  rw [size,call]

theorem successful (ok : Checked i rooms)
    (call : c.extent x.settings x.files x.binding l.1 l.2 = extent i e)
    (success : (driven c).write x t l = some b) : Bounds i rooms e b.size :=
  bounds ok (call.symm.trans (written success))

/-- The positive branch of Completes.write. No separate success premise
for the second call to contents or for the composed pipeline. -/
theorem completes (ok : Checked i rooms)
    (call : c.extent x.settings x.files x.binding l.1 l.2 = extent i e)
    (capacity : base i e + e.tail < 2^64)
    (one : (c.contents x.settings x.files x.binding l.1 l.2).isSome)
    (two : (c.dynamic x.settings x.files x.binding l.1 l.2).isSome)
    (three : (c.unwind x.settings x.files x.binding l.1 l.2).isSome)
    (four : (c.tables x.settings x.files x.binding l.1 l.2).isSome)
    (five : (c.headers x.settings x.files x.binding l.1 l.2).isSome) :
    ∃ b, (driven c).write x t l = some b ∧ Bounds i rooms e b.size := by
  have h : ((driven c).write x t l).isSome := by
    obtain ⟨_,h₁⟩ := Option.isSome_iff_exists.mp one
    obtain ⟨_,h₂⟩ := Option.isSome_iff_exists.mp two
    obtain ⟨_,h₃⟩ := Option.isSome_iff_exists.mp three
    obtain ⟨_,h₄⟩ := Option.isSome_iff_exists.mp four
    obtain ⟨_,h₅⟩ := Option.isSome_iff_exists.mp five
    simp [driven,LinkRoutes.Stage.extent,LinkRoutes.Stage.apply,LinkRoutes.Stage.rewrite,
      LinkRoutes.Stage.headers,call,extent,capacity,h₁,h₂,h₃,h₄,h₅]
  obtain ⟨out,w⟩ := Option.isSome_iff_exists.mp h
  exact ⟨out,w,successful ok call w⟩

#print axioms successful
#print axioms completes
end DriverExtent
