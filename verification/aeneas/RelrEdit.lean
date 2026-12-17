import RelrEditLoop

/-! Exact edit results, including the old queue on either failure.
Both callbacks may be arbitrary total functions of their input address. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode alloc.vec Edit

structure EditRoom (slots : Nat × Nat) (count n prior : Nat) : Prop where
  address : slots.1 + 8 < 2^64
  size : slots.2 + 8 < 2^64
  bytes : 8 * (count + n) ≤ Std.Usize.max
  small : 8 * (count + n) < 2^64
  writes : prior + n + 3 ≤ Std.Usize.max

theorem rewriteTable {F G : Type} (fn : MapFn F) (gn : GoneFn G) (f : F) (g : G)
    (locate : Locate) (gone : Std.U64 → Bool)
    (mapEq : ∀ x, fn.call f x = ok (locate x)) (goneEq : ∀ x, gn.call g x = ok (gone x))
    (t : Table) (a : Area) (s : Slice Rela) (k : Std.U32) (w : Writes)
    (even : ∀ x ∈ t.places.val, x.val % 2 = 0)
    (room : EditRoom (t.tags.address.val, t.tags.size.val) t.places.val.length s.val.length w.bytes.val.length) :
    t.rewrite fn gn a f g s k w ⦃ out => Edit.observe out =
      predict t.tags a locate k (queue w) s.val (t.places.val.filter fun x => !gone x) [] (queue w) ⦄ := by
  let callback := Table.rewrite.closure.Insts.CoreOpsFunctionFnMutTupleU64OptionU64 fn gn
  let keep := Option.guard (fun x => !gone x)
  have call (x) : callback.call_mut g x ⦃ r => r = (keep x, g) ⦄ := by
    simp [callback,
      Table.rewrite.closure.Insts.CoreOpsFunctionFnMutTupleU64OptionU64.call_mut,
      retained, goneEq, core.bool.Bool.then_some, keep, Option.guard]
  obtain ⟨v, run, eq⟩ := returned (Reader.collectFilterMap callback g keep call t.places)
  have filtered : v.val = t.places.val.filter (fun x => !gone x) :=
    eq.trans (congrFun List.filterMap_eq_filter _)
  have valid (x) (h : x ∈ v.val) := even x (List.mem_filter.mp (filtered ▸ h)).1
  have le : v.val.length ≤ t.places.val.length := by rw [filtered]; exact List.length_filter_le ..
  have cap := room.bytes
  have small := room.small
  have loopRun := runLoop fn f locate mapEq k a s w.bytes.len 0 s.val rfl
    ⟨v, Vec.new Rela, t.tags⟩ w ⟨room.address, room.size⟩ valid
    (by dsimp; omega) (by dsimp; omega) (by simp) room.writes (by simp)
  simp only [Table.rewrite, alloc.vec.IntoIteratorVec.into_iter, alloc.vec.into_iter.IntoIter,
    core.iter.traits.iterator.Iterator.filter_map.default, bind_ok]
  erw [run, bind_ok]
  simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, filtered,
    show (queue w).take w.bytes.val.length = queue w from List.take_of_length_le (by simp)] using loopRun

namespace Edit
def record (k : Std.U32) (r : Rela) : History.Record :=
  ⟨r.offset.val, r.addend.bv.toNat, decide (r.kind = k), r.sym.val⟩

private theorem eligibleRecord (k : Std.U32) (r : Rela) :
    History.packed (record k r) = decide (packs k r) := by
  have zero : r.sym.val = 0 ↔ r.sym = 0#u32 := by scalar_tac
  apply Bool.eq_iff_iff.mpr
  simp [History.packed, record, packs, zero, and_assoc]

/-- Compute all targets and publish once, in the vocabulary of the
history proof. Repeated addends stay in encounter order. -/
def historyResult (t : Tags) (a : Area) (locate : Locate) (k : Std.U32) (prior : Queue)
    (rs : List Rela) (sites : List Std.U64) (other : List Rela) (staged : Queue) : Outcome :=
  let packed := rs.filter fun r => decide (packs k r)
  let left := rs.filter fun r => !decide (packs k r)
  let allSites := sites.map UScalar.val ++ History.targets (rs.map (record k))
  let bs := History.publish (History.wireCodec 8 false) allSites 0
  let adds := packed.filterMap fun r =>
    (locate r.offset).map fun p => (p.val, octets 8 r.addend.bv.toNat)
  if packed.all (fun r => (locate r.offset).isSome) then
    if bs.length ≤ a.capacity.val then
      let area := resized a bs.length
      (.Ok (other ++ left, area), staged ++ adds ++ publication t area bs)
    else (.Err full, prior)
  else (.Err missing, prior)

theorem historyEq (t : Tags) (a : Area) (locate : Locate) (k : Std.U32) (prior : Queue)
    (rs : List Rela) (sites : List Std.U64) (other : List Rela) (staged : Queue) :
    predict t a locate k prior rs sites other staged =
      historyResult t a locate k prior rs sites other staged := by
  induction rs generalizing sites other staged with
  | nil =>
    simp [predict, historyResult, data, History.targets, History.publish, History.wireCodec, emit]
    rfl
  | cons r rs ih =>
    by_cases h : packs k r
    · cases eq : locate r.offset <;>
        simp [predict, h, eq, ih, historyResult, History.targets, eligibleRecord, show (record k r).site = r.offset.val by rfl]
    · simp [predict, h, ih, historyResult, History.targets, eligibleRecord]

end Edit

#print axioms rewriteTable
#print axioms bald_elf_relr.decode.Table.rewrite
end Relr.Extracted
