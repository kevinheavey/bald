import CacheStamp
import LinkCacheWireMir
import RelrOctets

open Aeneas Aeneas.Std Result
open cache_stamp core.iter.adapters.enumerate

namespace LinkCacheWire.Extracted

@[step] private theorem put (s : Slice Std.U8) (p : Std.Usize) (v : Std.U64)
    (room : p.val + 8 ≤ s.val.length) :
    put_at s p v ⦃ b => b = s.setSlice! p.val (core.num.U64.to_le_bytes v).val ⦄ := by
  unfold put_at
  step*
  simp [*, Array.to_slice, core.num.U64.to_le_bytes]

private abbrev Block := Std.Array Std.U8 40#usize
private abbrev Iter := Enumerate (core.array.iter.IntoIter Std.U64 5#usize)

private def state (i : Std.Usize) (xs : List Std.U64) : Iter := ⟨⟨xs⟩,i⟩

private theorem words (xs : List Std.U64) (i : Std.Usize) (b : Block)
    (left : i.val + xs.length = 5) :
    metadata_stamp_loop (state i xs) b ⦃ a =>
      a.val.map UScalar.val =
        (b.val.take (i.val * 8)).map UScalar.val ++ Relr.serialize 8 false (xs.map UScalar.val) ⦄ := by
  induction xs generalizing b i with
  | nil =>
    have n : i.val = 5 := by simpa using left
    unfold metadata_stamp_loop
    rw [loop.eq_1]
    simp [metadata_stamp_loop.body, IteratorEnumerate.next, core.array.iter.IntoIter.next,
      state, Relr.serialize, n]
  | cons x xs ih =>
    simp only [List.length_cons] at left
    unfold metadata_stamp_loop
    rw [loop.eq_1]
    simp only [metadata_stamp_loop.body, IteratorEnumerate.next, state,
      core.array.iter.IntoIter.next, bind_ok, lift, Array.to_slice_mut]
    step as ⟨j, hj⟩
    step as ⟨p, hp⟩
    step as ⟨s, hs⟩
    have keep : ((b.from_slice s).val.take (j.val * 8)).map UScalar.val =
        (b.val.take (i.val * 8)).map UScalar.val ++ Relr.octets 8 x.val := by
      have fit : i.val * 8 ≤ 40 := by omega
      have room : 8 ≤ 40 - i.val * 8 := by omega
      have len : (Relr.octets 8 x.val).length = 8 := by simp [Relr.octets]
      rw [Array.from_slice_val (h := by simp [hs, Array.to_slice]), hs, hp, hj, Nat.add_mul]
      simp [Slice.setSlice!, List.setSlice!, Array.to_slice, Relr.Extracted.Edit.unsigned,
        List.take_append, Nat.min_eq_left fit, Nat.min_eq_left room, List.take_take,
        List.take_of_length_le (Nat.le_of_eq len)]
    have next := ih j (b.from_slice s) (by omega)
    rw [keep] at next
    simpa [metadata_stamp_loop, metadata_stamp_loop.body, IteratorEnumerate.next,
      state, core.array.iter.IntoIter.next, lift, Array.to_slice_mut, Relr.serialize, Relr.order] using next

def field (x : Std.U64) : Fin (256 ^ 8) := ⟨x.val, x.bv.isLt⟩

def project (m : bald_input_name.Metadata) : Metadata :=
  ⟨field m.id.size, field m.id.mtime_ns, field m.id.inode, field m.id.device, field m.ctime_ns⟩

theorem bytes (m : bald_input_name.Metadata) :
    metadata_stamp m ⦃ b => b.val.map UScalar.val = LinkCacheWire.stamp (project m) ⦄ := by
  simpa [metadata_stamp, bald_input_name.metadata_identity, bald_input_name.change_time_ns,
    core.array.iter.IntoIter.into_iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, state,
    LinkCacheWire.stamp, project, field] using
      words [m.id.size, m.id.mtime_ns, m.id.inode, m.id.device, m.ctime_ns] 0#usize
        (Array.repeat 40#usize 0#u8) (by simp)

private def value {T E : Type} : core.result.Result T E → Option T
  | .Ok x => some x
  | .Err _ => none

private theorem same (s : Slice Std.U8) (a : Block) :
    core.array.equality.SharedSliceArray.eq core.cmp.PartialEqU8 s a =
      ok (s.val.map UScalar.val == a.val.map UScalar.val) := by
  rw [core.array.equality.SharedSliceArray.eq, Relr.Extracted.equalBytes]
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, beq_iff_eq]
  exact (List.map_injective_iff.mpr (show Function.Injective (@UScalar.val .U8)
    from by intro x y h; scalar_tac)).eq_iff.symm

theorem check (p : Path) :
    cache_stamp.intact p ⦃ yes => yes = LinkCacheWire.intact
      ((value p.stat).map project) ((value p.stat).any (·.regular))
      ((value p.saved).map (fun b => b.val.map UScalar.val)) ⦄ := by
  rcases p with ⟨stat, saved⟩
  cases stat with
  | Err e =>
    simp [cache_stamp.intact, cache_stamp.stamp, metadata, core.result.Result.ok,
      core.option.Option.filter, core.option.Try.branch, core.option.FromResidual.from_residual,
      core.option.Option.is_some_and, LinkCacheWire.intact, value]
  | Ok m =>
    have existsStamp : ∃ b, metadata_stamp m = ok b ∧ b.val.map UScalar.val =
        LinkCacheWire.stamp (project m) := by
      have h := bytes m
      cases he : metadata_stamp m <;> simp_all
    obtain ⟨a, run, spec⟩ := existsStamp
    cases h : m.regular <;> cases saved <;>
      simp [cache_stamp.intact, cache_stamp.stamp, metadata, core.result.Result.ok,
        core.option.Option.filter, P.Insts.CoreOpsFunctionFnOnceTupleShared0MetadataBool.call_once,
        bald_input_name.Metadata.is_file, h, run, core.option.Try.branch,
        core.option.FromResidual.from_residual, core.option.Option.is_some_and, core.result.Result.is_ok_and,
        intact.closure.Insts.CoreOpsFunctionFnOnceTupleArrayU840Bool.call_once, stamp_path,
        bald_input_cache_io.read_regular,
        intact.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU8Bool.call_once,
        same, spec, LinkCacheWire.intact, value]

#print axioms bytes
#print axioms check

end LinkCacheWire.Extracted
