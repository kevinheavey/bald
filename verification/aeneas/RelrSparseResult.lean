import RelrSparseWrite
import RelrSparseBytes

/-! Read back the sparse queue and compare it with a full stable partition.
Assume the original table is partitioned and the two dynamic fields are
outside the new table. The order of equal or distinct relative rows may
change. The nonrelative suffix must agree byte for byte. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Reader Replay Edit Dual.Compact

private theorem patchQueue (a : Area) (gone : Rela → Bool) (old coming tail : List Rela) :
    writes (InPlace.writesAt a (sparse gone old coming) ++
      put (a.offset.val + split gone old coming * 24) (tail.flatMap wire)) =
    Dual.Compact.rewrite gone wire a.offset.val old coming tail := by
  simp only [writes, InPlace.writesAt, Dual.Compact.rewrite, patches, address, List.map_append,
    List.map_map, Function.comp_def, raw, Nat.mul_comm 24]
  cases tail.flatMap wire <;> simp [put, Store.putAll]

def Separate (a : Area) (size p : Nat) := p + 8 ≤ a.offset.val ∨ a.offset.val + size ≤ p

theorem sparseResult (a : Area) (z c : Nat) (gone : Rela → Bool) (k : Std.U32)
    (old other new : List Rela) (file : Store.File)
    (prior : holds wire file a.offset.val old)
    (left : ∀ r ∈ old, Residual.first k r) (right : ∀ r ∈ other, ¬Residual.first k r)
    (room : (old.length + other.length + new.length) * 24 ≤ Std.Usize.max)
    (small : a.offset.val + (old.length + other.length + new.length) * 24 < 2^64)
    (fit : (survivors gone (old ++ other) ++ new).length * 24 ≤ a.capacity.val)
    (away : ∀ p ∈ [z, c], Separate a ((survivors gone (old ++ other) ++ new).length * 24) p) :
    let coming := new.filter (Residual.first k)
    let tail := survivors gone other ++ new.filter (fun x => !Residual.first k x)
    let all := survivors gone (old ++ other) ++ new
    let lead := all.filter (Residual.first k)
    let rest := all.filter (fun x => !Residual.first k x)
    ∃ q first, InPlace.probe a z c gone old coming tail =
        ok (some (resized a (all.length * 24), q)) ∧
      first.Perm lead ∧
      Store.read (Store.queue file (writes q)) a.offset.val (all.length * 24) =
        (first ++ rest).flatMap wire ∧
      ∃ body, q = body ++ InPlace.tags z c (all.length * 24) lead.length := by
  let coming := new.filter (Residual.first k)
  let tail := survivors gone other ++ new.filter (fun x => !Residual.first k x)
  let all := survivors gone (old ++ other) ++ new
  let first := compact gone old coming
  let n := split gone old coming
  let data := InPlace.writesAt a (sparse gone old coming) ++
    put (a.offset.val + n * 24) (tail.flatMap wire)
  have length : coming.length + (new.filter (fun x => !Residual.first k x)).length = new.length :=
    by simpa [coming] using (List.filter_append_perm (Residual.first k) new).length_eq
  have le : (survivors gone other).length ≤ other.length := List.length_filter_le _ _
  have bound : old.length + coming.length + tail.length ≤ old.length + other.length + new.length := by
    unfold tail
    rw [List.length_append]
    omega
  have run := sparseWrites a z c gone old coming tail (by omega) (by omega)
  obtain ⟨count, perm, yes, no, same⟩ := partition gone (Residual.first k) old other new left right
  have size := perm.length_eq
  rw [List.length_append, count] at size
  have lead := perm.filter (Residual.first k)
  have empty : tail.filter (Residual.first k) = [] := List.eq_nil_iff_forall_not_mem.mpr (by
    intro x hx
    obtain ⟨mem, rel⟩ := List.mem_filter.mp hx
    exact no x mem rel)
  unfold tail at empty
  rw [List.filter_append, List.filter_eq_self.mpr yes, empty, List.append_nil] at lead
  have leadSize := lead.length_eq
  rw [count] at leadSize
  let last := InPlace.tags z c (all.length * 24) n
  refine ⟨data ++ last, first, ?_, lead, ?_, ?_⟩
  · rw [run]
    dsimp only [InPlace.predict]
    unfold coming tail
    rw [size, ite_eq_left fit]
  · have bytes := (rewrite_wire gone (wire := wire) (by intro r; simp [wire, octets])
        old coming tail a.offset.val file prior).1
    have eq : (first ++ tail).length = all.length := perm.length_eq
    change Store.read _ _ (24 * (first ++ tail).length) = _ at bytes
    rw [eq, Nat.mul_comm] at bytes
    rw [show writes (data ++ last) = writes data ++ writes last by simp [writes],
      Store.queue_append, Store.read_frame]
    · rw [same]
      unfold data n
      rw [patchQueue]
      exact bytes
    · intro w hw
      simp only [last, InPlace.tags, writes, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · simpa [Separate, octets] using away z (by simp)
      · simpa [Separate, octets] using away c (by simp)
  · rw [← leadSize]
    exact ⟨data, rfl⟩

#print axioms sparseResult
end Relr.Extracted
