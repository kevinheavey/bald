import RelrEditPublish

/-! Bound the allocation by the number of input sites, before sorting
and deduplication. The actual encoded length decides whether the edit fits. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec History

def data (xs : List Std.U64) :=
  serialize 8 false (Relr.encode 8 (canonical (xs.map UScalar.val)))

private theorem bound (xs : List Std.U64) : (data xs).length ≤ 8 * xs.length := by
  let ys := xs.map UScalar.val
  have distinct : (canonical ys).Nodup := (canonical_sorted ys).imp (fun h => Nat.ne_of_lt h)
  have le := distinct.length_le_of_subset (l₂ := ys) (fun _ => (canonical_mem _ ys).mp)
  have fit (x) (h : x ∈ canonical ys) : x < 256 ^ 8 := by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ((canonical_mem _ _).mp h)
    exact y.bv.isLt
  rw [data, byteSize]
  exact Nat.mul_le_mul_left _ ((reservation 8 (.inr rfl) _ fit).trans
    (le.trans (by simp [ys])))

def full := "the packed relocations' room is full"

set_option maxRecDepth 4096 in
private theorem message :
    Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from (toStr full) = ok full := by
  unfold Aeneas.Std.alloc.string.String.Insts.CoreConvertFromShared0Str.from
  generalize he : String.fromUTF8? _ = out
  have h : out = some full := by rw [← he]; decide +kernel
  rw [h]

def resized (a : Area) (n : Nat) : Area := { a with used := ⟨BitVec.ofNat 64 n⟩ }

theorem finish (p : EditPlan) (a : Area)
    (even : ∀ x ∈ p.places.val, x.val % 2 = 0)
    (room : 8 * p.places.val.length ≤ Std.Usize.max)
    (small : 8 * p.places.val.length < 2^64) :
    p.finish a ⦃ r =>
      let bs := data p.places.val
      match r with
      | .Err msg => msg = full ∧ a.capacity.val < bs.length
      | .Ok ready => bs.length ≤ a.capacity.val ∧ ready.area = resized a bs.length ∧
          ready.plan.tags = p.tags ∧ ready.plan.other = p.other ∧ bytes ready.bytes = bs ⦄ := by
  simp only [EditPlan.finish, Vec.deref_mut, lift, bind_ok]
  apply WP.spec_bind (encodeSites .Eight p.places.slice even)
  rintro ⟨ws, sorted⟩ ⟨_, _, eq⟩
  have exactBytes : serialize 8 false (ws.val.map UScalar.val) = data p.places.val := by
    rw [eq]; rfl
  have le := bound p.places.val
  have count := congrArg List.length exactBytes
  rw [byteSize, List.length_map] at count
  have mul := UScalar.mul_spec (x := ws.len) (y := 8#usize)
    (by simp [UScalar.max_USize_eq]; omega)
  obtain ⟨_, mulRun, _⟩ := returned mul
  dsimp only
  simp [*, Vec.with_capacity, alloc.vec.IntoIteratorVec.into_iter, alloc.vec.into_iter.IntoIter]
  obtain ⟨v, written, hv⟩ := returned (serializeWords ws (Vec.new Std.U8) (by simp; omega))
  rw [written, bind_ok]
  rw [exactBytes] at hv
  have size : v.val.length = (data p.places.val).length := by
    simpa [bytes] using congrArg List.length hv
  have cast : UScalar.cast .U64 v.len = (resized a (data p.places.val).length).used := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    rw [show (resized a (data p.places.val).length).used.val = (data p.places.val).length % 2^64 by rfl]
    simp [size]
  have len : (UScalar.cast .U64 v.len).val = (data p.places.val).length := by
    rw [UScalar.cast_val_eq]
    simp [size]
    omega
  have fits : UScalar.cast .U64 v.len ≤ a.capacity ↔ (data p.places.val).length ≤ a.capacity.val := by
    scalar_tac
  have msg := message
  unfold full at msg
  by_cases h : (data p.places.val).length ≤ a.capacity.val <;>
    simp [Area.with_used, core.bool.Bool.then_some, fits, h, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, msg,
      show bytes v = data p.places.val by simpa [bytes] using hv, full] <;>
    first | exact congrArg (fun n => { a with used := n }) cast | omega

end Relr.Extracted.Edit
