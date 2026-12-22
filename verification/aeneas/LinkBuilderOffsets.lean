import LinkBuilderCache

/-! Typed Rust access to both sparse hash tables. A missing slot leaves
the corresponding field absent. Only present slots pay for conversion,
one-based indexing and checked byte arithmetic. -/
namespace LinkPatch.Builder.Cache
open Aeneas Aeneas.Std Result PatchCache

abbrev Slot := core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner

def address (base : Std.Usize) (slot : Slot) :=
  base.val + (slot.inner.val.val - 1) * 8

def Fits (base : Std.Usize) (x : Option Slot) :=
  ∀ i ∈ x, address base i ≤ Std.Usize.max

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private def locate (base : Std.Usize) (i : Slot) : Result Std.Usize := do
  let atZero ← (UScalar.cast .Usize i.inner.val) - 1#usize
  let delta ← atZero * 8#usize
  base + delta

theorem located (base : Std.Usize) (i : Slot) (fits : address base i ≤ Std.Usize.max) :
    ∃ o, locate base i = ok o ∧ o.val = address base i := by
  have nonzero := i.inner.property
  unfold address at fits ⊢
  obtain ⟨z,sub,atZero,_⟩ := returned (Usize.sub_spec
    (x := UScalar.cast .Usize i.inner.val) (y := 1#usize) (by
      rw [widened]
      exact Nat.one_le_iff_ne_zero.mpr nonzero))
  rw [widened] at atZero
  change z.val = i.inner.val.val - 1 at atZero
  have offset : z.val * (8#usize).val ≤ Std.Usize.max := by
    rw [atZero]
    exact (Nat.le_add_left _ _).trans fits
  obtain ⟨d,mul,delta⟩ := returned (Usize.mul_spec offset)
  rw [atZero] at delta
  change d.val = (i.inner.val.val - 1) * 8 at delta
  obtain ⟨o,add,value⟩ := returned (Usize.add_spec (x := base) (y := d) (by rw [delta]; exact fits))
  exact ⟨o,by simp [locate,sub,mul,add],by rw [value,delta]⟩

theorem separated {i j : Slot} (base : Std.Usize) (earlier : i.inner.val.val < j.inner.val.val) :
    address base i + 8 ≤ address base j := by
  have pos := i.inner.property
  unfold address
  omega

variable {p : PatchBlobView} {a b : Option Slot} {s : Std.U32}

private theorem sec (fits : Fits p.sechash_off a) :
    ∃ o, core.option.Option.map
      PatchBlobView.hash_field_offsets.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize
      a (p,8#usize) = ok o ∧ o.map UScalar.val = a.map (address p.sechash_off) := by
  cases a with
  | none => exact ⟨none,by simp [core.option.Option.map],rfl⟩
  | some i =>
    obtain ⟨o,eq,val⟩ := located _ _ (fits i rfl)
    refine ⟨some o,?_,by simp [val]⟩
    simp only [core.option.Option.map,
      PatchBlobView.hash_field_offsets.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize.call_once,
      core.num.nonzero.NonZero.get,lift,bind_ok]
    change (do let pos ← locate p.sechash_off i; ok (some pos)) = _
    simp [eq]

private theorem win (fits : Fits p.winhash_off b) :
    ∃ o, core.option.Option.map
      PatchBlobView.hash_field_offsets.closure_1.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize
      b (p,8#usize) = ok o ∧ o.map UScalar.val = b.map (address p.winhash_off) := by
  cases b with
  | none => exact ⟨none,by simp [core.option.Option.map],rfl⟩
  | some i =>
    obtain ⟨o,eq,val⟩ := located _ _ (fits i rfl)
    refine ⟨some o,?_,by simp [val]⟩
    simp only [core.option.Option.map,
      PatchBlobView.hash_field_offsets.closure_1.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize.call_once,
      core.num.nonzero.NonZero.get,lift,bind_ok]
    change (do let pos ← locate p.winhash_off i; ok (some pos)) = _
    simp [eq]

private theorem slot (v : alloc.vec.Vec (Option Slot)) :
    v.deref[UScalar.cast .Usize s]? = v.val[s.val]? := by
  simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

theorem fields (left : p.sechash_slot.val[s.val]? = some a)
    (right : p.window_slot.val[s.val]? = some b)
    (fits : Fits p.sechash_off a) (room : Fits p.winhash_off b) :
    ∃ result, PatchBlobView.impl.hash_field_offsets p s = ok (some result) ∧
      result.section.map UScalar.val = a.map (address p.sechash_off) ∧
      result.relocation_window.map UScalar.val = b.map (address p.winhash_off) := by
  obtain ⟨first,call,x⟩ := sec fits
  obtain ⟨second,done,y⟩ := win room
  refine ⟨⟨first,second⟩,?_,x,y⟩
  have size : core.mem.size_of Std.U64 = ok 8#usize := by simp [core.mem.size_of]
  simp only [PatchBlobView.impl.hash_field_offsets,size,bald_input_types.SectionId.impl.index,
    bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,slot,left,right,core.option.Try.branch,
    call,done]

theorem missing (absent : p.sechash_slot.val[s.val]? = none) :
    PatchBlobView.impl.hash_field_offsets p s = ok none := by
  have size : core.mem.size_of Std.U64 = ok 8#usize := by simp [core.mem.size_of]
  simp only [PatchBlobView.impl.hash_field_offsets,size,bald_input_types.SectionId.impl.index,
    bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,slot,absent,core.option.Try.branch,
    core.option.FromResidual.from_residual]

theorem incomplete (left : p.sechash_slot.val[s.val]? = some a) (fits : Fits p.sechash_off a)
    (absent : p.window_slot.val[s.val]? = none) :
    PatchBlobView.impl.hash_field_offsets p s = ok none := by
  obtain ⟨_,call,_⟩ := sec fits
  have size : core.mem.size_of Std.U64 = ok 8#usize := by simp [core.mem.size_of]
  simp only [PatchBlobView.impl.hash_field_offsets,size,bald_input_types.SectionId.impl.index,
    bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,slot,left,absent,
    core.option.Try.branch,call,core.option.FromResidual.from_residual]

end LinkPatch.Builder.Cache
#print axioms LinkPatch.Builder.Cache.fields
#print axioms LinkPatch.Builder.Cache.separated
#print axioms LinkPatch.Builder.Cache.missing
#print axioms LinkPatch.Builder.Cache.incomplete
