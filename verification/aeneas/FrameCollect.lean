import EhFrameCollect
import Straight

/-! How a small link's collector places the unwind records that it keeps: one after another, each FDE after its CIE. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types
namespace FrameCollect

/-- The records lie without gaps from `at_` to `stop`. -/
def Tight : Nat → List Frag → Nat → Prop
  | at_, [], stop => stop = at_
  | at_, f :: fs, stop => f.out_off.val = at_ ∧ Tight (at_+f.len.val) fs stop

/-- Record `id` is a CIE. -/
def IsCie (fs : List Frag) (id : Nat) : Prop := ∃ f, fs[id]? = some f ∧ ∃ r, f.kind = .Cie r

/-- What holds between any two steps of the collector. -/
structure Kept (p : Placed) : Prop where
  tight : Tight 0 p.frags.val p.size.val
  owners : ∀ (i : Nat) (f : Frag) (cie : Std.U32) (enc : Std.U8), p.frags.val[i]? = some f → f.kind = .Fde cie enc →
    cie.val < i ∧ IsCie p.frags.val cie.val
  locals : ∀ id ∈ p.local_cies.val, IsCie p.frags.val id.val

theorem kept_empty : Kept ⟨alloc.vec.Vec.new _,0#u64,0#usize,alloc.vec.Vec.new _⟩ :=
  ⟨rfl,fun _ _ _ _ h => by simp at h,fun _ h => by simp at h⟩

theorem Tight.push {f : Frag} : ∀ {fs : List Frag} {at_ stop : Nat}, Tight at_ fs stop → f.out_off.val = stop →
    Tight at_ (fs ++ [f]) (stop+f.len.val)
  | [], _, _, h, is => by cases h; exact ⟨is,rfl⟩
  | _ :: _, _, _, h, is => ⟨h.1,h.2.push is⟩

theorem IsCie.push {fs : List Frag} {id : Nat} (f : Frag) (h : IsCie fs id) : IsCie (fs ++ [f]) id := by
  obtain ⟨g,at_,is⟩ := h
  exact ⟨g,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_).1]; exact at_,is⟩

theorem IsCie.lt {fs : List Frag} {id : Nat} (h : IsCie fs id) : id < fs.length := by
  obtain ⟨_,at_,_⟩ := h
  exact (List.getElem?_eq_some_iff.mp at_).1

/-- There is room for one more record. -/
structure Room (p : Placed) (r : Rec) : Prop where
  frags : p.frags.val.length < 4294967295
  locals : p.local_cies.val.length < 4294967295
  fdes : p.fde_count.val < 4294967295
  size : p.size.val+r.len.val < 18446744073709551616

private theorem pushed (p : Placed) (s : bald_input_types.InputSectionId) (r : Rec) (kind : FragKind)
    (count : p.frags.val.length < 4294967295) (size : p.size.val+r.len.val < 18446744073709551616) :
    ∃ q, Placed.push p s r kind = ok q ∧ q.frags.val = p.frags.val ++ [⟨s,r.in_off,r.len,p.size,kind⟩] ∧
      q.size.val = p.size.val+r.len.val ∧ q.fde_count = p.fde_count ∧ q.local_cies = p.local_cies := by
  have grow := (Straight.result (alloc.vec.Vec.push_spec p.frags ⟨s,r.in_off,r.len,p.size,kind⟩ (by scalar_tac)))
  obtain ⟨v,run,is⟩ := grow
  obtain ⟨n,add,wrap,sum⟩ := Straight.plus64 p.size (core.convert.num.FromU64U32.from r.len) (by
    simp [Std.U64.max,Std.U64.numBits]; omega)
  refine ⟨{ p with frags := v, size := n },?_,is,by simpa using sum,rfl,rfl⟩
  -- Without overflow checks the translation wraps.
  have both := And.intro add wrap
  simp only [Placed.push,run,lift,bind_ok,both]

/-- A CIE says whether the link converts a pointer in it. -/
theorem cie_kind (r : Rec) : ∃ k, cie_fragment r = ok (.Cie k) ∧ (r.kind = .Cie → k = 0#u32) := by
  unfold cie_fragment
  cases r.kind <;> simp [RecKind.Insts.CoreCmpPartialEqRecKind.eq,Discriminant.read_discriminant,RecKind.read_discriminant]

/-- A new CIE goes to the end and gets the next number, which is also the last of the section's CIEs. -/
theorem cie_kept (p : Placed) (s : bald_input_types.InputSectionId) (r : Rec) (kept : Kept p) (room : Room p r) :
    ∃ id q kind, Placed.cie p s r = ok (some id,q) ∧ id.val = p.frags.val.length ∧
      q.frags.val = p.frags.val ++ [⟨s,r.in_off,r.len,p.size,.Cie kind⟩] ∧ q.local_cies.val = p.local_cies.val ++ [id] ∧
      q.fde_count = p.fde_count ∧ Kept q ∧ (r.kind = .Cie → kind = 0#u32) := by
  obtain ⟨id,run,is⟩ : ∃ id : Std.U32, EhFrameFragmentId.try_from_usize (alloc.vec.Vec.len p.frags) = ok (some id) ∧
      id.val = p.frags.val.length := by
    obtain ⟨c,run,is⟩ : ∃ c : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from
        (alloc.vec.Vec.len p.frags) = ok (.Ok c) ∧ c.val = p.frags.val.length := by
      have few := room.frags
      have size : (alloc.vec.Vec.len p.frags).val = p.frags.val.length := by simp
      unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
      split <;> rename_i h
      · refine ⟨_,rfl,?_⟩
        have fits := UScalar.cast_inBounds_spec (src_ty := .Usize) (tgt_ty := .U32) (alloc.vec.Vec.len p.frags) (by scalar_tac)
        simp only [lift,WP.spec_ok] at fits
        exact fits.trans size
      · exact absurd h (by scalar_tac)
    refine ⟨c,?_,is⟩
    simp only [EhFrameFragmentId.try_from_usize,run,bind_ok,core.result.Result.ok,core.option.Try.branch]
  obtain ⟨v,grow,more⟩ := Straight.result (alloc.vec.Vec.push_spec p.local_cies id (by have := room.locals; scalar_tac))
  obtain ⟨kind,cie,plain⟩ := cie_kind r
  obtain ⟨q,push,frags,size,count,locals⟩ := pushed { p with local_cies := v } s r (.Cie kind) room.frags room.size
  simp only at frags size count locals
  have last : IsCie q.frags.val id.val := ⟨⟨s,r.in_off,r.len,p.size,.Cie kind⟩,by rw [frags,is]; simp,kind,rfl⟩
  refine ⟨id,q,kind,?_,is,frags,by rw [locals]; exact more,count,⟨?_,?_,?_⟩,plain⟩
  · simp only [Placed.cie,run,bind_ok,core.option.Try.branch,grow,cie,push]
  · rw [frags,size]; exact kept.tight.push rfl
  · intro i f c enc at_ is'
    rw [frags] at at_ ⊢
    rcases Nat.lt_trichotomy i p.frags.val.length with lt | rfl | lt
    · rw [List.getElem?_append_left lt] at at_
      exact ⟨(kept.owners i f c enc at_ is').1,(kept.owners i f c enc at_ is').2.push _⟩
    · simp at at_
      subst at_; cases is'
    · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
  · intro x hx
    rw [locals] at hx
    simp only [more,List.mem_append,List.mem_singleton] at hx
    rcases hx with hx | rfl
    · rw [frags]; exact (kept.locals x hx).push _
    · exact last

/-- An FDE goes to the end, and belongs to the CIE that its record names. -/
theorem fde_kept (p : Placed) (s : bald_input_types.InputSectionId) (r : Rec) (kept : Kept p) (room : Room p r) :
    match p.local_cies.val[r.payload.val]? with
    | none => Placed.fde p s r = ok (false,p)
    | some id => ∃ q, Placed.fde p s r = ok (true,q) ∧ q.frags.val = p.frags.val ++ [⟨s,r.in_off,r.len,p.size,.Fde id r.pc_enc⟩] ∧
        q.local_cies = p.local_cies ∧ q.fde_count.val = p.fde_count.val+1 ∧ Kept q := by
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice EhFrameFragmentId) (alloc.vec.Vec.deref p.local_cies)
      (UScalar.cast .Usize r.payload) = ok p.local_cies.val[r.payload.val]? := by
    have same : (UScalar.cast .Usize r.payload : Std.Usize).val = r.payload.val := by simp
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref]
    rw [← same]
    simp [Slice.getElem?_Usize_eq]
  cases e : p.local_cies.val[r.payload.val]? with
  | none =>
    rw [e] at get
    simp only [Placed.fde,lift,bind_ok,get]
  | some id =>
    rw [e] at get
    obtain ⟨n,add,wrap,sum⟩ := Straight.plusSize p.fde_count 1#usize (by
      have := room.fdes; scalar_tac)
    obtain ⟨q,push,frags,size,count,locals⟩ := pushed { p with fde_count := n } s r (.Fde id r.pc_enc) room.frags room.size
    simp only at frags size count locals
    have known := kept.locals id (List.mem_of_getElem? e)
    refine ⟨q,?_,frags,locals,by rw [count]; simpa using sum,?_,?_,?_⟩
    · have both := And.intro add wrap
      simp only [Placed.fde,lift,bind_ok,get,both,push]
    · rw [frags,size]; exact kept.tight.push rfl
    · intro i f c enc at_ is'
      rw [frags] at at_ ⊢
      rcases Nat.lt_trichotomy i p.frags.val.length with lt | rfl | lt
      · rw [List.getElem?_append_left lt] at at_
        exact ⟨(kept.owners i f c enc at_ is').1,(kept.owners i f c enc at_ is').2.push _⟩
      · simp at at_
        subst at_
        simp only [FragKind.Fde.injEq] at is'
        obtain ⟨rfl,_⟩ := is'
        exact ⟨known.lt,known.push _⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at at_; cases at_
    · intro x hx
      rw [locals] at hx
      rw [frags]; exact (kept.locals x hx).push _

/-- A repeated CIE only adds the number of the earlier one to the section's CIEs, and a new section forgets them. -/
theorem reuse_kept (p : Placed) (kept : Kept p) (ids : alloc.vec.Vec EhFrameFragmentId)
    (known : ∀ id ∈ ids.val, IsCie p.frags.val id.val) : Kept { p with local_cies := ids } :=
  ⟨kept.tight,kept.owners,known⟩

/-- The offset of each record is the total length of those before it. -/
theorem Tight.offset : ∀ {fs : List Frag} {at_ stop : Nat}, Tight at_ fs stop → ∀ (i : Nat) (f : Frag), fs[i]? = some f →
    f.out_off.val = at_+((fs.take i).map (·.len.val)).sum
  | [], _, _, _, _, _, h => by simp at h
  | f :: fs, at_, _, t, 0, g, h => by simp at h; subst h; simpa using t.1
  | f :: fs, at_, _, t, i+1, g, h => by
    have := t.2.offset i g (by simpa using h)
    rw [this]; simp; omega

#print axioms cie_kept
#print axioms fde_kept
#print axioms reuse_kept
end FrameCollect
