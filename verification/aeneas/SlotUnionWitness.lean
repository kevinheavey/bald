import SlotUnion
/-! Two names of one IFUNC, each with a slot of its own, for which `united` says something. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases AllPaths
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open MapLooks
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)
namespace Joining

def f : GotTarget := .Global 1#u32
def g : GotTarget := .Global 2#u32
/-- Both names have a slot. -/
def table : IpltTable := ⟨⟨[(f,0#u32),(g,1#u32)]⟩,.from [f,g] (by simp; scalar_tac),⟨[]⟩,⟨[]⟩⟩
/-- They have one origin. -/
def origin : GotTarget → Option Std.U32 := fun _ => some 7#u32
def finds : core.ops.function.FnMut Unit GotTarget (Option Std.U32) := ⟨⟨fun _ x => ok (origin x)⟩,fun _ x => ok (origin x,())⟩
def numbers : core.cmp.Eq Std.U32 := ⟨⟨fun a b => ok (decide (a = b)),fun a b => ok (decide (a ≠ b))⟩,fun _ => ok ()⟩
def hashes : core.hash.Hash Std.U32 := ⟨fun _ _ s => ok s⟩

theorem stubs_ : Stubs Eq table := by
  constructor
  · intro i k e
    match i with
    | 0 => simp [table] at e; subst e; exact ⟨0#u32,by simp [look,table],rfl⟩
    | 1 => simp [table] at e; subst e; exact ⟨1#u32,by simp [look,table,f,g],rfl⟩
    | i+2 => simp [table] at e
  · intro k s e
    simp only [look,table,List.find?_cons] at e
    by_cases a : k = f
    · subst a; simp at e; subst e; exact ⟨f,by simp [table],rfl⟩
    · by_cases b : k = g
      · subst b; simp [a] at e; subst e; exact ⟨g,by simp [table],rfl⟩
      · simp [a,b] at e

theorem moved_returns (remap : alloc.vec.Vec IpltSlotId) : ∀ (es : List (GotTarget × IpltSlotId)) (back : List (GotTarget × IpltSlotId) → List (GotTarget × IpltSlotId)),
    (∀ e ∈ es, e.2.val < remap.val.length) → ∃ r, lld.unify_origins_loop1 es back remap = ok r := by
  intro es
  induction es with
  | nil => intro back _; exact ⟨([],fun vm => back vm),LoopRounds.last (by simp only [lld.unify_origins_loop1.body,std.collections.hash.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next,bind_ok,uncurry])⟩
  | cons e es ih =>
    intro back small
    obtain ⟨i,e1,iv⟩ := index_slot e.2
    have inside : i.val < remap.val.length := by rw [iv]; exact small e List.mem_cons_self
    have get : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice IpltSlotId) remap i = ok remap.val[i.val] := by
      simp [alloc.vec.Vec.index_usize,List.getElem?_eq_getElem inside]
    obtain ⟨r,rest⟩ := ih (fun vm => back ((e.1,remap.val[i.val]) :: vm)) fun x m => small x (List.mem_cons_of_mem _ m)
    refine ⟨r,(LoopRounds.more ?_).trans rest⟩
    simp only [lld.unify_origins_loop1.body,std.collections.hash.map.ValuesMut.Insts.CoreIterTraitsIteratorIteratorMutAV.next,bind_ok,uncurry,e1,get,Option.getD_some]

/-- **The assumptions of `united` hold together**, and the two names get one slot. -/
theorem united_holds : ∃ u, lld.unify_origins numbers hashes finds table () = ok u ∧ look u.slots f = look u.slots g ∧ look u.slots g ≠ none := by
  have eq_ : ∀ a b, numbers.partialEqInst.eq a b = ok (decide (a = b)) := fun _ _ => rfl
  -- One round for each name: the slot of the origin is noted at the first, and found at the second.
  have at_ (n : Std.Usize) (m : Std.U32) (h : n.val = m.val) : IpltSlotId.try_from_usize n = ok (some m) := by
    have fit : n.val ≤ Std.U32.max := by scalar_tac
    simp [IpltSlotId.try_from_usize,core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,fit,core.result.Result.ok,core.option.Try.branch]
    exact UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq,h]; exact Nat.mod_eq_of_lt (by scalar_tac))
  obtain ⟨d1,s1,r1,v1,l1⟩ := offered numbers ⟨[]⟩ 7#u32 (0#u32 : IpltSlotId) (eq_ _)
  have v1 : s1 = 0#u32 := by simpa [look] using v1
  subst v1
  obtain ⟨d2,s2,r2,v2,l2⟩ := offered numbers d1 7#u32 (1#u32 : IpltSlotId) (eq_ _)
  have v2 : s2 = 0#u32 := by simpa [l1] using v2
  subst v2
  obtain ⟨m1,p1,q1⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new IpltSlotId) 0#u32 (by simp; scalar_tac))
  obtain ⟨m2,p2,q2⟩ := Straight.result (alloc.vec.Vec.push_spec m1 0#u32 (by simp [q1]; scalar_tac))
  obtain ⟨k1,p3,q3⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new GotTarget) f (by simp; scalar_tac))
  let s : Slice GotTarget := alloc.vec.Vec.deref table.keys
  have i0 := (LoopRounds.item s 0 f [g] (by simp [s,table,alloc.vec.Vec.deref])).1
  have i1 := (LoopRounds.item s 1 g [] (by simp [s,table,alloc.vec.Vec.deref])).1
  have i2 := LoopRounds.noItem s 2 (by simp [s,table,alloc.vec.Vec.deref])
  simp only at r1 r2
  have loop0 : lld.unify_origins_loop0 numbers hashes finds ⟨s,0⟩ () ⟨[]⟩ (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) = ok (m2,k1) := by
    unfold lld.unify_origins_loop0
    refine (LoopRounds.more (y := (⟨s,1⟩,(),d1,m1,k1)) ?_).trans ((LoopRounds.more (y := (⟨s,2⟩,(),d2,m2,k1)) ?_).trans (LoopRounds.last ?_))
    · simp only [lld.unify_origins_loop0.body,i0,bind_ok,uncurry,at_ (alloc.vec.Vec.len (alloc.vec.Vec.new GotTarget)) 0#u32 (by simp),core.option.Option.unwrap,ofOption,finds,origin]
      simp [r1,p1,p3,IpltSlotId.Insts.CoreCmpPartialEqIpltSlotId.eq]
    · simp only [lld.unify_origins_loop0.body,i1,bind_ok,uncurry,at_ (alloc.vec.Vec.len k1) 1#u32 (by simp [q3]),core.option.Option.unwrap,ofOption,finds,origin]
      simp [r2,p2,IpltSlotId.Insts.CoreCmpPartialEqIpltSlotId.eq]
    · simp only [lld.unify_origins_loop0.body,i2,bind_ok,uncurry]
  have loop1 : ∃ r, lld.unify_origins_loop1 table.slots.entries (fun vm => vm) m2 = ok r := by
    exact moved_returns m2 _ _ (by simp [table,q2,q1])
  obtain ⟨⟨vm,back⟩,loop1⟩ := loop1
  have whole : ∃ u, lld.unify_origins numbers hashes finds table () = ok u := by
    refine ⟨{ table with slots := ⟨back vm⟩, keys := k1 },?_⟩
    have fresh : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default Std.U32 IpltSlotId rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok ⟨[]⟩ := rfl
    have start_ : alloc.vec.IntoIteratorSharedVec.into_iter table.keys = ok ⟨s,0⟩ := rfl
    have loop0 : lld.unify_origins_loop0 numbers hashes finds ⟨s,0⟩ () ⟨[]⟩ (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len table.keys)) (alloc.vec.Vec.with_capacity _ (alloc.vec.Vec.len table.keys)) = ok (m2,k1) := loop0
    have fewer : (alloc.vec.Vec.len k1 != alloc.vec.Vec.len table.keys) = true := by
      have : (alloc.vec.Vec.len k1).val ≠ (alloc.vec.Vec.len table.keys).val := by simp [q3,table]
      simpa [bne_iff_ne] using fun e => this (congrArg UScalar.val e)
    unfold lld.unify_origins
    simp only [fresh,start_,loop0,bind_ok,uncurry,fewer,ite_true,std.collections.hash.map.HashMap.values_mut,loop1]
  obtain ⟨u,run⟩ := whole
  have h := united numbers hashes finds () origin eq_ (fun g => Every.value rfl) table stubs_ u run
  have lf : look table.slots f = some 0#u32 := by simp [look,table]
  have lg : look table.slots g = some 1#u32 := by simp [look,table,f,g]
  refine ⟨u,run,(h.2.2.2.2 f g _ _ f g lf lg (by simp [table]) (by simp [table])).2 (.inr ⟨7#u32,rfl,rfl⟩),fun no => ?_⟩
  rw [(h.2.1 g).1 no] at lg; cases lg
#print axioms united_holds
end Joining
end IfuncSlots
