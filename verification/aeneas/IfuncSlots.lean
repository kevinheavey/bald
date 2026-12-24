import LayoutIfuncAliases
import GotLookup
import LoopRounds
import LoopRun
import Straight
/-! The table of the IFUNCs: each has a slot, and names of one IFUNC can share it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
set_option linter.unusedSimpArgs false
namespace IfuncSlots
open bald_got_key (GotTarget)
open bald_iplt_table (IpltTable IpltSlotId)

/-- What a map says of a key. -/
def look {K V : Type} [DecidableEq K] (m : std.collections.hash.map.HashMap K V) (k : K) : Option V := (m.entries.find? fun e => decide (k = e.1)).map (·.2)

theorem look_push {K V : Type} [DecidableEq K] (m : std.collections.hash.map.HashMap K V) (k j : K) (v : V) :
    look ⟨(k,v) :: m.entries⟩ j = if j = k then some v else look m j := by
  unfold look
  by_cases h : j = k <;> simp [h]

theorem target_eq (a b : GotTarget) : bald_got_key.GotTarget.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  have := GotTables.key_eq (.Addr a) (.Addr b)
  simpa [bald_got_key.GotEntry.Insts.CoreCmpPartialEqGotEntry.eq,Discriminant.read_discriminant,bald_got_key.GotEntry.read_discriminant] using this

/-- Each slot has a key whose slot it is, and each name has a slot of the table. `Same` says that two names are the same IFUNC. -/
structure Stubs (Same : GotTarget → GotTarget → Prop) (t : IpltTable) : Prop where
  own : ∀ i k, t.keys.val[i]? = some k → ∃ s, look t.slots k = some s ∧ s.val = i
  right : ∀ k s, look t.slots k = some s → ∃ j, t.keys.val[s.val]? = some j ∧ Same k j

/-- `try_add` gives a name the next slot, or leaves it with the one it has. -/
theorem added {Same : GotTarget → GotTarget → Prop} (refl : ∀ k, Same k k) {t : IpltTable} (h : Stubs Same t) (k : GotTarget) (few : t.keys.val.length < 2^32-1) :
    ∃ u, IpltTable.try_add t k = ok (true,u) ∧ Stubs Same u ∧ (∀ j, look u.slots j = if j = k ∧ look t.slots k = none then some ⟨BitVec.ofNat 32 t.keys.val.length⟩ else look t.slots j) ∧
      u.keys.val = (if look t.slots k = none then t.keys.val ++ [k] else t.keys.val) ∧ u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words := by
  have wide : 2^32-1 ≤ Std.Usize.max := by scalar_tac
  have fit : t.keys.val.length ≤ Std.U32.max := by scalar_tac
  unfold IpltTable.try_add
  simp only [std.collections.hash.map.HashMap.entry,std.collections.hash.map.place.spec bald_got_key.GotTarget.Insts.CoreCmpEq k _ (target_eq k),bind_ok]
  cases at_ : t.slots.entries.findIdx? (fun e => decide (k = e.1)) with
  | some n =>
    have yes : look t.slots k ≠ none := by
      intro x
      have : t.slots.entries.findIdx? (fun e => decide (k = e.1)) = none := by simpa [look] using x
      rw [this] at at_; cases at_
    exact ⟨t,by simp [std.collections.hash.map.Entry.entries],h,fun j => by simp [yes],by simp [yes],rfl,rfl⟩
  | none =>
    have no : look t.slots k = none := by simpa [look] using at_
    obtain ⟨v,push,vv⟩ := Straight.result (alloc.vec.Vec.push_spec t.keys k (by omega))
    have slot : IpltSlotId.try_from_usize (alloc.vec.Vec.len t.keys) = ok (some ⟨BitVec.ofNat 32 t.keys.val.length⟩) := by
      simp [IpltSlotId.try_from_usize,core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar,fit,core.result.Result.ok,core.option.Try.branch]
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      show t.keys.val.length % 2^32 = (BitVec.ofNat 32 _).toNat
      rw [BitVec.toNat_ofNat]
    have value : (⟨BitVec.ofNat 32 t.keys.val.length⟩ : Std.U32).val = t.keys.val.length := by
      show (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨{t with slots := ⟨(k,⟨BitVec.ofNat 32 t.keys.val.length⟩) :: t.slots.entries⟩,keys := v},?_,?_,fun j => ?_,by simp [no,vv],rfl,rfl⟩
    · simp [slot,std.collections.hash.map.VacantEntry.insert,push,std.collections.hash.map.Entry.entries]
    · constructor
      · intro i j key
        simp only [vv] at key
        rw [look_push]
        by_cases last : i < t.keys.val.length
        · rw [List.getElem?_append_left last] at key
          obtain ⟨s,a,b⟩ := h.own i j key
          have : j ≠ k := by rintro rfl; rw [no] at a; cases a
          exact ⟨s,by simp [this,a],b⟩
        · rw [List.getElem?_append_right (by omega)] at key
          have : i = t.keys.val.length := by
            have := (List.getElem?_eq_some_iff.1 key).1
            simp at this; omega
          subst this
          simp at key
          subst key
          exact ⟨_,by simp,value⟩
      · intro j s
        rw [look_push]
        by_cases e : j = k
        · subst e
          simp only [ite_true,Option.some.injEq]
          rintro rfl
          rw [value]
          exact ⟨j,by simp [vv],refl j⟩
        · simp only [e,ite_false]
          intro x
          obtain ⟨m,a,b⟩ := h.right j s x
          exact ⟨m,by simp only [vv]; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 a).1]; exact a,b⟩
    · rw [look_push]
      simp [no]
/-- Finding a key in a map, with the equality of the names. -/
theorem searched {V : Type} (m : std.collections.hash.map.HashMap GotTarget V) (k : GotTarget) :
    std.collections.hash.map.search (core.borrow.Borrow.Blanket GotTarget) bald_got_key.GotTarget.Insts.CoreCmpEq k m.entries = ok (look m k) :=
  std.collections.hash.map.HashMap.get.spec _ _ m k id (fun _ _ => rfl) (target_eq k)

theorem slot_eq (a b : IpltSlotId) : bald_iplt_table.IpltSlotId.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  simp [bald_iplt_table.IpltSlotId.Insts.CoreCmpPartialEqIpltSlotId.eq]

theorem slot_searched {V : Type} (m : std.collections.hash.map.HashMap IpltSlotId V) (k : IpltSlotId) :
    std.collections.hash.map.search (core.borrow.Borrow.Blanket IpltSlotId) bald_iplt_table.IpltSlotId.Insts.CoreCmpEq k m.entries = ok (look m k) :=
  std.collections.hash.map.HashMap.get.spec _ _ m k id (fun _ _ => rfl) (slot_eq k)

/-- Taking the entries of a key out of a map. -/
theorem look_without {K V : Type} [DecidableEq K] (m : std.collections.hash.map.HashMap K V) (k j : K) :
    look ⟨m.entries.filter fun e => decide (k ≠ e.1)⟩ j = if j = k then none else look m j := by
  unfold look
  rw [List.find?_filter]
  by_cases x : j = k
  · subst x
    simp only [ite_true,Option.map_eq_none_iff,List.find?_eq_none]
    intro e _
    by_cases y : j = e.1 <;> simp [y]
  · simp only [x,ite_false]
    congr 2
    funext e
    by_cases y : j = e.1
    · subst y; simp [Ne.symm x]
    · simp [y]

private theorem filtered {K V : Type} [DecidableEq K] (eq : K → K → Result Bool) (k : K) (same : ∀ x, eq k x = ok (decide (k = x))) (l : List (K × V)) :
    l.foldrM (fun e es => do let b ← eq k e.1; ok (if b then es else e :: es)) [] = ok (l.filter fun e => decide (k ≠ e.1)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldrM_cons,ih]
    by_cases x : k = e.1
    · rw [List.filter_cons_of_neg (by simp [x])]
      simp only [bind_ok,same]
      simp [x]
    · rw [List.filter_cons_of_pos (by simp [x])]
      simp only [bind_ok,same]
      simp [x]

theorem removed (m : std.collections.hash.map.HashMap GotTarget IpltSlotId) (k : GotTarget) {S H : Type} {a b c d} :
    ∃ m', std.collections.hash.map.HashMap.remove (S := S) (Clause2_Hasher := H) a b c (core.borrow.Borrow.Blanket GotTarget) d bald_got_key.GotTarget.Insts.CoreCmpEq m k = ok (look m k,m') ∧
      ∀ j, look m' j = if j = k then none else look m j := by
  refine ⟨_,?_,look_without m k⟩
  simp only [std.collections.hash.map.HashMap.remove,searched,bind_ok,core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow]
  erw [filtered bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq k (target_eq k) m.entries]
  simp only [bind_ok]

theorem inserted {K V : Type} [DecidableEq K] (eq : core.cmp.Eq K) (m : std.collections.hash.map.HashMap K V) (k : K) (v : V)
    (same : ∀ x, eq.partialEqInst.eq k x = ok (decide (k = x))) {S H : Type} {b c} :
    ∃ m', std.collections.hash.map.HashMap.insert (S := S) (Clause2_Hasher := H) eq b c m k v = ok (look m k,m') ∧
      ∀ j, look m' j = if j = k then some v else look m j := by
  refine ⟨⟨(k,v) :: m.entries.filter fun e => decide (k ≠ e.1)⟩,?_,fun j => ?_⟩
  · have old : std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok (look m k) :=
      std.collections.hash.map.HashMap.get.spec _ _ m k id (fun _ _ => rfl) same
    simp only [std.collections.hash.map.HashMap.insert,old,bind_ok]
    erw [filtered _ k same m.entries]
    simp only [bind_ok]
  · have := look_push ⟨m.entries.filter fun e => decide (k ≠ e.1)⟩ k j v
    rw [this,look_without]
    split <;> rfl

/-- What `split_direct_slots` knows after some names: each has a slot, which is its own among them. -/
structure Split (Same : GotTarget → GotTarget → Prop) (t : IpltTable) (owners : std.collections.hash.map.HashMap IpltSlotId GotTarget) (done : List GotTarget) : Prop where
  stubs : Stubs Same t
  seen : ∀ k ∈ done, ∃ s, look t.slots k = some s ∧ look owners s = some k
  back : ∀ s k, look owners s = some k → look t.slots k = some s

/-- Writing one key of the table. -/
theorem key_written (v : alloc.vec.Vec GotTarget) (i : Std.Usize) (inside : i.val < v.val.length) :
    ∃ x put, alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice GotTarget) v i = ok (x,put) ∧ ∀ k, (put k).val = v.val.set i.val k := by
  obtain ⟨⟨x,put⟩,write,_,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v.slice i inside)
  refine ⟨x,fun k => ⟨v.slice.set i k⟩,?_,fun k => ?_⟩
  · simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,write]
    erw [bind_tc_ok]
    rfl
  · exact Slice.set_val_eq ..

private theorem round {Same : GotTarget → GotTarget → Prop} (refl : ∀ k, Same k k) (symm : ∀ {a b}, Same a b → Same b a) (trans : ∀ {a b c}, Same a b → Same b c → Same a c)
    {t : IpltTable} {owners done} (h : Split Same t owners done) (target : GotTarget) (has : look t.slots target ≠ none) (few : t.keys.val.length < 2^32-1)
    {it after : core.slice.iter.Iter GotTarget} (next : core.slice.iter.IteratorSliceIter.next it = ok (some target,after)) :
    ∃ u owners', split_direct_slots_loop.body it t.slots t.keys t.canonical t.resolver_words owners = ok (.cont (after,u.slots,u.keys,u.canonical,u.resolver_words,owners')) ∧
      Split Same u owners' (done ++ [target]) ∧ u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words ∧ u.keys.val.length ≤ t.keys.val.length+1 ∧
      ∀ k, look u.slots k = none ↔ look t.slots k = none := by
  obtain ⟨slot,at_⟩ := Option.ne_none_iff_exists'.1 has
  unfold split_direct_slots_loop.body
  simp only [next,bind_ok,uncurry,std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index,searched,at_,std.collections.hash.map.HashMap.get,slot_searched]
  cases own : look owners slot with
  | none =>
    obtain ⟨more,put,now⟩ := inserted bald_iplt_table.IpltSlotId.Insts.CoreCmpEq owners slot target (slot_eq slot) (S := rustc_hash.FxBuildHasher) (H := rustc_hash.FxHasher)
      (b := bald_iplt_table.IpltSlotId.Insts.CoreHashHash) (c := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
    refine ⟨t,more,by simp only [put,bind_ok,uncurry],⟨h.stubs,?_,?_⟩,rfl,rfl,by omega,fun _ => .rfl⟩
    · intro k mem
      rcases List.mem_append.1 mem with mem | mem
      · obtain ⟨s,a,b⟩ := h.seen k mem
        have : s ≠ slot := by rintro rfl; rw [own] at b; cases b
        exact ⟨s,a,by rw [now]; simp [this,b]⟩
      · obtain rfl := List.mem_singleton.1 mem
        exact ⟨slot,at_,by rw [now]; simp⟩
    · intro s k
      rw [now]
      split
      · rename_i e; subst e; rintro ⟨⟩; exact at_
      · exact h.back s k
  | some owner =>
    have raw : bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq owner target = ok (decide (owner = target)) := target_eq _ _
    simp only [raw,bind_ok]
    by_cases same : owner = target
    · subst same
      refine ⟨t,owners,by simp,⟨h.stubs,?_,h.back⟩,rfl,rfl,by omega,fun _ => .rfl⟩
      intro k mem
      rcases List.mem_append.1 mem with mem | mem
      · exact h.seen k mem
      · obtain rfl := List.mem_singleton.1 mem
        exact ⟨slot,at_,own⟩
    · have mine := h.back _ _ own
      obtain ⟨j,key,like⟩ := h.stubs.right _ _ at_
      obtain ⟨j',key',like'⟩ := h.stubs.right _ _ mine
      obtain rfl : j = j' := by rw [key] at key'; exact Option.some.inj key'
      have inside := (List.getElem?_eq_some_iff.1 key).1
      obtain ⟨i,index,iv⟩ : ∃ i, IpltSlotId.index slot = ok i ∧ i.val = slot.val := Straight.result (by
        unfold IpltSlotId.index
        step*)
      obtain ⟨x,put,write,wrote⟩ := key_written t.keys i (by omega)
      obtain ⟨m,drop,left⟩ := removed t.slots target (S := rustc_hash.FxBuildHasher) (H := rustc_hash.FxHasher) (a := bald_got_key.GotTarget.Insts.CoreCmpEq) (b := bald_got_key.GotTarget.Insts.CoreHashHash) (c := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) (d := bald_got_key.GotTarget.Insts.CoreHashHash)
      let mid : IpltTable := ⟨m,put owner,t.canonical,t.resolver_words⟩
      have keys : mid.keys.val = t.keys.val.set slot.val owner := by simp only [mid,wrote,iv]
      have size : mid.keys.val.length = t.keys.val.length := by rw [keys,List.length_set]
      have stubs : Stubs Same mid := by
        constructor
        · intro n k at'
          rw [keys] at at'
          simp only [mid,left]
          by_cases e : n = slot.val
          · subst e
            rw [List.getElem?_set_self inside] at at'
            obtain rfl := Option.some.inj at'
            exact ⟨slot,by simp [same,mine],rfl⟩
          · rw [List.getElem?_set_ne (Ne.symm e)] at at'
            obtain ⟨s,a,b⟩ := h.stubs.own n k at'
            have : k ≠ target := by
              rintro rfl
              rw [at_] at a
              exact e (by rw [← b,Option.some.inj a])
            exact ⟨s,by simp [this,a],b⟩
        · intro k s
          simp only [mid,left]
          split
          · rintro ⟨⟩
          · intro a
            obtain ⟨l,b,c⟩ := h.stubs.right k s a
            show ∃ j, mid.keys.val[s.val]? = _ ∧ _
            rw [keys]
            by_cases e : s.val = slot.val
            · rw [e] at b ⊢
              obtain rfl : j = l := by rw [key] at b; exact Option.some.inj b
              exact ⟨owner,List.getElem?_set_self inside,trans c (symm like')⟩
            · exact ⟨l,by rw [List.getElem?_set_ne (Ne.symm e)]; exact b,c⟩
      obtain ⟨u,add,good,now,new,ca,re⟩ := added refl stubs target (by omega)
      have gone : look mid.slots target = none := by simp [mid,left]
      have value : (⟨BitVec.ofNat 32 mid.keys.val.length⟩ : Std.U32).val = t.keys.val.length := by
        show (BitVec.ofNat 32 _).toNat = _
        rw [BitVec.toNat_ofNat,size]; exact Nat.mod_eq_of_lt (by omega)
      have fresh : look u.slots target = some ⟨BitVec.ofNat 32 mid.keys.val.length⟩ := by rw [now]; simp [gone]
      have old : ∀ k, k ≠ target → look u.slots k = look t.slots k := fun k ne => by rw [now]; simp [ne,mid,left]
      obtain ⟨more,insert,then_⟩ := inserted bald_iplt_table.IpltSlotId.Insts.CoreCmpEq owners ⟨BitVec.ofNat 32 mid.keys.val.length⟩ target (slot_eq _)
        (S := rustc_hash.FxBuildHasher) (H := rustc_hash.FxHasher) (b := bald_iplt_table.IpltSlotId.Insts.CoreHashHash) (c := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
      refine ⟨u,more,?_,⟨good,?_,?_⟩,ca,re,by rw [new]; simp [gone,size],?_⟩
      · have add' : IpltTable.try_add ⟨m,put owner,t.canonical,t.resolver_words⟩ target = ok (true,u) := add
        simp only [same,decide_false,index,write,drop,bind_ok,Bool.false_eq_true,ite_false,uncurry,add',ite_true,fresh,insert]
      · intro k mem
        by_cases e : k = target
        · subst e
          exact ⟨_,fresh,by rw [then_]; simp⟩
        · have mem : k ∈ done := by simpa [e] using mem
          obtain ⟨s,a,b⟩ := h.seen k mem
          obtain ⟨_,c,_⟩ := h.stubs.right _ _ a
          have small := (List.getElem?_eq_some_iff.1 c).1
          have : s ≠ ⟨BitVec.ofNat 32 mid.keys.val.length⟩ := by rintro rfl; omega
          exact ⟨s,by rw [old k e,a],by rw [then_]; simp [this,b]⟩
      · intro s k
        rw [then_]
        split
        · rename_i e; subst e; rintro ⟨⟩; exact fresh
        · intro a
          have b := h.back s k a
          have : k ≠ target := by
            rintro rfl
            rw [at_] at b
            obtain rfl := Option.some.inj b
            rw [own] at a
            exact same (Option.some.inj a)
          rw [old k this,b]
      · intro k
        by_cases e : k = target
        · subst e; simp [fresh,at_]
        · rw [old k e]

/-- Names of the table that have one slot when each slot has one name. -/
private theorem alone {Same : GotTarget → GotTarget → Prop} {t : IpltTable} (h : Stubs Same t) (even : t.slots.entries.length = t.keys.val.length)
    {a b : GotTarget} {s : IpltSlotId} (x : look t.slots a = some s) (y : look t.slots b = some s) : a = b := by
  have distinct : t.keys.val.Nodup := by
    rw [List.nodup_iff_getElem?_ne_getElem?]
    intro i j lt inside eq
    obtain ⟨k,at_⟩ : ∃ k, t.keys.val[i]? = some k := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨s,l,m⟩ := h.own i k at_
    obtain ⟨s',l',m'⟩ := h.own j k (eq ▸ at_)
    rw [l] at l'
    obtain rfl := Option.some.inj l'
    omega
  have listed {k s} (z : look t.slots k = some s) : k ∈ t.slots.entries.map (·.1) := by
    obtain ⟨e,f,_⟩ := Option.map_eq_some_iff.1 z
    have := List.find?_some f
    rw [decide_eq_true_iff] at this
    exact this ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some f)
  have sub : t.keys.val ⊆ t.slots.entries.map (·.1) := by
    intro k mem
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.1 mem
    obtain ⟨s,l,_⟩ := h.own i k at_
    exact listed l
  have perm := (distinct.subperm sub).perm_of_length_le (by simp [even])
  have own {k} (z : look t.slots k = some s) : t.keys.val[s.val]? = some k := by
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.1 (perm.mem_iff.2 (listed z))
    obtain ⟨s',l,rfl⟩ := h.own i k at_
    rw [z] at l
    obtain rfl := Option.some.inj l
    exact at_
  exact Option.some.inj ((own x).symm.trans (own y))

/-- After `split_direct_slots`, two names whose addresses are taken have two slots, and every name still has one. -/
theorem split {Same : GotTarget → GotTarget → Prop} (refl : ∀ k, Same k k) (symm : ∀ {a b}, Same a b → Same b a) (trans : ∀ {a b c}, Same a b → Same b c → Same a c)
    {t : IpltTable} (h : Stubs Same t) (ordered : Slice GotTarget) (all : ∀ k ∈ ordered.val, look t.slots k ≠ none)
    (few : t.keys.val.length + ordered.val.length < 2^32) (size : t.slots.entries.length ≤ Std.Usize.max) :
    ∃ u, split_direct_slots t ordered = ok (true,u) ∧ Stubs Same u ∧ (∀ a ∈ ordered.val, ∀ b ∈ ordered.val, look u.slots a = look u.slots b → a = b) ∧
      (∀ k, look u.slots k = none ↔ look t.slots k = none) ∧ u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words := by
  unfold split_direct_slots
  by_cases short : Slice.len ordered < 2#usize
  · refine ⟨t,by simp only [short,ite_true],h,?_,fun _ => .rfl,rfl,rfl⟩
    intro a x b y _
    have : ordered.val.length < 2 := by simpa using short
    obtain ⟨i,x⟩ := List.mem_iff_getElem?.1 x
    obtain ⟨j,y⟩ := List.mem_iff_getElem?.1 y
    have := (List.getElem?_eq_some_iff.1 x).1
    have := (List.getElem?_eq_some_iff.1 y).1
    obtain rfl : i = j := by omega
    exact Option.some.inj (x.symm.trans y)
  simp only [short,ite_false,std.collections.hash.map.HashMap.len,size,↓reduceDIte,bind_ok]
  split
  · rename_i even
    have even : t.slots.entries.length = t.keys.val.length := by
      have := congrArg UScalar.val even
      simpa using this
    refine ⟨t,rfl,h,?_,fun _ => .rfl,rfl,rfl⟩
    intro a x b _ e
    obtain ⟨s,l⟩ := Option.ne_none_iff_exists'.1 (all a x)
    exact alone h even l (e ▸ l)
  · simp only [std.collections.hash.map.HashMapKVSGlobal.with_capacity_and_hasher,rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault.default,bind_ok,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    let I : Nat → _ → Prop := fun n (x : core.slice.iter.Iter GotTarget × std.collections.hash.map.HashMap GotTarget IpltSlotId × alloc.vec.Vec GotTarget × std.collections.hash.set.HashSet GotTarget × std.collections.hash.set.HashSet GotTarget × std.collections.hash.map.HashMap IpltSlotId GotTarget) =>
      ∃ u owners, x = (⟨ordered,n⟩,u.slots,u.keys,u.canonical,u.resolver_words,owners) ∧ Split Same u owners (ordered.val.take n) ∧ u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words ∧
        u.keys.val.length ≤ t.keys.val.length + n ∧ ∀ k, look u.slots k = none ↔ look t.slots k = none
    obtain ⟨r,run,u,rfl,own,ca,re,names⟩ := LoopRun.run (fun (x : core.slice.iter.Iter GotTarget × std.collections.hash.map.HashMap GotTarget IpltSlotId × alloc.vec.Vec GotTarget × std.collections.hash.set.HashSet GotTarget × std.collections.hash.set.HashSet GotTarget × std.collections.hash.map.HashMap IpltSlotId GotTarget) => split_direct_slots_loop.body x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2)
      ordered.val.length I (fun r => ∃ u, r = (u,none) ∧ (∃ owners, Split Same u owners ordered.val) ∧ u.canonical = t.canonical ∧ u.resolver_words = t.resolver_words ∧ ∀ k, look u.slots k = none ↔ look t.slots k = none) (by
        rintro n _ ⟨u,owners,rfl,sp,ca,re,len,names⟩
        dsimp only
        cases d : ordered.val.drop n with
        | nil =>
          refine .inr ⟨(u,none),?_,u,rfl,⟨owners,?_⟩,ca,re,names⟩
          · simp only [split_direct_slots_loop.body,LoopRounds.noItem ordered n d,bind_ok,uncurry]
          · rwa [List.take_of_length_le (List.drop_eq_nil_iff.1 d)] at sp
        | cons k ks =>
          obtain ⟨next,_,mem⟩ := LoopRounds.item ordered n k ks d
          have inside : n < ordered.val.length := by
            by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at d; cases d
          obtain ⟨w,owners',run,sp',ca',re',len',names'⟩ := round refl symm trans sp k (fun x => all k mem ((names k).1 x)) (by omega) next
          refine .inl ⟨_,run,inside,w,owners',rfl,?_,ca'.trans ca,re'.trans re,by omega,fun k => (names' k).trans (names k)⟩
          have : ordered.val.take (n+1) = ordered.val.take n ++ [k] := by
            rw [List.take_add_one]
            rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at d
            simp [List.getElem?_eq_getElem inside,d.1]
          rwa [this])
      0 (⟨ordered,0⟩,t.slots,t.keys,t.canonical,t.resolver_words,⟨[]⟩) ⟨t,_,rfl,⟨h,by simp,by simp [look]⟩,rfl,rfl,by omega,fun _ => .rfl⟩
    refine ⟨u,?_,own.choose_spec.stubs,?_,names,ca,re⟩
    · unfold split_direct_slots_loop
      erw [run]
      simp
    · obtain ⟨owners,sp⟩ := own
      intro a x b y e
      obtain ⟨s,l,m⟩ := sp.seen a x
      obtain ⟨s',l',m'⟩ := sp.seen b y
      rw [l,l'] at e
      obtain rfl := Option.some.inj e
      exact Option.some.inj (m.symm.trans m')

/-- `retain_direct` keeps the names whose address is that of their stub, and changes nothing else. -/
theorem retained (t : IpltTable) (direct : std.collections.hash.set.HashSet GotTarget) (first : t.canonical.keys = []) :
    ∃ u, retain_direct t direct = ok u ∧ u.canonical.keys = direct.keys ∧ u.slots = t.slots ∧ u.keys = t.keys ∧ u.resolver_words = t.resolver_words := by
  unfold retain_direct
  simp only [std.collections.hash.set.HashSet.is_empty,bind_ok,first,List.isEmpty_nil]
  split
  · rename_i none
    exact ⟨t,rfl,by rw [first]; exact (List.isEmpty_iff.1 none).symm,rfl,rfl,rfl⟩
  · exact ⟨{t with canonical := direct},by simp,rfl,rfl,rfl,rfl⟩

#print axioms added
#print axioms split
#print axioms retained
end IfuncSlots
