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

/-- The slot of a name as an index. -/
private theorem index_slot (s : IpltSlotId) : ∃ i, IpltSlotId.index s = ok i ∧ i.val = s.val := Straight.result (by
  unfold IpltSlotId.index
  step*)

private theorem took {l : List GotTarget} {n : Nat} {k : GotTarget} {ks : List GotTarget} (d : l.drop n = k :: ks) : n < l.length ∧ l.take (n+1) = l.take n ++ [k] := by
  have inside : n < l.length := by
    by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at d; cases d
  rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at d
  exact ⟨inside,by rw [List.take_add_one]; simp [List.getElem?_eq_getElem inside,d.1]⟩

/-- `mark_stubs` marks the slots of the names, and no others. -/
theorem marked (t : IpltTable) (direct : Slice GotTarget) (stubs : Slice Bool) (slots : ∀ k ∈ direct.val, ∃ s, look t.slots k = some s ∧ s.val < stubs.val.length) :
    ∃ r, mark_stubs t direct stubs = ok r ∧ r.val.length = stubs.val.length ∧
      ∀ i : Nat, r.val[i]? = some true ↔ stubs.val[i]? = some true ∨ ∃ k ∈ direct.val, ∃ s, look t.slots k = some s ∧ s.val = i := by
  let Q : Nat → Slice Bool → Prop := fun n r => r.val.length = stubs.val.length ∧
    ∀ i : Nat, r.val[i]? = some true ↔ stubs.val[i]? = some true ∨ ∃ k ∈ direct.val.take n, ∃ s, look t.slots k = some s ∧ s.val = i
  obtain ⟨r,run,q⟩ := LoopRun.run (fun (x : core.slice.iter.Iter GotTarget × Slice Bool) => mark_stubs_loop.body t x.1 x.2) direct.val.length
    (fun n x => ∃ r, x = (⟨direct,n⟩,r) ∧ Q n r) (Q direct.val.length) (by
      rintro n _ ⟨r,rfl,size,q⟩
      dsimp only
      cases d : direct.val.drop n with
      | nil =>
        refine .inr ⟨r,by simp only [mark_stubs_loop.body,LoopRounds.noItem direct n d,bind_ok,uncurry],size,?_⟩
        rwa [List.take_of_length_le (List.drop_eq_nil_iff.1 d),← List.take_length (l := direct.val)] at q
      | cons k ks =>
        obtain ⟨next,_,mem⟩ := LoopRounds.item direct n k ks d
        obtain ⟨inside,more⟩ := took d
        obtain ⟨s,at_,small⟩ := slots k mem
        obtain ⟨i,index,iv⟩ := index_slot s
        obtain ⟨w,write,wv⟩ := Straight.result (Slice.update_spec r i true (by show i.val < r.val.length; omega))
        refine .inl ⟨(⟨direct,n+1⟩,w),?_,inside,w,rfl,by rw [wv]; simp [size],fun j => ?_⟩
        · simp only [mark_stubs_loop.body,next,bind_ok,uncurry,std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index,std.collections.hash.map.HashMap.get,searched,at_,index,write]
        · rw [wv,more]
          simp only [Slice.set_val_eq,List.getElem?_set,List.mem_append,List.mem_singleton]
          by_cases e : i.val = j
          · subst e
            simp only [ite_true,show i.val < r.val.length by omega,true_iff]
            exact .inr ⟨k,.inr rfl,s,at_,iv.symm⟩
          · simp only [e,ite_false,q]
            constructor
            · rintro (x | ⟨a,m,b⟩)
              · exact .inl x
              · exact .inr ⟨a,.inl m,b⟩
            · rintro (x | ⟨a,m | rfl,b,l,v⟩)
              · exact .inl x
              · exact .inr ⟨a,m,b,l,v⟩
              · rw [at_] at l
                obtain rfl := Option.some.inj l
                exact absurd (iv.trans v) e)
    0 (⟨direct,0⟩,stubs) ⟨stubs,rfl,rfl,fun i => by simp⟩
  refine ⟨r,?_,q.1,by simpa using q.2⟩
  simp only [mark_stubs,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,mark_stubs_loop]
  exact run

/-- `share_stubs` adds the names whose slot is marked, and no others. -/
theorem stubs_shared (t : IpltTable) (names : Slice GotTarget) (stubs : Slice Bool) (canonical : std.collections.hash.set.HashSet GotTarget)
    (slots : ∀ k ∈ names.val, ∃ s, look t.slots k = some s ∧ s.val < stubs.val.length) :
    ∃ c, share_stubs t names stubs canonical = ok c ∧
      ∀ k, k ∈ c.keys ↔ k ∈ canonical.keys ∨ k ∈ names.val ∧ ∃ s, look t.slots k = some s ∧ stubs.val[s.val]? = some true := by
  let Q : Nat → std.collections.hash.set.HashSet GotTarget → Prop := fun n c =>
    ∀ k, k ∈ c.keys ↔ k ∈ canonical.keys ∨ k ∈ names.val.take n ∧ ∃ s, look t.slots k = some s ∧ stubs.val[s.val]? = some true
  obtain ⟨c,run,q⟩ := LoopRun.run (fun (x : core.slice.iter.Iter GotTarget × std.collections.hash.set.HashSet GotTarget) => share_stubs_loop.body t stubs x.1 x.2) names.val.length
    (fun n x => ∃ c, x = (⟨names,n⟩,c) ∧ Q n c) (Q names.val.length) (by
      rintro n _ ⟨c,rfl,q⟩
      dsimp only
      cases d : names.val.drop n with
      | nil =>
        refine .inr ⟨c,by simp only [share_stubs_loop.body,LoopRounds.noItem names n d,bind_ok,uncurry],?_⟩
        show ∀ k, _
        have := List.drop_eq_nil_iff.1 d
        rw [List.take_length]
        simpa only [Q,List.take_of_length_le this] using q
      | cons k ks =>
        obtain ⟨next,_,mem⟩ := LoopRounds.item names n k ks d
        obtain ⟨inside,more⟩ := took d
        obtain ⟨s,at_,small⟩ := slots k mem
        obtain ⟨i,index,iv⟩ := index_slot s
        obtain ⟨b,read,bv⟩ := Straight.result (Slice.index_usize_spec stubs i (by show i.val < stubs.val.length; omega))
        have flag : stubs.val[s.val]? = some b := by
          rw [← iv,List.getElem?_eq_getElem (by omega),bv]
        cases b with
        | false =>
          refine .inl ⟨(⟨names,n+1⟩,c),?_,inside,c,rfl,fun j => ?_⟩
          · simp only [share_stubs_loop.body,next,bind_ok,uncurry,std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index,std.collections.hash.map.HashMap.get,searched,at_,index,read,Bool.false_eq_true,ite_false]
          · rw [q j,more]
            simp only [List.mem_append,List.mem_singleton]
            constructor
            · rintro (x | ⟨m,x⟩)
              · exact .inl x
              · exact .inr ⟨.inl m,x⟩
            · rintro (x | ⟨m | rfl,u,l,x⟩)
              · exact .inl x
              · exact .inr ⟨m,u,l,x⟩
              · rw [at_] at l
                obtain rfl := Option.some.inj l
                rw [flag] at x; cases x
        | true =>
          have put := std.collections.hash.set.HashSet.insert.spec bald_got_key.GotTarget.Insts.CoreCmpEq c k (fun y => target_eq y k)
          refine .inl ⟨(⟨names,n+1⟩,(if k ∈ c.keys then c else ⟨k :: c.keys⟩ : std.collections.hash.set.HashSet GotTarget)),?_,inside,_,rfl,fun j => ?_⟩
          · simp only [share_stubs_loop.body,next,bind_ok,uncurry,std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index,std.collections.hash.map.HashMap.get,searched,at_,index,read,ite_true,put]
          · have new : j ∈ (if k ∈ c.keys then c else ⟨k :: c.keys⟩ : std.collections.hash.set.HashSet GotTarget).keys ↔ j = k ∨ j ∈ c.keys := by
              split
              · rename_i old
                exact ⟨.inr,fun x => x.elim (fun e => e ▸ old) id⟩
              · exact List.mem_cons
            rw [new,q j,more]
            simp only [List.mem_append,List.mem_singleton]
            constructor
            · rintro (rfl | x | ⟨m,x⟩)
              · exact .inr ⟨.inr rfl,s,at_,flag⟩
              · exact .inl x
              · exact .inr ⟨.inl m,x⟩
            · rintro (x | ⟨m | rfl,x⟩)
              · exact .inr (.inl x)
              · exact .inr (.inr ⟨m,x⟩)
              · exact .inl rfl)
    0 (⟨names,0⟩,canonical) ⟨canonical,rfl,fun k => by simp⟩
  refine ⟨c,?_,by simpa only [Q,List.take_length] using q⟩
  simp only [share_stubs,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,share_stubs_loop]
  exact run

/-- All names with one slot have the stub as their address, or none has. The names that code calls or whose address it computes have it. -/
theorem one_address (t : IpltTable) (direct names : Slice GotTarget) (stubs : Slice Bool) (canonical : std.collections.hash.set.HashSet GotTarget)
    (among : ∀ k ∈ direct.val, k ∈ names.val) (first : ∀ k ∈ canonical.keys, k ∈ direct.val)
    (slots : ∀ k ∈ names.val, ∃ s, look t.slots k = some s ∧ s.val < stubs.val.length) :
    ∃ c, (do let marks ← mark_stubs t direct stubs; share_stubs t names marks canonical) = ok c ∧ (∀ k ∈ direct.val, k ∈ c.keys) ∧
      ∀ a ∈ names.val, ∀ b ∈ names.val, look t.slots a = look t.slots b → (a ∈ c.keys ↔ b ∈ c.keys) := by
  obtain ⟨m,mark,size,marks⟩ := marked t direct stubs fun k x => slots k (among k x)
  obtain ⟨c,share,has⟩ := stubs_shared t names m canonical (by rw [size]; exact slots)
  have used : ∀ k ∈ direct.val, ∃ s, look t.slots k = some s ∧ m.val[s.val]? = some true := by
    intro k x
    obtain ⟨s,l,_⟩ := slots k (among k x)
    exact ⟨s,l,(marks _).2 (.inr ⟨k,x,s,l,rfl⟩)⟩
  have all : ∀ k ∈ names.val, k ∈ c.keys ↔ ∃ s, look t.slots k = some s ∧ m.val[s.val]? = some true := by
    intro k x
    rw [has]
    exact ⟨fun y => y.elim (fun z => used k (first k z)) (·.2),fun y => .inr ⟨x,y⟩⟩
  exact ⟨c,by simp only [mark,bind_ok,share],fun k x => (all k (among k x)).2 (used k x),fun a x b y e => by rw [all a x,all b y,e]⟩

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
#print axioms marked
#print axioms stubs_shared
#print axioms one_address
#print axioms retained
end IfuncSlots
