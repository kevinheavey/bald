import LayoutImportFlags
import LoopRounds
import MapLooks
import ParLaws
import PartialLoop
import Straight

/-! LLD's order of the dynamic symbols: the same symbols, each once, whatever the ranks are. The first places go to the ranked ones. -/
open Aeneas Aeneas.Std Result
open bald_layout_import_flags
open bald_input_types (GlobalId)
open PartialLoop (Gives next_element pushed bound)
open core.iter.traits.iterator (Iterator.Yields)
namespace RankedOrder

/-- `flatten` leaves out the empty items. -/
theorem flattened {I T : Type} {it : core.iter.traits.iterator.Iterator I (Option T)} {i : I} {os : List (Option T)} (yields : it.Yields i os) :
    (core.iter.traits.iterator.IteratorFlatten it (core.iter.traits.collect.IntoIteratorOption T) (core.iter.traits.iterator.IteratorIntoIterOption T)).Yields
      ⟨some i,none⟩ (os.filterMap id) := by
  induction yields with
  | @nil s t stop =>
    refine .nil (t := ⟨none,none⟩) ?_
    simp only [core.iter.adapters.flatten.Flatten.next]
    rw [core.iter.adapters.flatten.FlatMap.finish _ _ _ s t _ stop]
    simp
  | @cons s t o os step _ ih =>
    cases o with
    | none =>
      simp only [List.filterMap_cons,id]
      refine ih.same ?_
      simp only [core.iter.adapters.flatten.Flatten.next]
      rw [core.iter.adapters.flatten.FlatMap.mapNext _ _ _ s t _ () none none ⟨none⟩ step rfl rfl,
        core.iter.adapters.flatten.FlatMap.skipEmpty _ _ _ _ _ _ ⟨none⟩ rfl]
    | some x =>
      simp only [List.filterMap_cons,id]
      refine .cons (t := ⟨some t,some ⟨none⟩⟩) ?_ (ih.same ?_)
      · simp only [core.iter.adapters.flatten.Flatten.next]
        rw [core.iter.adapters.flatten.FlatMap.mapNext _ _ _ s t _ () (some x) (some x) ⟨some x⟩ step rfl rfl,
          core.iter.adapters.flatten.FlatMap.yieldItem _ _ _ _ _ _ ⟨none⟩ x rfl]
        simp
      · simp only [core.iter.adapters.flatten.Flatten.next]
        rw [core.iter.adapters.flatten.FlatMap.skipEmpty _ _ _ _ _ _ ⟨none⟩ rfl]

/-- As many ids as there are places replace all of them. -/
theorem refilled {T : Type} (inst : core.iter.traits.iterator.Iterator T GlobalId) (old : Slice GlobalId) (ids : T) (xs : List GlobalId)
    (yields : inst.Yields ids xs) (size : xs.length = old.val.length) :
    Gives (order.refill inst old ids) fun r => r.val = xs := by
  unfold order.refill order.refill_loop
  simp only [core.slice.Slice.iter_mut,core.iter.traits.iterator.Iterator.zip.trait_default_mut,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,bind_ok]
  refine Gives.step fun z ran => Gives.ret ?_
  show z.fst.slice.val = xs
  refine Gives.loops (inv := fun q => ∃ (done rest : List GlobalId), xs = done ++ rest ∧ q.1.fst = ⟨old,done.length⟩ ∧ inst.Yields q.1.snd rest ∧
      ∀ z, z.fst.slice.val.length = old.val.length → (q.2 z).fst.slice.val = done ++ z.fst.slice.val.drop done.length)
    (post := fun r => r.fst.slice.val = xs) ?_ ⟨[],xs,rfl,rfl,yields,by simp⟩ _ ran
  rintro ⟨⟨first,ids⟩,back⟩ ⟨done,rest,rfl,rfl,yields,back_⟩
  dsimp only at yields back_ ⊢
  unfold order.refill_loop.body
  simp only [List.length_append] at size
  cases yields with
  | nil stop =>
    have full : ¬ done.length < old.val.length := by simp at size; omega
    have none_ : core.slice.iter.IteratorIterMut.next (T := GlobalId) ⟨old,done.length⟩ = ok (none,⟨old,done.length⟩,fun it _ => it) := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_right (by simpa using full)]
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut,none_,bind_ok,uncurry]
    refine Gives.ret ?_
    dsimp only
    rw [back_ _ rfl,List.drop_of_length_le (by simp at size; dsimp only; omega)]
  | @cons _ ids' x rest step more =>
    have lt : done.length < old.val.length := by simp at size; omega
    obtain ⟨v,later,one,later_⟩ : ∃ v later, core.slice.iter.IteratorIterMut.next (T := GlobalId) ⟨old,done.length⟩ = ok (some v,⟨old,done.length+1⟩,later) ∧
        ∀ it x, later it (some x) = { it with slice := it.slice.setAtNat done.length x } := by
      unfold core.slice.iter.IteratorIterMut.next
      rw [dite_eq_left (by simpa using lt)]
      exact ⟨_,_,rfl,fun _ _ => rfl⟩
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next_mut,one,step,bind_ok,uncurry]
    refine Gives.ret ⟨done ++ [x],rest,by simp,by simp,more,fun z long => ?_⟩
    simp only [Option.map_some,later_]
    rw [back_ _ (by simpa [Slice.setAtNat] using long)]
    have : (z.fst.slice.setAtNat done.length x).val.drop done.length = x :: z.fst.slice.val.drop (done.length+1) := by
      simp only [Slice.setAtNat,Slice.from_val]
      rw [List.drop_eq_getElem_cons (by simp; omega),List.drop_set_of_lt (by omega)]
      simp
    simp [this]

theorem just {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

theorem chained {A U Item B : Type} (it : core.iter.traits.iterator.Iterator A Item) (into : core.iter.traits.collect.IntoIterator U Item B) (a : A) (u : U) (b : B)
    (h : into.into_iter u = ok b) : core.iter.traits.iterator.Iterator.chain.default it into a u = ok ⟨some a,b⟩ := by
  simp [core.iter.traits.iterator.Iterator.chain.default,h]

/-- Ranks of different symbols are different, as far as they are places. -/
def Apart (ranks : List Std.Usize) (l : List GlobalId) : Prop :=
  ∀ a ∈ l, ∀ b ∈ l, ∀ r : Std.Usize, ranks[UScalar.val (ty := .U32) a]? = some r → ranks[UScalar.val (ty := .U32) b]? = some r → r.val < ranks.length → a = b

theorem set_none (l : List (Option GlobalId)) (n : Nat) (x : GlobalId) (none_ : l[n]? = some none) :
    ((l.set n (some x)).filterMap id).Perm (x :: l.filterMap id) := by
  induction l generalizing n with
  | nil => simp at none_
  | cons a l ih =>
    cases n with
    | zero => obtain rfl : a = none := by simpa using none_
              simp
    | succ n =>
      have := ih n (by simpa using none_)
      cases a with
      | none => simpa using this
      | some a => simpa using (this.cons a).trans (List.Perm.swap x a _)

/-- The same symbols, each once. -/
theorem kept {F : Type} (f : core.ops.function.Fn F GlobalId Bool) (old : Slice GlobalId) (ranks : Slice Std.Usize) (defer : F)
    (distinct : old.val.Nodup) (apart : Apart ranks.val old.val) :
    Gives (order.ranked f old ranks defer) fun r => r.val.Perm old.val := by
  unfold order.ranked order.ranked_loop
  simp only [core.slice.Slice.iter,bind_ok]
  refine Gives.step fun blank blank_ => ?_
  obtain ⟨size,empty⟩ : blank.val.length = ranks.val.length ∧ ∀ x ∈ blank.val, x = none := by
    obtain ⟨v,run,v_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption bald_input_types.GlobalId.Insts.CoreCloneClone) none (Slice.len ranks)
      rfl)
    rw [run] at blank_
    obtain rfl : v = blank := by simpa using blank_
    exact ⟨by simp [v_],fun x h => by rw [v_.1] at h; exact List.eq_of_mem_replicate h⟩
  refine Gives.step fun ⟨slots,tail,deferred⟩ ran => ?_
  have all : (slots.val.filterMap id ++ tail.val ++ deferred.val).Perm old.val := by
    refine Gives.loops (inv := fun q => q.1.slice = old ∧ q.2.1.val.length = ranks.val.length ∧
        (q.2.1.val.filterMap id ++ q.2.2.1.val ++ q.2.2.2.val).Perm (old.val.take q.1.i) ∧
        ∀ (r : Nat) x, q.2.1.val[r]? = some (some x) → x ∈ old.val.take q.1.i ∧ ∃ w : Std.Usize, w.val = r ∧ ranks.val[UScalar.val (ty := .U32) x]? = some w)
      (post := fun q => (q.1.val.filterMap id ++ q.2.1.val ++ q.2.2.val).Perm old.val) ?_
      ⟨rfl,size,?_,?_⟩ _ ran
    · rintro ⟨it,slots,tail,deferred⟩ ⟨same,long,perm,held⟩
      dsimp only at same long perm held ⊢
      unfold order.ranked_loop.body
      refine Gives.step fun ⟨o,it'⟩ got => ?_
      obtain ⟨keeps,ends,more⟩ := next_element _ got
      dsimp only at keeps ends more
      cases o with
      | none =>
        refine Gives.ret ?_
        rw [List.take_of_length_le (same ▸ (ends rfl).1)] at perm
        exact perm
      | some g =>
        obtain ⟨at_,i_⟩ := more g rfl
        rw [same] at at_
        have mem : g ∈ old.val := List.mem_of_getElem? at_
        have next : old.val.take it'.i = old.val.take it.i ++ [g] := by rw [i_,List.take_add_one,at_]; rfl
        have fresh : g ∉ old.val.take it.i := by
          intro h
          have := (List.take_sublist it'.i old.val).nodup distinct
          rw [next] at this
          exact (List.nodup_append.1 this).2.2 g h g (by simp) rfl
        have older : ∀ x, x ∈ old.val.take it.i → x ∈ old.val.take it'.i := fun x h => by rw [next]; exact List.mem_append_left _ h
        have one_more {l : List GlobalId} (h : l.Perm (g :: (slots.val.filterMap id ++ tail.val ++ deferred.val))) : l.Perm (old.val.take it'.i) := by
          rw [next]
          exact h.trans ((perm.cons g).trans (List.perm_append_singleton g _).symm)
        refine Gives.step fun later _ => ?_
        cases later with
        | true =>
          refine Gives.step fun deferred' push => Gives.ret ⟨keeps.trans same,long,one_more ?_,fun r x h => ⟨older x (held r x h).1,(held r x h).2⟩⟩
          dsimp only
          rw [pushed _ push,← List.append_assoc]
          exact List.perm_append_singleton g _
        | false =>
          have to_tail : Gives (do let tail' ← alloc.vec.Vec.push tail g; ok (ControlFlow.cont (it',slots,tail',deferred)) : Result (ControlFlow _ (alloc.vec.Vec (Option GlobalId) × alloc.vec.Vec GlobalId × alloc.vec.Vec GlobalId))) fun r => match r with
              | ControlFlow.cont q => q.1.slice = old ∧ q.2.1.val.length = ranks.val.length ∧ (q.2.1.val.filterMap id ++ q.2.2.1.val ++ q.2.2.2.val).Perm (old.val.take q.1.i) ∧
                  ∀ (r : Nat) x, q.2.1.val[r]? = some (some x) → x ∈ old.val.take q.1.i ∧ ∃ w : Std.Usize, w.val = r ∧ ranks.val[UScalar.val (ty := .U32) x]? = some w
              | ControlFlow.done q => (q.1.val.filterMap id ++ q.2.1.val ++ q.2.2.val).Perm old.val := by
            refine Gives.step fun tail' push => Gives.ret ⟨keeps.trans same,long,one_more ?_,fun r x h => ⟨older x (held r x h).1,(held r x h).2⟩⟩
            rw [pushed _ push,← List.append_assoc]
            exact (List.perm_append_singleton g _).append_right _
          refine Gives.step fun i index_ => Gives.step fun o1 look => Gives.step fun o2 copy => ?_
          have i_g : i.val = UScalar.val (ty := .U32) g := by
            have : UScalar.cast .Usize g = i := by simpa [GlobalId.index,lift] using index_
            rw [← this]; simp
          have rank_ : o2 = ranks.val[UScalar.val (ty := .U32) g]? := by
            simp only [core.slice.Slice.get,core.slice.index.Usize.get,ok.injEq] at look
            have : o1 = o2 := by cases o1 <;> simpa [core.option.Option.copied] using copy
            rw [← this,← look,← i_g]; simp
          cases o2 with
          | none =>
            refine Gives.imp to_tail ?_
            rintro (q | q) h <;> exact h
          | some rank =>
            change Gives (if rank < alloc.vec.Vec.len slots then _ else _) _
            by_cases lt : rank < alloc.vec.Vec.len slots
            · rw [ite_eq_left lt]
              refine Gives.step fun ⟨was,put⟩ change => Gives.ret ?_
              obtain ⟨at_r,puts⟩ := PartialLoop.got_mut _ change
              dsimp only at at_r puts ⊢
              have small : rank.val < ranks.val.length := by rw [← long]; simpa using lt
              have free : was = none := by
                cases was with
                | none => rfl
                | some x =>
                  obtain ⟨hx,w,is,at_x⟩ := held rank.val x at_r
                  obtain rfl : w = rank := UScalar.eq_of_val_eq is
                  exact absurd (apart x (List.mem_of_mem_take hx) g mem w at_x rank_.symm small ▸ hx) fresh
              subst free
              refine ⟨keeps.trans same,by rw [puts]; simpa using long,one_more ?_,fun r x h => ?_⟩
              · rw [puts]
                exact ((set_none _ _ g at_r).append_right _).append_right _
              · rw [puts] at h
                by_cases y : r = rank.val
                · subst y
                  rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_r).1] at h
                  obtain rfl : g = x := by simpa using h
                  exact ⟨by rw [next]; simp,rank,rfl,rank_.symm⟩
                · rw [List.getElem?_set_ne (Ne.symm y)] at h
                  exact ⟨older x (held r x h).1,(held r x h).2⟩
            · rw [ite_eq_right lt]
              refine Gives.imp to_tail ?_
              rintro (q | q) h <;> exact h
    · have : blank.val.filterMap id = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro x h; rw [empty x h]; rfl
      simpa using this
    · intro r x h
      cases empty _ (List.mem_of_getElem? h)
  refine Gives.step fun ii into => ?_
  obtain rfl := just (α := alloc.vec.into_iter.IntoIter (Option GlobalId)) into
  refine Gives.step fun f flat => Gives.step fun c chain1 => Gives.step fun c1 chain2 => ?_
  obtain rfl := just flat
  obtain rfl := just ((chained _ _ _ _ tail rfl).symm.trans chain1)
  obtain rfl := just ((chained _ _ _ _ deferred rfl).symm.trans chain2)
  have yields := ((flattened (Iterator.Yields.ofVec slots)).chain (Iterator.Yields.ofVec tail)).chain (Iterator.Yields.ofVec deferred)
  exact Gives.imp (refilled _ old _ _ yields all.length_eq) fun r is => is ▸ all

/-- The symbol is the base version of its name (`name@`). -/
def Base (versions : std.collections.hash.map.HashMap GlobalId (alloc.vec.Vec Std.U8 × Bool)) (g : GlobalId) : Bool :=
  match MapLooks.look versions g with
  | some (version,default) => version.val.isEmpty && !default
  | none => false

def place (versions : std.collections.hash.map.HashMap GlobalId (alloc.vec.Vec Std.U8 × Bool)) (sysv : Bool) (g : GlobalId) : Nat :=
  if Base versions g = sysv then 1 else 0

/-- The base versions go first for the GNU hash table and last for the other one, and no symbol is lost. -/
theorem bases {S H : Type} (build : core.hash.BuildHasher S H) (exports : Slice GlobalId)
    (versions : std.collections.hash.map.HashMap GlobalId (alloc.vec.Vec Std.U8 × Bool)) (sysv : Bool) :
    Gives (order.base_order build exports versions sysv) fun r => r.val.Perm exports.val ∧ r.val.Pairwise fun a b => place versions sysv a ≤ place versions sysv b := by
  have based (g : GlobalId) : order.base_order.closure.Insts.CoreOpsFunctionFnTupleShared3GlobalIdBool.call build versions g = ok (Base versions g) := by
    unfold order.base_order.closure.Insts.CoreOpsFunctionFnTupleShared3GlobalIdBool.call
    refine (Straight.pass (MapLooks.found bald_input_types.GlobalId.Insts.CoreCmpEq versions g (fun _ => rfl)) _).trans ?_
    unfold Base
    cases MapLooks.look versions g with
    | none => rfl
    | some v =>
      obtain ⟨version,default⟩ := v
      change order.base_order.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4PairVecU8BoolBool.call_once build () (version,default) = _
      unfold order.base_order.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared4PairVecU8BoolBool.call_once
      simp only [alloc.vec.Vec.is_empty,bind_ok]
      cases h : version.val with
      | nil => simp [h,Shared0Bool.Insts.CoreOpsBitNotBool.not]
      | cons a l => simp [h]
  have called (g : GlobalId) : order.base_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5GlobalIdBool.call_mut build (versions,sysv) g =
      ok (decide (Base versions g = sysv),(versions,sysv)) := by
    unfold order.base_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5GlobalIdBool.call_mut
    exact Straight.pass (based g) _
  have order := ParLaws.order_nat (cmp := fun a b => do
      let (x,_) ← order.base_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5GlobalIdBool.call_mut build (versions,sysv) a
      let (y,_) ← order.base_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5GlobalIdBool.call_mut build (versions,sysv) b
      Bool.Insts.CoreCmpOrd.cmp x y) (xs := exports.val) (place versions sysv) (fun a _ b _ => by
    refine (Straight.pass (called a) _).trans ((Straight.pass (called b) _).trans ?_)
    unfold place
    by_cases x : Base versions a = sysv <;> by_cases y : Base versions b = sysv <;> simp only [x,y,decide_true,decide_false,ite_true,ite_false] <;> rfl)
  obtain ⟨out,sorts,is⟩ := ParLaws.stable_ok order
  intro out' ran
  have : out = out' := by simpa using sorts.symm.trans ran
  subst this
  refine ⟨is ▸ List.mergeSort_perm _ _,?_⟩
  rw [is]
  refine (ParLaws.mergeSort_ordered order.2.1 order.2.2).imp fun h => ?_
  simpa using h

/-- The assumptions can hold together: two symbols in the other order. -/
theorem swapped : Gives (order.ranked (T0 := Unit) ⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩
    (.from [0#u32,1#u32] (by simp; scalar_tac)) (.from [1#usize,0#usize] (by simp; scalar_tac)) ()) fun r => r.val.Perm [0#u32,1#u32] := by
  refine Gives.imp (kept _ _ _ _ (by simp) ?_) fun r h => by simpa using h
  intro a ha b hb r ra rb _
  simp only [Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at ha hb ra rb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at ra rb ⊢ <;> simp [← ra] at rb

#print axioms refilled
#print axioms kept
#print axioms bases
#print axioms swapped
end RankedOrder
