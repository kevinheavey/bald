import SegmentClaims
import LateRefs
import ParLaws

/-! What the references of a segment want, on the Rust that ships. `segment_wants` reads them in parallel, whatever the schedule. It
also gives each wanted member a place in a list, and the names of several archives that it defines. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen Claim)
namespace SegmentWants
open AppendRows ClaimRows SegmentClaims
open SeedNeeds (Table Entry)
open ServeStep (Member)
variable {σ : Type} [Foreign σ] [Calls σ]

/-! ## Lists -/

theorem each_cons {A B : Type} {f : A → Result B} {x : A} {xs : List A} {out : List B} (run : bald_par.each f (x :: xs) = ok out) :
    ∃ y ys, f x = ok y ∧ bald_par.each f xs = ok ys ∧ out = y :: ys := by
  obtain ⟨y,one,run⟩ := bound run
  obtain ⟨ys,rest,run⟩ := bound run
  exact ⟨y,ys,one,rest,(ok_inj run).symm⟩

theorem each_all {A B : Type} {f : A → Result B} : ∀ {xs : List A} {out : List B}, bald_par.each f xs = ok out → List.Forall₂ (fun x y => f x = ok y) xs out := by
  intro xs
  induction xs with
  | nil => intro out run; cases ok_inj (show ok [] = ok out from run); exact .nil
  | cons x xs ih =>
    intro out run
    obtain ⟨y,ys,one,rest,rfl⟩ := each_cons run
    exact .cons one (ih rest)

section
variable {M : Type} (members : core.ops.function.Fn M Std.Usize (Option Member)) (m : M)

/-! ## The references -/

abbrev wanting := bald_resolve_extract_speculate.segment_wants.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5QueueEntryOptionPairUsizeUsize.call members

theorem wanting_exact {t : Table} {flags : Slice Bool} {off : Std.Usize} {q : Entry} {o} (run : wanting members (t,flags) (off,q) = ok o) :
    (o = none ∧ (q.settled t = ok true ∨ q.settled t = ok false ∧ ∃ i : Std.Usize, q.target = ok i ∧ flags.val[i.val]? = some true)) ∨
      ∃ i, o = some (off,i) ∧ q.settled t = ok false ∧ q.target = ok i ∧ flags.val[i.val]? = some false := by
  unfold wanting bald_resolve_extract_speculate.segment_wants.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared5QueueEntryOptionPairUsizeUsize.call at run
  dsimp only at run
  obtain ⟨i,target,run⟩ := bound run
  obtain ⟨b,settled,run⟩ := bound run
  have target : q.target = ok i := target
  have settled : q.settled t = ok b := settled
  cases b with
  | true =>
    obtain ⟨b1,e,run⟩ := bound run
    cases ok_inj (show ok false = ok b1 from e)
    exact .inl ⟨(ok_inj run).symm,.inl settled⟩
  | false =>
    obtain ⟨b1,e,run⟩ := bound run
    rw [ite_eq_right (by decide)] at e
    obtain ⟨b2,look,e⟩ := bound e
    have on : flags.val[i.val]? = some b2 := by
      unfold Slice.index_usize at look
      split at look
      · simp at look
      · rename_i found
        exact (show flags.val[i.val]? = _ from found).trans (congrArg some (ok_inj look))
    cases b2 with
    | true =>
      have : b1 = false := by simpa using (ok_inj e).symm
      subst this
      exact .inl ⟨(ok_inj run).symm,.inr ⟨settled,i,target,on⟩⟩
    | false =>
      have : b1 = true := by simpa using (ok_inj e).symm
      subst this
      exact .inr ⟨i,(ok_inj run).symm,settled,target,on⟩

theorem picks_exact {t : Table} {flags : Slice Bool} : ∀ {seg : List Entry} {n : Nat} {nums ps}, bald_par.numbered n seg = ok nums →
    bald_par.kept (wanting members (t,flags)) nums = ok ps → Picks t flags n seg ps := by
  intro seg
  induction seg with
  | nil =>
    intro n nums ps num run
    cases ok_inj (show ok [] = ok nums from num)
    obtain ⟨ys,all,run⟩ := bound run
    cases ok_inj (show ok [] = ok ys from all)
    cases ok_inj run
    exact .nil
  | cons q seg ih =>
    intro n nums ps num run
    obtain ⟨off,at_,num⟩ := bound num
    obtain ⟨rest,more,num⟩ := bound num
    cases ok_inj num
    obtain ⟨ys,all,run⟩ := bound run
    obtain ⟨y,ys,one,others,rfl⟩ := each_cons all
    have tail := ih more (ps := ys.filterMap id) (by unfold bald_par.kept; rw [others]; simp)
    have place_ : off.val = n := by
      unfold bald_par.index at at_
      split at at_
      · rw [← ok_inj at_]; rfl
      · simp at at_
    have e := ok_inj run
    rcases wanting_exact members one with ⟨rfl,why⟩ | ⟨i,rfl,settled,target,off_⟩
    · rw [← e]; exact .skip why tail
    · rw [← e]; exact .pick place_ settled target off_ tail

/-! ## The places of the wanted members -/

/-- The member of each reference is in the list, at the place of the reference. No member is there twice. -/
structure Placed (wanted : List Std.Usize) (slots : List Std.Usize) (items : List (Std.Usize × Std.Usize)) : Prop where
  once : ∀ (i j : Nat) w, wanted[i]? = some w → wanted[j]? = some w → i = j
  there : List.Forall₂ (fun (s : Std.Usize) (x : Std.Usize × Std.Usize) => wanted[s.val]? = some x.2) slots items

private def found (seen : std.collections.hash.map.HashMap Std.Usize Std.Usize) (k : Std.Usize) : Option Std.Usize :=
  (seen.entries.find? fun e => decide (k = e.1)).map Prod.snd

theorem places_exact {items : alloc.vec.Vec (Std.Usize × Std.Usize)} {iter} {slots0 : alloc.vec.Vec Std.Usize} (empty : slots0.val = []) (start : alloc.vec.IntoIteratorSharedVec.into_iter items = ok iter) {wanted slots}
    (run : bald_resolve_extract_speculate.segment_wants_loop iter ⟨[]⟩ (.new _) slots0 = ok (wanted,slots)) : Placed wanted.val slots.val items.val := by
  have begin_ : iter.i = 0 ∧ iter.slice.val = items.val := by
    unfold alloc.vec.IntoIteratorSharedVec.into_iter core.slice.Slice.iter at start
    cases ok_inj start
    exact ⟨rfl,by simp [alloc.vec.Vec.deref]⟩
  unfold bald_resolve_extract_speculate.segment_wants_loop at run
  refine PartialLoop.returns (inv := fun x : core.slice.iter.Iter (Std.Usize × Std.Usize) × _ × alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize => x.1.slice.val = items.val ∧ x.1.i ≤ items.val.length ∧
      (∀ k v, found x.2.1 k = some v → x.2.2.1.val[v.val]? = some k) ∧ (∀ (j : Nat) k, x.2.2.1.val[j]? = some k → ∃ v, found x.2.1 k = some v ∧ v.val = j) ∧
      List.Forall₂ (fun (s : Std.Usize) (y : Std.Usize × Std.Usize) => x.2.2.1.val[s.val]? = some y.2) x.2.2.2.val (items.val.take x.1.i))
    (post := fun y => Placed y.1.val y.2.val items.val) ?step ?start run
  case start => exact ⟨begin_.2,by rw [begin_.1]; omega,fun k v h => (by cases h),fun j k h => (by simp at h),by rw [begin_.1,empty]; exact .nil⟩
  clear run start begin_ empty
  rintro ⟨it,seen,wanted,slots⟩ r ⟨slice,inside,one_,two_,done⟩ step
  dsimp only at slice inside one_ two_ done step
  unfold bald_resolve_extract_speculate.segment_wants_loop.body at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
  obtain ⟨keeps,ends,gives⟩ := PartialLoop.next_element _ next
  dsimp only at keeps ends gives step
  cases o with
  | none =>
    cases ok_inj step
    have : items.val.take it.i = items.val := List.take_of_length_le (by have := (ends rfl).1; rw [slice] at this; omega)
    rw [this] at done
    refine ⟨fun i j w hi hj => ?_,done⟩
    obtain ⟨v,hv,rfl⟩ := two_ i w hi
    obtain ⟨v',hv',rfl⟩ := two_ j w hj
    rw [hv] at hv'
    cases hv'; rfl
  | some p =>
    obtain ⟨off,member⟩ := p
    obtain ⟨here,moved⟩ := gives _ rfl
    rw [slice] at here
    obtain ⟨e,put,entered,value,wrote⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec core.cmp.EqUsize seen member wanted.len (fun x => rfl)
    obtain ⟨⟨e',back⟩,h,step⟩ := bound step
    cases ok_inj (entered.symm.trans h)
    clear h
    obtain ⟨⟨slot,back'⟩,h,step⟩ := bound step
    have both := ok_inj (value.symm.trans h)
    clear h value entered
    have value : (found seen member).getD wanted.len = slot := congrArg Prod.fst both
    cases congrArg Prod.snd both
    clear both
    obtain ⟨wanted',grow,step⟩ := bound step
    obtain ⟨slots',push,step⟩ := bound step
    cases ok_inj step
    have slots_ := push_val push
    have lt := (List.getElem?_eq_some_iff.1 here).1
    have names (k : Std.Usize) : found ⟨(put slot).entries⟩ k = if k = member then some slot else found seen k := wrote slot k
    -- The list keeps what it has, and has this member at `slot`.
    have facts : wanted'.val[slot.val]? = some member ∧ (∀ (j : Nat) k, wanted.val[j]? = some k → wanted'.val[j]? = some k) ∧
        ∀ (j : Nat) k, wanted'.val[j]? = some k → wanted.val[j]? = some k ∨ k = member ∧ j = slot.val := by
      cases g : found seen member with
      | some v =>
        rw [g] at value
        cases (show v = slot from value)
        have old := one_ _ _ g
        have ne : ¬slot = wanted.len := fun h => by
          have := (List.getElem?_eq_some_iff.1 old).1
          rw [h] at this; simp at this
        rw [ite_eq_right ne] at grow
        cases ok_inj grow
        exact ⟨old,fun _ _ h => h,fun _ _ h => .inl h⟩
      | none =>
        rw [g] at value
        cases (show wanted.len = slot from value)
        rw [ite_eq_left rfl] at grow
        have w := push_val grow
        have len : wanted.len.val = wanted.val.length := by simp
        refine ⟨by rw [w,len]; simp,fun j k h => by rw [w]; exact List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1 ▸ h,fun j k h => ?_⟩
        rw [w] at h
        by_cases c : j < wanted.val.length
        · rw [List.getElem?_append_left c] at h; exact .inl h
        · rw [List.getElem?_append_right (by omega)] at h
          have z : j - wanted.val.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 h).1
            simp at this; omega
          rw [z] at h
          exact .inr ⟨by simpa using h.symm,by omega⟩
    obtain ⟨placed,keep_,new⟩ := facts
    refine ⟨keeps ▸ slice,by rw [moved]; omega,fun k v h => ?_,fun j k h => ?_,?_⟩
    · rw [names] at h
      split at h
      · rename_i e'; cases h; subst e'; exact placed
      · exact keep_ _ _ (one_ k v h)
    · rw [names]
      rcases new j k h with h | ⟨rfl,rfl⟩
      · by_cases c : k = member
        · subst c
          rw [ite_eq_left rfl]
          obtain ⟨v,hv,e'⟩ := two_ j k h
          rw [hv] at value
          cases (show v = slot from value)
          exact ⟨_,rfl,e'⟩
        · rw [ite_eq_right c]; exact two_ j k h
      · rw [ite_eq_left rfl]; exact ⟨slot,rfl,rfl⟩
    · dsimp only
      rw [slots_,moved,List.take_add_one,here]
      refine List.rel_append (done.imp fun _ _ h => keep_ _ _ h) (.cons placed .nil)

/-! ## The names of a member -/

theorem keys_snoc {t : Table} {s : Member} {rs ks} (h : Keys (σ := σ) t s rs ks) {r a} (one : Chosen.multi_names_at (σ := σ) t s r = ok a) : Keys (σ := σ) t s (rs ++ [r]) (ks ++ keys a) := by
  induction h with
  | nil => simpa using Keys.cons one .nil
  | cons h _ ih => rw [List.append_assoc]; exact .cons h ih

theorem names_exact {t : Table} {row : Member} {v} (run : Chosen.multi_names (σ := σ) t row = ok v) :
    ∃ rs : List Std.Usize, rs.map (·.val) = List.range (min row.1.val.length row.2.2.val.length) ∧ Keys (σ := σ) t row rs (v.val.map Prod.fst) := by
  obtain ⟨s,s1,s2⟩ := row
  unfold Chosen.multi_names at run
  obtain ⟨n,hn,run⟩ := bound run
  cases ok_inj hn
  have size : (core.cmp.impls.OrdUsize.min s.len s2.len).val = min s.val.length s2.val.length := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> simp_all [Slice.len]; omega
  unfold Chosen.multi_names_loop at run
  refine PartialLoop.returns (inv := fun x : core.ops.range.Range Std.Usize × alloc.vec.Vec (Std.Usize × Std.U8) => x.1.end = core.cmp.impls.OrdUsize.min s.len s2.len ∧ x.1.start.val ≤ x.1.end.val ∧
      ∃ rs : List Std.Usize, rs.map (·.val) = List.range x.1.start.val ∧ Keys (σ := σ) t (s,s1,s2) rs (x.2.val.map Prod.fst))
    (post := fun v => ∃ rs : List Std.Usize, rs.map (·.val) = List.range (min s.val.length s2.val.length) ∧ Keys (σ := σ) t (s,s1,s2) rs (v.val.map Prod.fst)) ?step ?start run
  case start => exact ⟨rfl,by simp,[],by simp,.nil⟩
  clear run
  rintro ⟨it,acc⟩ r ⟨last,le,rs,rows,keys_⟩ step
  dsimp only at last le rows keys_ step
  unfold Chosen.multi_names_loop.body at step
  obtain ⟨⟨o,it'⟩,next,step⟩ := bound step
  have what := LateRefs.next_exact next
  cases o with
  | none =>
    cases ok_inj step
    refine ⟨rs,?_,keys_⟩
    rw [rows]
    have := what.1
    rw [show it.start.val = min s.val.length s2.val.length by rw [last,size] at *; omega]
  | some i =>
    obtain ⟨rfl,lt,moved,same⟩ := what
    obtain ⟨a,names_,step⟩ := bound step
    obtain ⟨x,hx,step⟩ := bound step
    obtain ⟨y,hy,step⟩ := bound step
    obtain ⟨acc1,first,step⟩ := bound step
    have pair : a.val = [x,y] := by
      unfold Std.Array.index_usize at hx hy
      have two : a.val.length = 2 := by simp
      obtain ⟨u,v,e⟩ := List.length_eq_two.1 two
      simp [e] at hx hy
      rw [e,hx,hy]
    have one : acc1.val.map Prod.fst = acc.val.map Prod.fst ++ x.toList.map Prod.fst := by
      cases x with
      | none => cases ok_inj first; simp
      | some x => rw [push_val first]; simp
    have done : ∃ acc2 : alloc.vec.Vec (Std.Usize × Std.U8), r = .cont (it',acc2) ∧ acc2.val.map Prod.fst = acc.val.map Prod.fst ++ keys a := by
      unfold keys
      rw [pair]
      cases y with
      | none => exact ⟨acc1,(ok_inj step).symm,by rw [one]; cases x <;> rfl⟩
      | some y =>
        obtain ⟨acc2,second,step⟩ := bound step
        exact ⟨acc2,(ok_inj step).symm,by rw [push_val second,List.map_append,one]; cases x <;> simp⟩
    obtain ⟨acc2,rfl,all⟩ := done
    refine ⟨same.trans last,by rw [moved,same]; omega,rs ++ [it.start],?_,?_⟩
    · rw [List.map_append,rows,moved,List.range_succ]; rfl
    · show Keys t _ _ (acc2.val.map Prod.fst)
      rw [all]
      exact keys_snoc keys_ names_

/-- **What `segment_wants` returns**, for every way to run it. -/
theorem wants_exact {par : bald_par.Par} {seg : Slice Entry} {flags : Slice Bool} {t : Table} {w} (run : bald_resolve_extract_speculate.segment_wants (σ := σ) members par seg flags t m = ok w) :
    Picks t flags 0 seg.val w.tentative.val ∧ Placed w.members.val w.slots.val w.tentative.val ∧
      List.Forall₂ (fun i (ns : alloc.vec.Vec (Std.Usize × Std.U8)) => NamesOf (σ := σ) members m t i (ns.val.map Prod.fst)) w.members.val w.names.val := by
  unfold bald_resolve_extract_speculate.segment_wants at run
  obtain ⟨i,h,run⟩ := bound run
  cases ok_inj (show ok (⟨par,seg⟩ : rayon.slice.Iter Entry) = ok i from h)
  obtain ⟨e,h,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨par,seg⟩⟩ : rayon.iter.enumerate.Enumerate (rayon.slice.Iter Entry)) = ok e from h)
  obtain ⟨ml,h,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨⟨par,seg⟩⟩⟩ : rayon.iter.len.MinLen (rayon.iter.enumerate.Enumerate (rayon.slice.Iter Entry))) = ok ml from h)
  obtain ⟨fm,h,run⟩ := bound run
  cases ok_inj h
  obtain ⟨tentative,collected,run⟩ := bound run
  obtain ⟨seen,h,run⟩ := bound run
  cases ok_inj (show ok (⟨[]⟩ : std.collections.hash.map.HashMap Std.Usize Std.Usize) = ok seen from h)
  obtain ⟨iter,start,run⟩ := bound run
  obtain ⟨⟨wanted,slots⟩,looped,run⟩ := bound run
  obtain ⟨i2,h,run⟩ := bound run
  cases ok_inj (show ok (⟨par,wanted.slice⟩ : rayon.slice.Iter Std.Usize) = ok i2 from h)
  obtain ⟨ml1,h,run⟩ := bound run
  cases ok_inj (show ok (⟨⟨par,wanted.slice⟩⟩ : rayon.iter.len.MinLen (rayon.slice.Iter Std.Usize)) = ok ml1 from h)
  obtain ⟨mp,h,run⟩ := bound run
  cases ok_inj h
  obtain ⟨names,mapped,run⟩ := bound run
  cases ok_inj run
  obtain ⟨nums,num,_,_⟩ := ParLaws.numbered_ok seg.val 0 (by have := seg.property; omega)
  refine ⟨picks_exact members num (ParLaws.collect_filter_map (ParLaws.gives_enumerate (inst := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Entry) (ParLaws.gives_iter par seg) num) _ _ collected),
    places_exact rfl start looped,?_⟩
  have all := each_all (ParLaws.collect_map (ParLaws.gives_iter par wanted.slice) _ _ mapped)
  refine all.imp fun i ns one => ?_
  replace one := show bald_resolve_extract_speculate.segment_wants.closure_1.Insts.CoreOpsFunctionFnTupleShared5UsizeVecPairUsizeU8.call members (m,t) i = ok ns from one
  unfold bald_resolve_extract_speculate.segment_wants.closure_1.Insts.CoreOpsFunctionFnTupleShared5UsizeVecPairUsizeU8.call at one
  obtain ⟨o,call,one⟩ := bound one
  refine ⟨o,call,?_⟩
  cases o with
  | none => cases ok_inj one; rfl
  | some row => exact names_exact one
#print axioms wants_exact
end
end SegmentWants
