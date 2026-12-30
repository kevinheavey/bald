import MachoDylibPlan
import MachoLinkInputs
import LoopRounds
import Straight
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.String.Basic

/-! Bald searches the libraries that others only pass on in the order of the Lean linker. -/
open Aeneas Aeneas.Std Result bald_macho_dylib_plan
open MachoLink.Inputs (unseen levels bytes sorts)
namespace MachoSearchOrder
set_option linter.unusedSimpArgs false

attribute [local implicit_reducible] Str alloc.vec.into_iter.IntoIter

/-- An install name as Bald has it: its bytes. One that is too long for a slice has none. -/
def str (s : String) : Str :=
  let b := s.toByteArray.data.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8))
  if h : b.length ≤ Std.Usize.max then Slice.from b h else Slice.new _

def Fits (s : String) : Prop := s.toByteArray.data.size ≤ Std.Usize.max

theorem str_val {s : String} (h : Fits s) : (str s).val = s.toByteArray.data.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8)) := by
  unfold str; rw [dite_eq_left (by simpa [Fits] using h)]; exact Slice.from_val _ _

theorem borrowed {s : String} (h : Fits s) : alloc.string.String.Insts.CoreBorrowBorrowStr.borrow s = ok (str s) := by
  have h' : (s.toByteArray.data.toList.map (fun b => (⟨b.toBitVec⟩ : Std.U8))).length ≤ Std.Usize.max := by simpa [Fits] using h
  simp only [alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,str]
  rw [dite_eq_left h',dite_eq_left h']

theorem bytes_are {s : String} (h : Fits s) : (str s).val.map (·.val) = bytes s := by
  rw [str_val h,bytes,List.map_map]; rfl

theorem bytes_inj {a b : String} (h : bytes a = bytes b) : a = b := by
  have : a.toByteArray.data.toList = b.toByteArray.data.toList := List.map_injective_iff.mpr (fun x y e => UInt8.toNat_inj.mp e) h
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp this))

theorem str_inj {a b : String} (ha : Fits a) (hb : Fits b) : str a = str b ↔ a = b :=
  ⟨fun h => bytes_inj (by rw [← bytes_are ha,← bytes_are hb,h]),fun h => h ▸ rfl⟩

/-- What the maps of the search say, for the names in `ns`. `passes` has what each library passes on, by the names under which it was found. -/
structure Knows (lists : std.collections.hash.map.HashMap Str (Slice String)) (aliases : std.collections.hash.map.HashMap Str Str) (passes : List (String × List String)) (Named : String → Prop) : Prop where
  fits : ∀ s, Named s → Fits s
  lists : ∀ l, Named l → ∃ r, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq lists (str l) = ok r ∧
    List.Forall₂ (fun listed s => Fits listed ∧ Named s ∧ ∃ a, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq aliases (str listed) = ok a ∧
      a.getD (str listed) = str s) ((r.map (·.val)).getD []) ((passes.lookup l).getD [])

variable {lists : std.collections.hash.map.HashMap Str (Slice String)} {aliases : std.collections.hash.map.HashMap Str Str} {passes : List (String × List String)} {Named : String → Prop}

/-- The search has these names. -/
def Has (Named : String → Prop) (seen : std.collections.hash.set.HashSet Str) (ns : List String) : Prop := ∀ s, Named s → (str s ∈ seen.keys ↔ ns.contains s = true)

theorem entered (knows : Knows lists aliases passes Named) {seen : std.collections.hash.set.HashSet Str} {ns : List String} (has : Has Named seen ns) {s : String} (named : Named s) :
    ∃ seen', std.collections.hash.set.HashSet.insert (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) seen (str s) = ok (!ns.contains s,seen') ∧ Has Named seen' (s :: ns) := by
  classical
  have insert := std.collections.hash.set.HashSet.insert.spec (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) seen (str s) (fun y => rfl)
  have new : decide (str s ∉ seen.keys) = !ns.contains s := by rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq,has s named]; simp
  rw [new] at insert
  refine ⟨_,insert,?_⟩
  · intro t ht
    have same := str_inj (knows.fits t ht) (knows.fits s named)
    split
    · rename_i old
      rw [has t ht,List.contains_cons]
      by_cases e : t = s
      · subst e; have := (has t ht).mp old; simp at this; simp [this]
      · simp [e]
    · simp only [List.mem_cons,same,has t ht,List.contains_cons,Bool.or_eq_true,beq_iff_eq]

theorem unseen_same {a b : List String} (h : ∀ s, a.contains s = b.contains s) : ∀ ls, unseen a ls = unseen b ls
  | [] => rfl
  | l :: ls => by
    unfold unseen
    rw [h,unseen_same h ls,unseen_same (a := l :: a) (b := l :: b) (fun s => by simp only [List.contains_cons,h]) ls]

theorem unseen_mem {ls : List String} : ∀ {ns : List String} {s}, s ∈ unseen ns ls → s ∈ ls ∧ s ∉ ns := by
  induction ls with
  | nil => intro ns s h; simp [unseen] at h
  | cons l ls ih =>
    intro ns s h
    unfold unseen at h
    split at h
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩
    · rename_i new
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨List.mem_cons_self,by simpa using new⟩
      · exact ⟨List.mem_cons_of_mem _ (ih h).1,fun k => (ih h).2 (List.mem_cons_of_mem _ k)⟩

theorem unseen_once {ls : List String} : ∀ {ns : List String}, (unseen ns ls).Nodup := by
  induction ls with
  | nil => intro ns; simp [unseen]
  | cons l ls ih =>
    intro ns
    unfold unseen
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => (unseen_mem h).2 List.mem_cons_self,ih⟩

theorem unseen_append : ∀ (a b ns : List String), unseen ns (a ++ b) = unseen ns a ++ unseen (unseen ns a ++ ns) b
  | [], _, _ => rfl
  | l :: a, b, ns => by
    simp only [List.cons_append,unseen]
    split
    · exact unseen_append a b ns
    · rw [unseen_append a b,List.cons_append,List.cons_append]
      congr 2
      exact unseen_same (fun s => by simp [Bool.or_left_comm]) b


/-- **What one library passes on.** -/
theorem inner_is (knows : Knows lists aliases passes Named) (s : Slice String) {limit : Nat} (most : limit ≤ Std.Usize.max) :
    ∀ (os ls : List String) (i : Nat) (seen : std.collections.hash.set.HashSet Str) (next : alloc.vec.Vec Str) (ns done : List String), s.val.drop i = os →
      List.Forall₂ (fun listed s => Fits listed ∧ Named s ∧ ∃ a, std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq aliases (str listed) = ok a ∧
        a.getD (str listed) = str s) os ls → Has Named seen ns → next.val = done.map str → done.length + (unseen ns ls).length ≤ limit →
      ∃ seen' next', search.Search.order_loop0_loop0_loop0 ⟨s,i⟩ aliases seen next = ok (seen',next') ∧ next'.val = (done ++ unseen ns ls).map str ∧ Has Named seen' (unseen ns ls ++ ns)
  | [], _, i, seen, next, ns, done, left, .nil, has, are, _ => by
    refine ⟨seen,next,?_,by simpa [unseen] using are,by simpa [unseen] using has⟩
    rw [search.Search.order_loop0_loop0_loop0]
    exact LoopRounds.last (by simp only [search.Search.order_loop0_loop0_loop0.body,LoopRounds.noItem s i left,bind_ok,bind_tc_ok,uncurry])
  | o :: os, l :: ls, i, seen, next, ns, done, left, .cons ⟨fit,named,a,alias_,is⟩ rest, has, are, few => by
    obtain ⟨seen1,insert,has1⟩ := entered knows has named
    have out : s.val.drop (i+1) = os := by rw [← List.drop_drop,left]; rfl
    have is : core.option.Option.unwrap_or a (str o) = str l := by rw [← is]; cases a <;> rfl
    cases c : ns.contains l with
    | true =>
      have skip : unseen ns (l :: ls) = unseen ns ls := by simp only [unseen,c,ite_true]
      rw [c] at insert
      have same : ∀ t, (l :: ns).contains t = ns.contains t := fun t => by
        by_cases e : t = l
        · subst e; simpa using c
        · simp [e]
      rw [skip] at few ⊢
      obtain ⟨seen',next',run,names,has'⟩ := inner_is knows s most os ls (i+1) seen1 next ns done out rest (fun t ht => (has1 t ht).trans (by rw [same])) are few
      refine ⟨seen',next',?_,names,has'⟩
      rw [← run,search.Search.order_loop0_loop0_loop0,search.Search.order_loop0_loop0_loop0]
      exact LoopRounds.more (by simp only [search.Search.order_loop0_loop0_loop0.body,LoopRounds.item s i o os left,alloc.string.String.as_str,alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,borrowed fit,alias_,
        core.option.Option.copied,lift,is,insert,Bool.not_true,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,uncurry])
    | false =>
      have take : unseen ns (l :: ls) = l :: unseen (l :: ns) ls := by simp only [unseen,c,Bool.false_eq_true,ite_false]
      rw [c] at insert
      rw [take,List.length_cons] at few
      obtain ⟨next1,push,is1⟩ := Straight.result (alloc.vec.Vec.push_spec next (str l) (by rw [are,List.length_map]; scalar_tac))
      obtain ⟨seen',next',run,names,has'⟩ := inner_is knows s most os ls (i+1) seen1 next1 (l :: ns) (done ++ [l]) out rest has1 (by rw [is1,are]; simp) (by simp; omega)
      refine ⟨seen',next',?_,by rw [take,names]; simp,by
        rw [take]; intro t ht; rw [has' t ht]; simp [or_left_comm]⟩
      rw [← run,search.Search.order_loop0_loop0_loop0,search.Search.order_loop0_loop0_loop0]
      exact LoopRounds.more (by simp only [search.Search.order_loop0_loop0_loop0.body,LoopRounds.item s i o os left,alloc.string.String.as_str,alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,borrowed fit,alias_,
        core.option.Option.copied,lift,is,insert,push,Bool.not_false,ite_true,bind_ok,bind_tc_ok,uncurry])

theorem taken {T : Type} (v : alloc.vec.Vec T) {x : T} {xs : List T} (h : v.val = x :: xs) : ∃ w : alloc.vec.Vec T, alloc.vec.into_iter.IteratorIntoIter.next v = ok (some x,w) ∧ w.val = xs := by
  have bound := v.property
  rw [h,List.length_cons] at bound
  refine ⟨alloc.vec.Vec.from xs (by omega),?_,alloc.vec.Vec.from_val _ _⟩
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all [alloc.vec.into_iter.IntoIter]

theorem empty {T : Type} (v : alloc.vec.Vec T) (h : v.val = []) : ∃ w, alloc.vec.into_iter.IteratorIntoIter.next v = ok (none,w) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split <;> simp_all [alloc.vec.into_iter.IntoIter]

/-- **What a level passes on.** -/
theorem level_is (knows : Knows lists aliases passes Named) {limit : Nat} (most : limit ≤ Std.Usize.max) :
    ∀ (ls : List String) (v : alloc.vec.Vec Str) (seen : std.collections.hash.set.HashSet Str) (next : alloc.vec.Vec Str) (ns done : List String), v.val = ls.map str → (∀ l ∈ ls, Named l) →
      Has Named seen ns → next.val = done.map str → done.length + (unseen ns (ls.flatMap fun l => (passes.lookup l).getD [])).length ≤ limit →
      ∃ seen' next', search.Search.order_loop0_loop0 v lists aliases seen next = ok (seen',next') ∧
        next'.val = (done ++ unseen ns (ls.flatMap fun l => (passes.lookup l).getD [])).map str ∧ Has Named seen' (unseen ns (ls.flatMap fun l => (passes.lookup l).getD []) ++ ns)
  | [], v, seen, next, ns, done, all, _, has, are, _ => by
    obtain ⟨w,stop⟩ := empty v all
    refine ⟨seen,next,?_,by simpa [unseen] using are,by simpa [unseen] using has⟩
    rw [search.Search.order_loop0_loop0]
    exact LoopRounds.last (by simp only [search.Search.order_loop0_loop0.body,stop,bind_ok,bind_tc_ok,uncurry])
  | l :: ls, v, seen, next, ns, done, all, named, has, are, few => by
    obtain ⟨w,step,rest⟩ := taken v all
    rw [List.flatMap_cons,unseen_append] at few ⊢
    rw [List.length_append] at few
    obtain ⟨r,get,each⟩ := knows.lists l (named l List.mem_cons_self)
    obtain ⟨s,default,is⟩ : ∃ s : Slice String, core.option.Option.unwrap_or_default (Shared0Slice.Insts.CoreDefaultDefault String) r = ok s ∧ s.val = (r.map (·.val)).getD [] := by
      cases r with
      | none => exact ⟨Slice.new String,rfl,by simp⟩
      | some s => exact ⟨s,rfl,rfl⟩
    rw [← is] at each
    obtain ⟨seen1,next1,one,are1,has1⟩ := inner_is knows s most s.val _ 0 seen next ns done rfl each has are (by omega)
    obtain ⟨seen',next',run,names,has'⟩ := level_is knows most ls w seen1 next1 _ _ rest (fun k hk => named k (List.mem_cons_of_mem _ hk)) has1 are1 (by rw [List.length_append]; omega)
    refine ⟨seen',next',?_,by rw [names,List.append_assoc],fun t ht => by rw [has' t ht]; simp [or_left_comm,or_assoc]⟩
    rw [← run,search.Search.order_loop0_loop0,search.Search.order_loop0_loop0]
    refine LoopRounds.more ?_
    simp only [search.Search.order_loop0_loop0.body,step,get,core.option.Option.copied,default,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok,uncurry]
    erw [one]
    simp only [bind_ok,bind_tc_ok,uncurry]

/-- Names that some library passes on, and that the search doesn't have. -/
def left (passes : List (String × List String)) (ns : List String) : List String := (passes.flatMap (·.2)).filter fun s => !ns.contains s

theorem mem_all {s l : String} (h : s ∈ (passes.lookup l).getD []) : s ∈ passes.flatMap (·.2) := by
  cases k : passes.lookup l with
  | none => simp [k] at h
  | some ls =>
    rw [k] at h
    obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp k
    exact List.mem_flatMap.mpr ⟨(l,ls),by rw [eq]; simp,h⟩

theorem fewer {ns ls : List String} : (left passes (unseen ns (ls.flatMap fun l => (passes.lookup l).getD []) ++ ns)).length + (unseen ns (ls.flatMap fun l => (passes.lookup l).getD [])).length ≤ (left passes ns).length := by
  generalize h : unseen ns (ls.flatMap fun l => (passes.lookup l).getD []) = new
  have sub : ∀ s ∈ new, s ∈ (left passes ns).filter fun s => new.contains s := fun s hs => by
    have := unseen_mem (h ▸ hs)
    obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp this.1
    simp only [left,List.mem_filter]
    exact ⟨⟨mem_all hl,by simpa using this.2⟩,by simpa using hs⟩
  have one := (List.Nodup.subperm (h ▸ unseen_once) sub).length_le
  have two : left passes (new ++ ns) = (left passes ns).filter fun s => !new.contains s := by
    simp only [left,List.filter_filter]
    exact List.filter_congr fun s _ => by simp [Bool.and_comm]
  rw [two]
  have := List.length_eq_length_filter_add (l := left passes ns) fun s => new.contains s
  omega

/-- The order of strings in Rust is that of their bytes. -/
theorem lawful : core.slice.Slice.SortOrder (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd) fun a b => decide (a.val.map (·.val) < b.val.map (·.val)) := by
  refine ⟨fun a b => ?_,fun a b h => ?_,fun a b c h k => ?_⟩
  · have cmp : core.str.traits.OrdStr.cmp a b = ok (compare (a.val.map (·.val)) (b.val.map (·.val))) := rfl
    have lt := core.str.traits.OrdStr.cmp_lt a b
    rw [cmp] at lt
    change (do let o ← (do let o ← core.str.traits.OrdStr.cmp a b; ok (some o)); _) = _
    rw [cmp]
    simp only [bind_ok,bind_tc_ok]
    cases h : compare (a.val.map (·.val)) (b.val.map (·.val)) <;> simp_all
  · simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *; exact not_lt.mpr h.le
  · simp only [decide_eq_false_iff_not,not_lt] at *; exact h.trans k

theorem sorts_is (a b : String) : sorts a b = true ↔ bytes a ≤ bytes b := by
  unfold sorts; rw [decide_eq_true_iff]; exact List.not_lt.symm.trans not_lt

theorem sorted_is {level : alloc.vec.Vec Str} {ls : List String} (are : level.val = ls.map str) (fits : ∀ l ∈ ls, Fits l) :
    ∃ s : Slice Str, core.slice.Slice.sort_unstable (Shared0A.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd) level.slice = ok s ∧ s.val = (ls.mergeSort sorts).map str := by
  obtain ⟨s,run,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ level.slice _ lawful)
  refine ⟨s,run,List.Perm.eq_of_pairwise (le := fun a b : Str => a.val.map (·.val) ≤ b.val.map (·.val)) (fun a b _ _ h k => ?_) (order.imp fun h => by simpa using h) ?_ ?_⟩
  · exact Slice.ext _ _ (List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) (le_antisymm h k))
  · refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem (R := fun a b => bytes a ≤ bytes b) (fun {a b} ha hb h => ?_) ?_)
    · rw [bytes_are (fits a (List.mem_mergeSort.mp ha)),bytes_are (fits b (List.mem_mergeSort.mp hb))]; exact h
    · exact (List.pairwise_mergeSort (le := sorts) (fun a b c h k => (sorts_is _ _).mpr (le_trans ((sorts_is _ _).mp h) ((sorts_is _ _).mp k))) (fun a b => by
        rw [Bool.or_eq_true,sorts_is,sorts_is]; exact le_total _ _) ls).imp fun {a b} h => (sorts_is a b).mp h
  · exact (perm.trans (by change level.val.Perm _; rw [are])).trans ((List.mergeSort_perm ls _).map str).symm

theorem second {α β : Type} {R : α → β → Prop} {P : β → Prop} {xs : List α} {bs : List β} (h : List.Forall₂ (fun a b => R a b ∧ P b ∧ True) xs bs) : ∀ b ∈ bs, P b := by
  induction h with
  | nil => simp
  | cons one _ ih => intro b hb; rcases List.mem_cons.mp hb with rfl | hb; exacts [one.2.1,ih b hb]

/-- **The whole search.** Bald gives the libraries that others pass on in the order of `levels`. -/
theorem order_is (knows : Knows lists aliases passes Named) :
    ∀ (fuel : Nat) (seen : std.collections.hash.set.HashSet Str) (level out : alloc.vec.Vec Str) (ls done ns : List String), Has Named seen ns → level.val = ls.map str → out.val = done.map str → (∀ l ∈ ls, Named l) →
      (left passes ns).length < fuel → done.length + (left passes ns).length ≤ Std.Usize.max →
      ∃ seen' out', search.Search.order_loop0 lists aliases seen level out = ok (seen',out') ∧ out'.val = (done ++ levels passes fuel ns ls).map str
  | 0, _, _, _, _, _, _, _, _, _, _, few, _ => absurd few (Nat.not_lt_zero _)
  | fuel+1, seen, level, out, ls, done, ns, has, are, before, named, few, room => by
    have stop : ∀ (seen : std.collections.hash.set.HashSet Str) (level out : alloc.vec.Vec Str), level.val = [] → search.Search.order_loop0 lists aliases seen level out = ok (seen,out) := fun seen level out none_ => by
      rw [search.Search.order_loop0]
      exact LoopRounds.last (by simp [search.Search.order_loop0.body,alloc.vec.Vec.is_empty,none_])
    by_cases none_ : ls = []
    · subst none_
      exact ⟨seen,out,stop seen level out are,by simp [before,levels,unseen]⟩
    · obtain ⟨s,sort,is⟩ := sorted_is are fun l hl => knows.fits l (named l hl)
      generalize sorted : (ls.mergeSort sorts) = ss at is
      have less := fewer (passes := passes) (ns := ns) (ls := ss)
      obtain ⟨seen1,next,run,names,has1⟩ := level_is knows (le_refl _) ss ⟨s⟩ seen (alloc.vec.Vec.new Str) ns [] is (fun l hl => named l (List.mem_mergeSort.mp (sorted ▸ hl))) has (by simp) (by simp; omega)
      rw [List.nil_append] at names
      generalize new : unseen ns (ss.flatMap fun l => (passes.lookup l).getD []) = fresh at names less has1
      obtain ⟨out1,put,out1_⟩ : ∃ out1, alloc.vec.Vec.extend_from_slice (Shared0T.Insts.CoreCloneClone Str) out (alloc.vec.Vec.deref next) = ok out1 ∧ out1.val = (done ++ fresh).map str := by
        obtain ⟨v,h,k⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec (Shared0T.Insts.CoreCloneClone Str) out (alloc.vec.Vec.deref next) (fun x _ => rfl) (by
          simp only [alloc.vec.Vec.deref,Slice.length,alloc.vec.Vec.length,Slice.from_val,before,names,List.length_map]; omega))
        exact ⟨v,h,by simpa [alloc.vec.Vec.deref,before,names] using k⟩
      have step : search.Search.order_loop0 lists aliases seen level out = search.Search.order_loop0 lists aliases seen1 next out1 := by
        rw [search.Search.order_loop0,search.Search.order_loop0]
        have full : (alloc.vec.Vec.is_empty level) = ok false := by simp [alloc.vec.Vec.is_empty,are,none_]
        refine LoopRounds.more ?_
        simp only [search.Search.order_loop0.body,full,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,alloc.vec.Vec.deref_mut,lift,uncurry,sort,alloc.vec.IntoIteratorVec.into_iter]
        erw [run]
        simp only [bind_ok,bind_tc_ok,uncurry,put]
      rw [step]
      unfold levels
      rw [sorted,new]
      cases fresh with
      | nil => exact ⟨seen1,out1,stop seen1 next out1 (by simpa using names),by simpa using out1_⟩
      | cons x xs =>
        have sub : ∀ l ∈ x :: xs, Named l := fun l hl => by
          obtain ⟨k,hk,hl⟩ := List.mem_flatMap.mp (unseen_mem (new ▸ hl)).1
          obtain ⟨r,_,each⟩ := knows.lists k (named k (List.mem_mergeSort.mp (sorted ▸ hk)))
          exact second (each.imp fun _ _ h => ⟨h,h.2.1,trivial⟩) _ hl
        obtain ⟨seen',out',all,are'⟩ := order_is knows fuel seen1 next out1 (x :: xs) (done ++ x :: xs) _ has1 names out1_ sub (by simp only [List.length_cons] at less; omega) (by rw [List.length_append]; omega)
        exact ⟨seen',out',all,by rw [are']; simp⟩

/-! ## All libraries -/

/-- Those that haven't had a turn, each once. -/
def fresh (had : List Nat) : List Nat → List Nat
  | [] => []
  | l :: ls => if had.contains l then fresh had ls else l :: fresh (l :: had) ls

/-- `left` says which of `count` libraries have had no turn. -/
def Left (count : Nat) (left : alloc.vec.Vec Bool) (had : List Nat) : Prop := left.val = (List.range count).map fun l => !had.contains l

theorem Left.at {count : Nat} {left : alloc.vec.Vec Bool} {had : List Nat} (h : Left count left had) {l : Nat} (lt : l < count) : left.val[l]? = some (!had.contains l) := by
  rw [h]; simp [lt]

theorem Left.set {count : Nat} {left : alloc.vec.Vec Bool} {had : List Nat} (h : Left count left had) {l : Nat} {left' : alloc.vec.Vec Bool} (is : left'.val = left.val.set l false) : Left count left' (l :: had) := by
  unfold Left at h ⊢
  rw [is,h]
  refine List.ext_getElem (by simp) fun i a b => ?_
  simp only [List.length_set,List.length_map,List.length_range] at a
  simp only [List.getElem_set,List.getElem_map,List.getElem_range,List.contains_cons]
  by_cases c : l = i
  · subst c; simp
  · simp [c,Ne.symm c]

theorem turns_are {count : Nat} {canonical : Slice Std.Usize} (s : Slice Std.Usize) : ∀ (is : List Std.Usize) (i : Nat) (left : alloc.vec.Vec Bool) (order : alloc.vec.Vec Std.Usize) (had : List Nat) (ls : List Std.Usize),
    s.val.drop i = is → Left count left had → List.Forall₂ (fun (i l : Std.Usize) => canonical.val[i.val]? = some l) is ls → (∀ l ∈ ls, l.val < count) → order.val.length + is.length ≤ Std.Usize.max →
      ∃ left' order', search.all_loop0 ⟨s,i⟩ canonical left order = ok (left',order') ∧ order'.val.map (·.val) = order.val.map (·.val) ++ fresh had (ls.map (·.val)) ∧
        ∃ had', Left count left' had' ∧ (∀ l, l ∈ had' ↔ l ∈ had ∨ l ∈ ls.map (·.val)) ∧ order'.val.length ≤ order.val.length + is.length
  | [], i, left, order, had, _, out, h, .nil, _, _ => by
    refine ⟨left,order,?_,by simp [fresh],had,h,by simp,by simp⟩
    rw [search.all_loop0]
    exact LoopRounds.last (by simp only [search.all_loop0.body,LoopRounds.noItem s i out,bind_ok,bind_tc_ok,uncurry])
  | x :: is, i, left, order, had, _, out, h, .cons (b := l) (l₂ := ls) at_ rest, small, room => by
    have lt := small l List.mem_cons_self
    have inside : l.val < left.val.length := by rw [h]; simpa using lt
    have look : Slice.index_usize canonical x = ok l := by simp [Slice.index_usize,at_]
    have was : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) left l = ok (!had.contains l.val) := by
      rw [alloc.vec.Vec.index_slice_index]; simp [alloc.vec.Vec.index_usize,h.at lt]
    have go := fun left order had out' h' room' => turns_are s is (i+1) left order had ls out' h' rest (fun l hl => small l (List.mem_cons_of_mem _ hl)) room'
    have out' : s.val.drop (i+1) = is := by rw [← List.drop_drop,out]; rfl
    rw [List.length_cons] at room
    cases c : had.contains l.val with
    | true =>
      rw [c] at was
      obtain ⟨left',order',run,are,had',h',mem,len⟩ := go left order had out' h (by omega)
      refine ⟨left',order',?_,by rw [are]; simp [fresh,show l.val ∈ had by simpa using c],had',h',fun k => ?_,by rw [List.length_cons]; omega⟩
      · rw [← run,search.all_loop0,search.all_loop0]
        exact LoopRounds.more (by simp only [search.all_loop0.body,LoopRounds.item s i x is out,look,was,Bool.not_true,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,uncurry])
      · rw [mem]; simp only [List.map_cons,List.mem_cons]
        constructor
        · rintro (h | h) <;> simp [h]
        · rintro (h | rfl | h)
          · exact .inl h
          · exact .inl (by simpa using c)
          · exact .inr h
    | false =>
      rw [c] at was
      obtain ⟨⟨b,back⟩,mutable,_,isback⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec left l inside)
      obtain ⟨order1,push,is1⟩ := Straight.result (alloc.vec.Vec.push_spec order l (by scalar_tac))
      have set_ : (back false).val = left.val.set l.val false := by rw [isback]; simp
      obtain ⟨left',order',run,are,had',h',mem,len⟩ := go (back false) order1 (l.val :: had) out' (h.set set_) (by rw [is1]; simp; omega)
      refine ⟨left',order',?_,by rw [are,is1]; simp [fresh,show l.val ∉ had by simpa using c],had',h',fun k => ?_,by rw [List.length_cons]; rw [is1] at len; simp at len; omega⟩
      · rw [← run,search.all_loop0,search.all_loop0]
        refine LoopRounds.more ?_
        simp only [search.all_loop0.body,LoopRounds.item s i x is out,look,was,Bool.not_false,ite_true,bind_ok,bind_tc_ok,uncurry,alloc.vec.Vec.index_mut_slice_index,mutable,push]
      · rw [mem]; simp only [List.map_cons,List.mem_cons]; tauto

theorem rest_are (s : Slice Bool) : ∀ (bs : List Bool) (i : Nat) (c : Std.Usize) (order : alloc.vec.Vec Std.Usize), s.val.drop i = bs → c.val + bs.length ≤ Std.Usize.max → order.val.length + bs.length ≤ Std.Usize.max →
    ∃ order', search.all_loop1 ⟨⟨s,i⟩,c⟩ order = ok order' ∧ order'.val.map (·.val) = order.val.map (·.val) ++ ((bs.zipIdx c.val).filter (·.1)).map (·.2)
  | [], i, c, order, out, _, _ => by
    refine ⟨order,?_,by simp⟩
    rw [search.all_loop1]
    exact LoopRounds.last (by simp only [search.all_loop1.body,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,LoopRounds.noItem s i out,bind_ok,bind_tc_ok,uncurry])
  | b :: bs, i, c, order, out, few, room => by
    rw [List.length_cons] at few room
    obtain ⟨e,add,wadd,ev⟩ := Straight.plusSize c 1#usize (by scalar_tac)
    have ev : e.val = c.val + 1 := ev
    have out' : s.val.drop (i+1) = bs := by rw [← List.drop_drop,out]; rfl
    cases b with
    | false =>
      obtain ⟨order',run,are⟩ := rest_are s bs (i+1) e order out' (by omega) (by omega)
      refine ⟨order',?_,by rw [are,ev]; simp⟩
      rw [← run,search.all_loop1,search.all_loop1]
      exact LoopRounds.more (by simp only [search.all_loop1.body,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,LoopRounds.item s i _ _ out,add,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false])
    | true =>
      obtain ⟨order1,push,is1⟩ := Straight.result (alloc.vec.Vec.push_spec order c (by scalar_tac))
      obtain ⟨order',run,are⟩ := rest_are s bs (i+1) e order1 out' (by omega) (by rw [is1]; simp; omega)
      refine ⟨order',?_,by rw [are,ev,is1]; simp⟩
      rw [← run,search.all_loop1,search.all_loop1]
      exact LoopRounds.more (by simp only [search.all_loop1.body,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,LoopRounds.item s i _ _ out,add,push,bind_ok,bind_tc_ok,uncurry,ite_true])

/-- **Each library has one turn**: at the first of its inputs, and without any at the end. -/
theorem all_is (count : Std.Usize) (canonical search_ : Slice Std.Usize) {ls : List Std.Usize} (are : List.Forall₂ (fun (i l : Std.Usize) => canonical.val[i.val]? = some l) search_.val ls)
    (small : ∀ l ∈ ls, l.val < count.val) (room : search_.val.length + count.val ≤ Std.Usize.max) :
    ∃ order, search.all count canonical search_ = ok order ∧
      order.val.map (·.val) = fresh [] (ls.map (·.val)) ++ (List.range count.val).filter fun l => !(ls.map (·.val)).contains l := by
  obtain ⟨left,made,is⟩ : ∃ left, alloc.vec.from_elem_global core.clone.CloneBool true count = ok left ∧ left.val = List.replicate count.val true := by
    obtain ⟨v,h,k⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneBool true count (by rfl))
    exact ⟨v,h,k.1⟩
  have start : Left count.val left [] := by rw [Left,is]; simp [List.map_const']
  obtain ⟨left',order1,run,turns,had,h,mem,len⟩ := turns_are search_ search_.val 0 left (alloc.vec.Vec.with_capacity Std.Usize count) [] ls (by simp) start are small (by simp [alloc.vec.Vec.with_capacity])
  have long : left'.val.length = count.val := by rw [h]; simp
  obtain ⟨order,rest,is'⟩ := rest_are (alloc.vec.Vec.deref left') left'.val 0 0#usize order1 (by simp [alloc.vec.Vec.deref]) (by rw [long]; scalar_tac) (by
    simp [alloc.vec.Vec.with_capacity] at len; omega)
  refine ⟨order,?_,?_⟩
  · unfold search.all
    simp only [made,bind_ok,bind_tc_ok,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default]
    erw [run]
    simp only [bind_ok,bind_tc_ok,uncurry]
    exact rest
  · rw [is',turns]
    simp only [alloc.vec.Vec.with_capacity,List.map_nil,List.nil_append]
    congr 1
    have same : ∀ l, had.contains l = (ls.map (·.val)).contains l := fun l => by
      rw [Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem,mem]; simp
    rw [h]
    have number : ((List.range count.val).map fun l => !had.contains l).zipIdx (0#usize : Std.Usize).val = (List.range count.val).map fun l => (!had.contains l,l) := by
      refine List.ext_getElem (by simp) fun i a b => ?_
      simp
    rw [number,List.filter_map,List.map_map]
    simp only [Function.comp_def,List.map_id',same]

#print axioms order_is
#print axioms all_is
end MachoSearchOrder
