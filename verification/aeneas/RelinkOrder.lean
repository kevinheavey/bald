import ElfReplaceChurn
import PartialLoop
import MapRun

/-! rustc reorders its `.rlib`s as a crate's uses of them change. A relink takes that for the same command only
if no two that swapped places could tell. -/
open Aeneas Aeneas.Std Result ParseRun MapRun
open core.iter.traits.iterator
open std.collections.hash.map (HashMap)
namespace bald_elf_replace_churn
variable {σ : Type} [Foreign σ] [Calls σ]
namespace RelinkOrder

omit [Foreign σ] [Calls σ] in
/-- The first of two names comes before the other. -/
def Before (names : List Str) (x y : Str) : Prop := ∃ i j : Nat, i < j ∧ names[i]? = some x ∧ names[j]? = some y

omit [Foreign σ] [Calls σ] in
theorem before_cons {a x y : Str} {names} : Before (a :: names) x y ↔ (a = x ∧ y ∈ names) ∨ Before names x y := by
  constructor
  · rintro ⟨i,j,lt,one,two⟩
    obtain ⟨j,rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1,by omega⟩
    rw [List.getElem?_cons_succ] at two
    cases i with
    | zero => exact .inl ⟨by simpa using one,List.mem_of_getElem? two⟩
    | succ i => exact .inr ⟨i,j,by omega,by simpa using one,two⟩
  · rintro (⟨rfl,mem⟩ | ⟨i,j,lt,one,two⟩)
    · obtain ⟨j,two⟩ := List.mem_iff_getElem?.mp mem
      exact ⟨0,j + 1,by omega,by simp,by simpa using two⟩
    · exact ⟨i + 1,j + 1,by omega,by simpa using one,by simpa using two⟩

omit [Foreign σ] [Calls σ] in
/-- Leaving out others does not change the order of two. -/
theorem before_filter {p : Str → Bool} {x y} (one : p x = true) (two : p y = true) : ∀ {names}, Before names x y → Before (names.filter p) x y
  | [], ⟨_,_,_,h,_⟩ => by simp at h
  | a :: names, h => by
    obtain ⟨rfl,mem⟩ | h := before_cons.mp h
    · rw [List.filter_cons_of_pos one]
      exact before_cons.mpr (.inl ⟨rfl,List.mem_filter.mpr ⟨mem,two⟩⟩)
    · have := before_filter one two h
      rw [List.filter_cons]
      split
      · exact before_cons.mpr (.inr this)
      · exact this

omit [Foreign σ] [Calls σ] in
theorem not_both {names : List Str} (single : names.Nodup) {x y} (one : Before names x y) (two : Before names y x) : False := by
  obtain ⟨i,j,lt,xi,yj⟩ := one
  obtain ⟨j1,i1,lt1,yj1,xi1⟩ := two
  have sole {a b : Nat} {z} (h : names[a]? = some z) (h1 : names[b]? = some z) : a = b := by
    obtain ⟨_,h⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨_,h1⟩ := List.getElem?_eq_some_iff.mp h1
    exact (List.Nodup.getElem_inj_iff single).mp (h.trans h1.symm)
  have := sole xi xi1
  have := sole yj yj1
  omega

omit [Foreign σ] [Calls σ] in
theorem member {names : List Str} {x y} (h : Before names x y) : x ∈ names ∧ y ∈ names := by
  obtain ⟨i,j,_,one,two⟩ := h
  exact ⟨List.mem_of_getElem? one,List.mem_of_getElem? two⟩

theorem text_eq (x y : Str) : core.str.traits.PartialEqStr.eq x y = ok (decide (x = y)) := by
  change ok _ = ok _
  congr

omit [Foreign σ] [Calls σ] in
private theorem minus {a b c : Std.Usize} (run : a - b = ok c) (_ : b.val ≤ a.val) : c.val = a.val - b.val := by
  have := UScalar.sub_equiv a b
  rw [run] at this
  simp at this
  omega

omit [Foreign σ] [Calls σ] in
/-- Without overflow checks. -/
private theorem wrapped {a b c : Std.Usize} (run : lift (Std.Usize.wrapping_sub a b) = ok c) (fits : b.val ≤ a.val) :
    c.val = a.val - b.val := by
  rw [← ParseRun.same run,Std.Usize.wrapping_sub_val_eq]
  have := a.hBounds
  have := b.hBounds
  rw [show a.val + (UScalar.size .Usize - b.val) = (a.val - b.val) + UScalar.size .Usize by simp only [UScalar.size_def]; omega,
    Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by simp only [UScalar.size_def]; omega)

/-- A difference in either overflow mode. -/
local macro "less " h:ident " by " fits:term : term => `(by first | exact minus $h $fits | exact wrapped $h $fits)

theorem alike_known {old new : Slice Str} {n} (run : alike old new = ok n) :
    n.val ≤ old.val.length ∧ ∀ i < n.val, old.val[i]? = new.val[i]? := by
  unfold alike alike_loop at run
  refine PartialLoop.returns (fun (n : Std.Usize) => n.val ≤ old.val.length ∧ ∀ i < n.val, old.val[i]? = new.val[i]?)
    (fun (n : Std.Usize) => n.val ≤ old.val.length ∧ ∀ i < n.val, old.val[i]? = new.val[i]?) ?_
    ⟨by simp,fun _ h => by simp at h⟩ run
  rintro n r ⟨fits,same⟩ step
  unfold alike_loop.body at step
  dsimp only at step
  obtain ⟨inside,step⟩ | ⟨_,step⟩ := tested step
  case' inr =>
    cases ParseRun.same step
    exact ⟨fits,same⟩
  peel step with x first
  peel step with y second
  peel step with b compared
  cases ParseRun.same ((text_eq x y).symm.trans compared)
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  case' inr =>
    cases ParseRun.same step
    exact ⟨fits,same⟩
  peel step with next more
  cases ParseRun.same step
  have inside : n.val < old.val.length := by simpa using inside
  have count : next.val = n.val + (1#usize).val := by sum more under (Slice.len old)
  refine ⟨by simp at count; omega,fun i before => ?_⟩
  obtain earlier | rfl : i < n.val ∨ i = n.val := by simp at count; omega
  · exact same i earlier
  · rw [index_got first,index_got second,of_decide_eq_true yes]

theorem alike_at_end_known {old new : Slice Str} {start n} (low : start.val ≤ old.val.length) (run : alike_at_end old new start = ok n) :
    n.val ≤ old.val.length - start.val ∧ ∀ k < n.val, old.val[old.val.length - 1 - k]? = new.val[old.val.length - 1 - k]? := by
  unfold alike_at_end alike_at_end_loop at run
  refine PartialLoop.returns (fun (n : Std.Usize) => n.val ≤ old.val.length - start.val ∧
    ∀ k < n.val, old.val[old.val.length - 1 - k]? = new.val[old.val.length - 1 - k]?)
    (fun (n : Std.Usize) => n.val ≤ old.val.length - start.val ∧
    ∀ k < n.val, old.val[old.val.length - 1 - k]? = new.val[old.val.length - 1 - k]?) ?_
    ⟨by simp,fun _ h => by simp at h⟩ run
  rintro n r ⟨fits,same⟩ step
  unfold alike_at_end_loop.body at step
  dsimp only at step
  peel step with rest left
  have left : rest.val = (Slice.len old).val - start.val := less left by (by simpa using low)
  obtain ⟨inside,step⟩ | ⟨_,step⟩ := tested step
  case' inr =>
    cases ParseRun.same step
    exact ⟨fits,same⟩
  peel step with last one
  peel step with at_ here
  peel step with x first
  peel step with last1 one1
  peel step with at1 here1
  cases ParseRun.same (one.symm.trans one1)
  cases ParseRun.same (here.symm.trans here1)
  peel step with y second
  peel step with b compared
  cases ParseRun.same ((text_eq x y).symm.trans compared)
  obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
  case' inr =>
    cases ParseRun.same step
    exact ⟨fits,same⟩
  peel step with next more
  cases ParseRun.same step
  have inside : n.val < rest.val := by simpa using inside
  simp only [Slice.len_val,Slice.length] at left
  have one : last.val = (Slice.len old).val - (1#usize).val := less one by (by simp; omega)
  simp only [Slice.len_val,Slice.length] at one
  have here : at_.val = last.val - n.val := less here by (by simp at one; omega)
  have count : next.val = n.val + (1#usize).val := by sum more under (Slice.len old)
  have place : at_.val = old.val.length - 1 - n.val := by simp at one; omega
  refine ⟨by simp at count; omega,fun k before => ?_⟩
  obtain earlier | rfl : k < n.val ∨ k = n.val := by simp at count; omega
  · exact same k earlier
  · rw [← place,index_got first,index_got second,of_decide_eq_true yes]

def IsRlib (name_ : Str) : Prop := core.str.Str.ends_with core.str.pattern.PatternStr name_ (toStr ".rlib") = ok true

theorem rlibs_known {names : Slice Str} {start stop : Std.Usize} {part}
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Str) names ⟨start,stop⟩ = ok part)
    (run : rlibs part = ok true) : stop.val ≤ names.val.length ∧
      ∀ (i : Nat) x, start.val ≤ i → i < stop.val → names.val[i]? = some x → IsRlib x := by
  unfold rlibs at run
  peel run with iter start_
  cases ParseRun.same start_
  obtain ⟨⟨b,rest⟩,all,run⟩ := ParseRun.bind_ok.mp run
  cases ParseRun.same run
  have each := all_true (fun x b q h => by
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp h
    exact (Prod.mk.inj (ParseRun.same h)).2.symm) all
  replace cut : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start,stop⟩ names = ok part := cut
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
  obtain ⟨⟨_,fits⟩,cut⟩ | ⟨_,cut⟩ := tested cut
  case' inr => simp at cut
  cases ParseRun.same cut
  refine ⟨by simpa using fits,fun i x after before at_ => ?_⟩
  obtain ⟨b,ends,h⟩ := ParseRun.bind_ok.mp (each x (by
    rw [Slice.from_val,List.mem_iff_getElem?]
    refine ⟨i - start.val,?_⟩
    simp only [List.slice,List.getElem?_take,List.getElem?_drop]
    rw [show start.val + (i - start.val) = i by omega,ite_eq_left (by omega)]
    exact at_))
  cases ParseRun.same h
  exact ends

/-! ### What two of them have in common -/

omit [Foreign σ] [Calls σ] in
private theorem bytes_same : ∀ xs : List Std.U8,
    List.allM (fun (x,y) => core.cmp.EqU8.partialEqInst.eq x y) (List.zip xs xs) = ok true
  | [] => rfl
  | x :: xs => by
    simp only [List.zip_cons_cons,List.allM]
    refine ParseRun.bind_ok.mpr ⟨true,?_,bytes_same xs⟩
    change ok _ = ok _
    simp

omit [Foreign σ] [Calls σ] in
private theorem searched_known {keys : List (alloc.vec.Vec Std.U8)} {item found}
    (searched : std.collections.hash.set.search (core.borrow.Borrow.Blanket (alloc.vec.Vec Std.U8))
      (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU8) item keys = ok found) (mem : item ∈ keys) : found = true := by
  induction keys with
  | nil => simp at mem
  | cons key keys ih =>
    unfold std.collections.hash.set.search at searched
    peel searched with own borrowed
    cases ParseRun.same borrowed
    peel searched with same compared
    obtain ⟨yes,searched⟩ | ⟨other,searched⟩ := tested searched
    · exact (ParseRun.same searched).symm
    obtain rfl | mem := List.mem_cons.mp mem
    · refine absurd ?_ other
      have whole : alloc.vec.partial_eq.PartialEqVec.eq core.cmp.EqU8.partialEqInst item item = ok true := by
        unfold alloc.vec.partial_eq.PartialEqVec.eq
        rw [ite_eq_left rfl]
        exact bytes_same item.val
      exact ParseRun.same (compared.symm.trans whole)
    · exact ih searched mem

omit [Foreign σ] [Calls σ] in
/-- An item that was added is a new one. -/
private theorem added {seen next : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8)} {item}
    (run : seen.insert (alloc.vec.Vec.Insts.CoreCmpEq alloc.alloc.Global core.cmp.EqU8) item = ok (true,next)) :
    item ∉ seen.keys ∧ next.keys = item :: seen.keys := by
  unfold std.collections.hash.set.HashSet.insert at run
  peel run with found searched
  obtain ⟨_,run⟩ | ⟨no,run⟩ := tested run
  · simp at run
  cases ParseRun.same run
  exact ⟨fun mem => no (searched_known searched mem),rfl⟩

theorem apart_known {seen next items} (run : apart seen items = ok (true,next)) :
    (∀ item ∈ items.val, item ∉ seen.keys ∧ item ∈ next.keys) ∧ ∀ key ∈ seen.keys, key ∈ next.keys := by
  unfold apart at run
  peel run with iter into
  cases ParseRun.same into
  unfold apart_loop at run
  refine PartialLoop.returns (fun (iter,now,fine) => fine = true → ∃ past, items.val = past ++ iter.val ∧
      (∀ item ∈ past, item ∉ seen.keys ∧ item ∈ now.keys) ∧ ∀ key ∈ seen.keys, key ∈ now.keys)
    (fun (fine,next) => fine = true → (∀ item ∈ items.val, item ∉ seen.keys ∧ item ∈ next.keys) ∧ ∀ key ∈ seen.keys, key ∈ next.keys)
    ?_ (fun _ => ⟨[],by simp,by simp,fun _ => id⟩) run rfl
  rintro ⟨iter,now,fine⟩ r known step
  unfold apart_loop.body at step
  obtain ⟨⟨o,rest⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  unfold alloc.vec.into_iter.IteratorIntoIter.next at taken
  split at taken <;> cases ParseRun.same taken
  · cases ParseRun.same step
    intro yes
    obtain ⟨past,whole,items_,keys⟩ := known yes
    rw [whole,‹iter.val = []›,List.append_nil]
    exact ⟨items_,keys⟩
  · rename_i item tail head
    obtain ⟨⟨b,now1⟩,putting,step⟩ := ParseRun.bind_ok.mp step
    cases ParseRun.same step
    intro yes
    obtain ⟨still,rfl⟩ : fine = true ∧ b = true := by simpa using yes
    obtain ⟨past,whole,items_,keys⟩ := known still
    obtain ⟨new,grown⟩ := added putting
    refine ⟨past ++ [item],by simp [whole,head],fun x mem => ?_,fun key mem => by simp [grown,keys key mem]⟩
    obtain mem | mem := List.mem_append.mp mem
    · exact ⟨(items_ x mem).1,by simp [grown,(items_ x mem).2]⟩
    · cases List.mem_singleton.mp mem
      exact ⟨fun old => new (keys _ old),by simp [grown]⟩

/-- The symbols that the map of an `.rlib` lists, and its sections whose order counts. -/
def Has (paths : HashMap Str Str) (name_ : Str) (own : Contents) : Prop :=
  ∃ path, stands paths name_ = some path ∧ contents path = ok (.Ok own)

/-- No symbol is in the maps of both, and they add to no section in common whose order counts. -/
def Independent (paths : HashMap Str Str) (x y : Str) : Prop :=
  ∃ a b, Has paths x a ∧ Has paths y b ∧ (∀ symbol ∈ a.symbols.val, symbol ∉ b.symbols.val) ∧
    ∀ section_ ∈ a.sections.val, section_ ∉ b.sections.val

omit [Foreign σ] [Calls σ] in
theorem got (names : HashMap Str Str) (key : Str) :
    HashMap.get (Shared0T.Insts.CoreBorrowBorrow Str) Str.Insts.CoreCmpEq names key = ok (stands names key) :=
  HashMap.get.spec _ _ names _ id (fun _ _ => rfl) fun x => by
    change ok _ = ok _
    congr

private theorem located_known {names : Slice Str} {index paths own} (run : located names index paths = ok (.Ok own)) :
    ∃ name_, names.val[index.val]? = some name_ ∧ Has paths name_ own := by
  unfold located at run
  peel run with name_ indexed
  peel run with o looked
  cases ParseRun.same ((got paths name_).symm.trans looked)
  peel run with r supplied
  pass run with path is
  subst is
  exact ⟨name_,index_got indexed,path,ParseRun.supplied supplied,run⟩

private theorem pairs_known {names : Slice Str} {paths} {start stop : Std.Usize} {defined ordered}
    (run : reordered_rlibs_loop ⟨start,stop⟩ names paths defined ordered = ok (.Ok ())) :
    ∀ (i j : Nat) x y, start.val ≤ i → i < j → j < stop.val → names.val[i]? = some x → names.val[j]? = some y →
      Independent paths x y := by
  unfold reordered_rlibs_loop at run
  refine PartialLoop.returns (fun (iter,defined,ordered) => iter.«end» = stop ∧ start.val ≤ iter.start.val ∧
      (∀ (i : Nat) x, start.val ≤ i → i < iter.start.val → names.val[i]? = some x → ∃ own, Has paths x own ∧
        (∀ symbol ∈ own.symbols.val, symbol ∈ defined.keys) ∧ ∀ section_ ∈ own.sections.val, section_ ∈ ordered.keys) ∧
      ∀ (i j : Nat) x y, start.val ≤ i → i < j → j < iter.start.val → names.val[i]? = some x → names.val[j]? = some y →
        Independent paths x y)
    (fun r => r = .Ok () → ∀ (i j : Nat) x y, start.val ≤ i → i < j → j < stop.val → names.val[i]? = some x →
      names.val[j]? = some y → Independent paths x y) ?_ ⟨rfl,Nat.le_refl _,?_,?_⟩ run rfl
  · rintro ⟨iter,defined,ordered⟩ r ⟨rfl,after,has,known⟩ step
    unfold reordered_rlibs_loop.body at step
    obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨rfl,over⟩ | ⟨⟨i,rfl⟩,inside,same,moved⟩ := range_next taken
    · cases ParseRun.same step
      exact fun _ i j x y a b c => known i j x y a b (Nat.lt_of_lt_of_le c over)
    have at_ := range_at taken
    peel step with r1 read
    peel step with flow going
    obtain ⟨own,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
    case' inr =>
      peel step with r2 left
      cases ParseRun.same step
      obtain ⟨_,_,left⟩ := ParseRun.bind_ok.mp left
      cases ParseRun.same left
      simp
    obtain ⟨name_,here,mine⟩ := located_known read
    rw [at_] at here
    dsimp only at step
    obtain ⟨⟨b,defined1⟩,one,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
    case' inr =>
      peel step with s1 text
      cases ParseRun.same step
      simp
    subst yes
    obtain ⟨⟨b1,ordered1⟩,two,step⟩ := ParseRun.bind_ok.mp step
    obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
    case' inr =>
      peel step with s1 text
      cases ParseRun.same step
      simp
    subst yes
    cases ParseRun.same step
    obtain ⟨symbols,kept⟩ := apart_known one
    obtain ⟨sections,kept1⟩ := apart_known two
    refine ⟨same,by omega,fun i x a b at_ => ?_,fun i j x y a b c one two => ?_⟩
    · obtain earlier | rfl : i < iter.start.val ∨ i = iter.start.val := by omega
      · obtain ⟨own1,has1,s1,s2⟩ := has i x a earlier at_
        exact ⟨own1,has1,fun k h => kept k (s1 k h),fun k h => kept1 k (s2 k h)⟩
      · cases here.symm.trans at_
        exact ⟨own,mine,fun k h => (symbols k h).2,fun k h => (sections k h).2⟩
    · obtain earlier | rfl : j < iter.start.val ∨ j = iter.start.val := by omega
      · exact known i j x y a b earlier one two
      · cases here.symm.trans two
        obtain ⟨own1,has1,s1,s2⟩ := has i x a b one
        exact ⟨own1,own,has1,mine,fun k h h1 => (symbols k h1).1 (s1 k h),fun k h h1 => (sections k h1).1 (s2 k h)⟩
  · intro i x a b
    exact absurd b (Nat.not_lt.mpr a)
  · intro i j x y a b c
    exact absurd c (Nat.not_lt.mpr (Nat.le_trans a (Nat.le_of_lt b)))

/-- Two inputs in another order are `.rlib`s, and neither has what the other has. -/
theorem reordered_known {old new : Slice Str} {paths} (single : old.val.Nodup) (single1 : new.val.Nodup)
    (run : reordered_rlibs old new paths = ok (.Ok ())) {x y} (was : Before old.val x y) (now : Before new.val y x) :
    IsRlib x ∧ IsRlib y ∧ Independent paths y x := by
  have text {r : Result (core.result.Result Unit String)} {s} (h : (do let s ← s; ok (.Err s)) = r) (is : r = ok (.Ok ())) : False := by
    subst h
    obtain ⟨_,_,h⟩ := ParseRun.bind_ok.mp is
    simp at h
  unfold reordered_rlibs at run
  dsimp only at run
  obtain ⟨_,run⟩ | ⟨length,run⟩ := tested run
  · exact (text rfl run).elim
  peel run with start first
  peel run with behind last
  peel run with stop left
  peel run with part cut
  peel run with b all
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr => exact (text rfl run).elim
  subst yes
  peel run with part1 cut1
  peel run with b all1
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  case' inr => exact (text rfl run).elim
  subst yes
  peel run with defined fresh
  have length : old.val.length = new.val.length := by
    simpa using congrArg UScalar.val (of_not_not (by simpa using length) : Slice.len old = Slice.len new)
  obtain ⟨low,front⟩ := alike_known first
  obtain ⟨few,back⟩ := alike_at_end_known low last
  have left : stop.val = (Slice.len old).val - behind.val := less left by (by simp; omega)
  simp only [Slice.len_val,Slice.length] at left
  obtain ⟨_,rlib⟩ := rlibs_known cut all
  obtain ⟨_,rlib1⟩ := rlibs_known cut1 all1
  obtain ⟨i,j,before,xi,yj⟩ := was
  obtain ⟨j1,i1,before1,yj1,xi1⟩ := now
  have inside {l : List Str} {k : Nat} {z} (h : l[k]? = some z) : k < l.length := (List.getElem?_eq_some_iff.mp h).1
  have sole {l : List Str} (n : l.Nodup) {a b : Nat} {z} (h : l[a]? = some z) (h1 : l[b]? = some z) : a = b := by
    obtain ⟨p,h⟩ := List.getElem?_eq_some_iff.mp h
    obtain ⟨q,h1⟩ := List.getElem?_eq_some_iff.mp h1
    exact (List.Nodup.getElem_inj_iff n).mp (h.trans h1.symm)
  have ends {k : Nat} (h : k < old.val.length) (o : k < start.val ∨ stop.val ≤ k) : old.val[k]? = new.val[k]? := by
    obtain o | o := o
    · exact front k o
    · have := back (old.val.length - 1 - k) (by omega)
      rwa [show old.val.length - 1 - (old.val.length - 1 - k) = k by omega] at this
  have ii := inside xi
  have jj := inside yj
  have ii1 := inside xi1
  have jj1 := inside yj1
  -- An input at either end is in the same place in both, and so is not between the two.
  have at_x : start.val ≤ i1 ∧ i1 < stop.val := by
    by_contra no
    have h : i = i1 := sole single xi ((ends (by omega) (by omega)).trans xi1)
    by_cases o : j1 < start.val ∨ stop.val ≤ j1
    · have := sole single yj ((ends (by omega) o).trans yj1)
      omega
    · have := sole single1 yj1 ((ends jj (by omega)).symm.trans yj)
      omega
  have at_y : start.val ≤ j1 ∧ j1 < stop.val := by
    by_contra no
    have h : j = j1 := sole single yj ((ends (by omega) (by omega)).trans yj1)
    by_cases o : i < start.val ∨ stop.val ≤ i
    · have := sole single1 xi1 ((ends ii o).symm.trans xi)
      omega
    · omega
  exact ⟨rlib1 i1 x at_x.1 at_x.2 xi1,rlib1 j1 y at_y.1 at_y.2 yj1,pairs_known run j1 i1 y x at_y.1 before1 at_x.2 yj1 xi1⟩

#print axioms reordered_known
end RelinkOrder
end bald_elf_replace_churn
