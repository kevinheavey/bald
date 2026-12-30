import MachoLinkImage
import PartialLoop
import ParseRun
import Straight

/-! Which address Bald gives to each stub and cell. Entry number `i` of a list is entry `i` of the section that has one for each. -/
open Aeneas Aeneas.Std Result bald_macho_link_image PartialLoop
open bald_macho_names (NameId)
open std.collections.hash.map (HashMap)
namespace MachoCellPlaces
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

abbrev Table (K : Type) := K → Option Std.U64
abbrev Symbol := bald_macho_ids.InputSymbolId

deriving instance DecidableEq for bald_macho_ids.InputSymbolId

variable {K : Type} [DecidableEq K]

/-- `t` has the places of the first `k` names, and for all others what `old` has. -/
structure Placed {K : Type} (names : List K) (start stride : Nat) (old t : Table K) (k : Nat) : Prop where
  placed : ∀ i < k, ∀ n, names[i]? = some n → ∃ a, t n = some a ∧ a.val = start + i * stride
  others : ∀ n, (∀ i < k, names[i]? ≠ some n) → t n = old n

omit [DecidableEq K] in
theorem Placed.none_ {names : List K} {start stride old} : Placed names start stride old old 0 := ⟨fun _ h => absurd h (by omega),fun _ _ => rfl⟩

theorem Placed.next {names : List K} {start stride k : Nat} {old t : Table K} {n : K} {a : Std.U64} (once : names.Nodup)
    (placed : Placed names start stride old t k) (at_ : names[k]? = some n) (is : a.val = start + k * stride) :
    Placed names start stride old (Function.update t n (some a)) (k+1) := by
  constructor
  · intro i lt m here
    by_cases same : m = n
    · subst same
      have : i = k := by
        obtain ⟨li,hi⟩ := List.getElem?_eq_some_iff.mp here
        obtain ⟨lk,hk⟩ := List.getElem?_eq_some_iff.mp at_
        exact (List.Nodup.getElem_inj_iff once).mp (hi.trans hk.symm)
      subst this
      exact ⟨a,Function.update_self ..,is⟩
    · have : i ≠ k := fun h => same (by subst h; exact Option.some.inj (here.symm.trans at_))
      rw [Function.update_of_ne same]
      exact placed.placed i (by omega) m here
  · intro m no
    have : m ≠ n := fun h => no k (by omega) (h ▸ at_)
    rw [Function.update_of_ne this]
    exact placed.others m fun i lt => no i (by omega)

abbrev Walk (T : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)

/-- The walk is before item number `k`. -/
def At {T : Type} (s : Slice T) (it : Walk T) (k : Nat) : Prop := it.iter = ⟨s,k⟩ ∧ it.count.val = k ∧ k ≤ s.val.length

theorem item_is {T : Type} {s : Slice T} {it : Walk T} {k : Nat} (here : At s it k) :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) it) fun x =>
      (x.1 = none ∧ k = s.val.length) ∨ ∃ y, x.1 = some (it.count,y) ∧ s.val[k]? = some y ∧ At s x.2 (k+1) := by
  obtain ⟨iter,rfl,top⟩ := here
  intro x run
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,iter,core.iter.traits.iterator.IteratorSliceIter,
    core.slice.iter.IteratorSliceIter.next] at run
  split at run
  · rename_i lt
    simp only [bind_ok] at run
    obtain ⟨c,add,run⟩ := bound run
    obtain rfl := ParseRun.same run
    have lt : it.count.val < s.val.length := by simpa [Slice.len] using lt
    refine .inr ⟨_,rfl,?_,rfl,?_,lt⟩
    · rw [List.getElem?_eq_getElem lt]; rfl
    · have := ParseRun.plus add; exact this
  · rename_i ge
    simp only [bind_ok] at run
    obtain rfl := ParseRun.same run
    refine .inl ⟨rfl,?_⟩
    have : ¬ it.count.val < s.val.length := by simpa [Slice.len] using ge
    omega

theorem starts {T : Type} (s : Slice T) : At s ⟨⟨s,0⟩,0#usize⟩ 0 := ⟨rfl,rfl,Nat.zero_le _⟩

theorem most : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,U64.numBits]

/-- The address of entry `index`. -/
theorem address_is {start stride : Std.U64} {index : Std.Usize} {n : Nat} (lt : index.val < n) (small : start.val + n * stride.val < 2^63) :
    ∃ w a : Std.U64, (UScalar.cast .U64 index) * stride = ok w ∧ Std.U64.wrapping_mul (UScalar.cast .U64 index) stride = w ∧
      start + w = ok a ∧ Std.U64.wrapping_add start w = a ∧ a.val = start.val + index.val * stride.val := by
  have wide := ParseRun.widened64 index
  have le : index.val * stride.val ≤ n * stride.val := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨w,mul,mul',vw⟩ := Straight.times64 (UScalar.cast .U64 index) stride (by rw [most,wide]; omega)
  obtain ⟨a,add,add',va⟩ := Straight.plus64 start w (by rw [most,vw,wide]; omega)
  exact ⟨w,a,mul,mul',add,add',by rw [va,vw,wide]⟩

/-- **Each name gets the place of its entry**, and all others keep theirs. -/
theorem names_placed {old : Table Std.U32} {names : Slice NameId} {start stride : Std.U64} (once : names.val.Nodup)
    (small : start.val + names.val.length * stride.val < 2^63) :
    Gives (addresses.place_names old names (start,stride)) fun t => Placed names.val start.val stride.val old t names.val.length := by
  unfold addresses.place_names
  simp only [uncurry,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  unfold addresses.place_names_loop
  refine Gives.loops (fun x => ∃ k, At names x.1 k ∧ Placed names.val start.val stride.val old x.2 k) ?_ ⟨0,starts names,.none_⟩
  rintro ⟨it,t⟩ ⟨k,here,placed⟩
  dsimp only at here placed ⊢
  unfold addresses.place_names_loop.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  rcases item_is here _ next with ⟨no,all⟩ | ⟨n,some_,at_,on⟩
  · dsimp only at no; subst no
    exact Gives.ret (all ▸ placed)
  · dsimp only at some_ on; subst some_
    obtain ⟨w,a,mul,mul',add,add',va⟩ := address_is (start := start) (stride := stride) (index := it.count)
      (by have := (List.getElem?_eq_some_iff.mp at_).1; rw [here.2.1]; exact this) small
    simp only [uncurry,lift,bind_ok,mul,mul',add,add',bald_macho_name_map.NameMap.insert]
    exact Gives.ret ⟨k+1,on,placed.next once at_ (by rw [va,here.2.1])⟩

/-- **Each stub gets the place of its entry.** Those that are not for another image's names are in the table for weak calls too. -/
theorem stubs_placed {old : bald_macho_core.Imports} {names : Slice NameId} {start stride : Std.U64} {imported : bald_macho_name_map.NameSet}
    (once : names.val.Nodup) (small : start.val + names.val.length * stride.val < 2^63) :
    Gives (addresses.place_stubs old names (start,stride) imported) fun x => ∃ t w, x = { old with stub := t, weak_stub := w } ∧
      Placed names.val start.val stride.val old.stub t names.val.length ∧
        ∀ n, w n = if n ∈ names.val ∧ imported n = false then t n else old.weak_stub n := by
  unfold addresses.place_stubs
  simp only [uncurry,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  unfold addresses.place_stubs_loop
  refine Gives.loops (fun x => ∃ k t w, At names x.1 k ∧ x.2 = { old with stub := t, weak_stub := w } ∧
    Placed names.val start.val stride.val old.stub t k ∧ ∀ n, w n = if n ∈ names.val.take k ∧ imported n = false then t n else old.weak_stub n) ?_
    ⟨0,old.stub,old.weak_stub,starts names,rfl,.none_,fun n => by simp⟩
  rintro ⟨it,x⟩ ⟨k,t,w,here,rfl,placed,weak⟩
  dsimp only at here ⊢
  unfold addresses.place_stubs_loop.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  rcases item_is here _ next with ⟨no,all⟩ | ⟨n,some_,at_,on⟩
  · dsimp only at no; subst no
    subst all
    exact Gives.ret ⟨t,w,rfl,placed,by simpa using weak⟩
  · dsimp only at some_ on; subst some_
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨v,a,mul,mul',add,add',va⟩ := address_is (start := start) (stride := stride) (index := it.count) (by rw [here.2.1]; exact lt) small
    simp only [uncurry,lift,bind_ok,mul,mul',add,add',bald_macho_name_map.NameMap.insert,bald_macho_name_map.NameSet.contains]
    have placed' := placed.next once at_ (a := a) (by rw [va,here.2.1])
    have front : names.val.take (k+1) = names.val.take k ++ [n] := by rw [List.take_add_one,at_]; rfl
    have new : n ∉ names.val.take k := by
      intro mem
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      have li : i < k := by have := (List.getElem?_eq_some_iff.mp hi).1; simp at this; omega
      rw [List.getElem?_take_of_lt li] at hi
      obtain ⟨_,x⟩ := List.getElem?_eq_some_iff.mp hi
      obtain ⟨_,y⟩ := List.getElem?_eq_some_iff.mp at_
      have := (List.Nodup.getElem_inj_iff once).mp (x.trans y.symm)
      omega
    cases mark : imported n with
    | true =>
      simp only [ite_true]
      refine Gives.ret ⟨k+1,_,w,on,rfl,placed',fun m => ?_⟩
      rw [weak m,front]
      by_cases same : m = n
      · subst same; simp [mark,new]
      · simp [same]
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine Gives.ret ⟨k+1,_,_,on,rfl,placed',fun m => ?_⟩
      rw [front]
      by_cases same : m = n
      · subst same; simp [mark]
      · simp [same,weak m]

/-! ### Cells -/

/-- What a cell is for: a symbol that only its object sees, or a name. -/
def key : Std.U32 × Option Symbol → Std.U32 ⊕ Symbol
  | (_,some symbol) => .inr symbol
  | (n,none) => .inl n

/-- What a map has for a symbol. -/
def look (m : HashMap Symbol Std.U64) (s : Symbol) : Option Std.U64 := (m.entries.find? fun e => decide (s = e.1)).map Prod.snd

/-- Both tables as one. -/
def both (t : Table Std.U32) (own : HashMap Symbol Std.U64) : Table (Std.U32 ⊕ Symbol) := Sum.elim t (look own)

theorem both_name (t own) (n : Std.U32) (a : Std.U64) : both (Function.update t n (some a)) own = Function.update (both t own) (.inl n) (some a) := by
  funext x
  cases x with
  | inl m => by_cases h : m = n <;> simp [both,Function.update,h]
  | inr s => simp [both,Function.update]

theorem both_own (t : Table Std.U32) (own : HashMap Symbol Std.U64) (s : Symbol) (a : Std.U64) :
    both t ⟨(s,a) :: own.entries⟩ = Function.update (both t own) (.inr s) (some a) := by
  funext x
  cases x with
  | inl m => simp [both,Function.update]
  | inr q => by_cases h : q = s <;> simp [both,look,Function.update,h]

/-- The walk over names and owners is before item number `k`. -/
def Pair (names : Slice NameId) (owners : Slice (Option Symbol))
    (it : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter NameId) (core.slice.iter.Iter (Option Symbol)))) (k : Nat) : Prop :=
  it.iter.fst = ⟨names,k⟩ ∧ it.iter.snd = ⟨owners,k⟩ ∧ it.count.val = k ∧ k ≤ names.val.length

theorem pair_is {names : Slice NameId} {owners : Slice (Option Symbol)} (same : owners.val.length = names.val.length) {it} {k : Nat} (here : Pair names owners it k) :
    Gives (core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
        (core.iter.traits.iterator.IteratorSliceIter NameId) (core.iter.traits.iterator.IteratorSliceIter (Option Symbol))) it) fun x =>
      (x.1 = none ∧ k = names.val.length) ∨ ∃ n o, x.1 = some (it.count,(n,o)) ∧ (names.val.zip owners.val)[k]? = some (n,o) ∧ Pair names owners x.2 (k+1) := by
  obtain ⟨one,two,rfl,top⟩ := here
  intro x run
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair,
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,one,two,core.iter.traits.iterator.IteratorSliceIter,
    core.slice.iter.IteratorSliceIter.next] at run
  by_cases lt : it.count.val < names.val.length
  · have lt' : it.count.val < owners.val.length := by omega
    simp only [show it.count.val < names.len by simpa [Slice.len] using lt,show it.count.val < owners.len by simpa [Slice.len] using lt',_root_.dite_true,
      bind_ok,uncurry] at run
    obtain ⟨c,add,run⟩ := bound run
    obtain rfl := ParseRun.same run
    refine .inr ⟨_,_,rfl,?_,rfl,rfl,ParseRun.plus add,lt⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt'⟩
  · simp only [show ¬ it.count.val < names.len by simpa [Slice.len] using lt,_root_.dite_false,bind_ok,uncurry] at run
    obtain rfl := ParseRun.same run
    exact .inl ⟨rfl,by omega⟩

/-- **Each cell gets the place of its entry**, for the name or the symbol that it is for. -/
theorem owned_placed {old : Table Std.U32} {own : HashMap Symbol Std.U64} {names : Slice NameId} {owners : Slice (Option Symbol)} {start stride : Std.U64}
    (same : owners.val.length = names.val.length) (once : ((names.val.zip owners.val).map key).Nodup)
    (small : start.val + names.val.length * stride.val < 2^63) :
    Gives (addresses.place_owned old own (names,owners) (start,stride)) fun (x : Table Std.U32 × HashMap Symbol Std.U64) =>
      Placed ((names.val.zip owners.val).map key) start.val stride.val (both old own) (both x.1 x.2) names.val.length := by
  unfold addresses.place_owned
  simp only [uncurry,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  unfold addresses.place_owned_loop
  refine Gives.loops (fun (x : core.iter.adapters.enumerate.Enumerate (core.iter.adapters.zip.Zip (core.slice.iter.Iter NameId) (core.slice.iter.Iter (Option Symbol))) ×
      Table Std.U32 × HashMap Symbol Std.U64) => ∃ k, Pair names owners x.1 k ∧ Placed ((names.val.zip owners.val).map key) start.val stride.val (both old own) (both x.2.1 x.2.2) k)
    (x := (⟨⟨⟨names,0⟩,⟨owners,0⟩⟩,0#usize⟩,old,own)) ?_ ⟨0,⟨rfl,rfl,rfl,Nat.zero_le _⟩,.none_⟩
  rintro ⟨it,t,m⟩ ⟨k,here,placed⟩
  dsimp only at here placed ⊢
  unfold addresses.place_owned_loop.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  rcases pair_is same here _ next with ⟨no,all⟩ | ⟨n,o,some_,at_,on⟩
  · dsimp only at no; subst no
    exact Gives.ret (all ▸ placed)
  · dsimp only at some_ on; subst some_
    obtain ⟨w,a,mul,mul',add,add',va⟩ := address_is (start := start) (stride := stride) (index := it.count) (by
      have := (List.getElem?_eq_some_iff.mp at_).1
      rw [here.2.2.1]; simp at this; omega) small
    have here_ : ((names.val.zip owners.val).map key)[k]? = some (key (n,o)) := by rw [List.getElem?_map,at_]; rfl
    have placed' := placed.next once here_ (a := a) (by rw [va,here.2.2.1])
    simp only [uncurry,lift,bind_ok,mul,mul',add,add']
    cases o with
    | none =>
      intro z run
      simp only [bald_macho_name_map.NameMap.insert,bind_ok] at run
      obtain rfl := ParseRun.same run
      refine ⟨k+1,on,?_⟩
      dsimp only; rw [both_name]; exact placed'
    | some s =>
      intro z run
      obtain ⟨⟨was,m'⟩,put,run⟩ := bound run
      obtain rfl := ParseRun.same run
      refine ⟨k+1,on,?_⟩
      simp only [std.collections.hash.map.HashMap.insert] at put
      obtain ⟨_,_,put⟩ := bound put
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same put)
      dsimp only; rw [both_own]; exact placed'

#print axioms owned_placed
#print axioms names_placed
#print axioms stubs_placed

end MachoCellPlaces
