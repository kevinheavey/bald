import SizeReaders
import PartialLoop
import IteratorStream

/-! What an edit that changes the size of a symbol must lay out again. A relocation that reads a size has two types, a symbol
counts as resized unless its old size is known to be the same, a name with several old definitions has no known size, and
the readers are all the tables that spell a name. -/
open Aeneas Aeneas.Std Result ControlFlow bald_size_readers
open PartialLoop (Gives)
open IteratorStream (Reads)
namespace ReadersOfSize

/-- `R_X86_64_SIZE32` and `R_X86_64_SIZE64` are 32 and 33. -/
theorem reads_exact (arch : bald_elf_types.Arch) (kind : Std.U32) :
    reads_size arch kind = ok (match arch with | .X86_64 => decide (kind.val = 32 ∨ kind.val = 33) | _ => false) := by
  have same : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq arch .X86_64 = ok (match arch with | .X86_64 => true | _ => false) := by
    cases arch <;> simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,
      bald_elf_types.Arch.read_discriminant]
  unfold reads_size
  rw [same,bind_ok]
  cases arch <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  split
  · rfl
  · rfl
  · rename_i no no'
    congr 1
    symm
    rw [decide_eq_false_iff_not]
    rintro (h | h)
    · exact no (UScalar.eq_of_val_eq h)
    · exact no' (UScalar.eq_of_val_eq h)

/-- One step of a loop over a stream. -/
private theorem next {I T : Type} {f : I → Result (Option T × I)} {i j : I} {o : Option T} {left : List T} (read : Reads f i left)
    (ran : f i = ok (o,j)) : match o with | none => left = [] | some x => ∃ rest, left = x :: rest ∧ Reads f j rest := by
  cases read with
  | nil stop =>
    rw [stop] at ran
    obtain ⟨rfl,rfl⟩ : none = o ∧ _ = j := by simpa using ran
    rfl
  | cons step rest =>
    rw [step] at ran
    obtain ⟨rfl,rfl⟩ : some _ = o ∧ _ = j := by simpa using ran
    exact ⟨_,rfl,rest⟩

/-- **The names whose size may have changed**, in order. `was` is what `before` answer of a name. -/
theorem resized_exact {I F : Type} (it : core.iter.traits.iterator.Iterator I (Slice Std.U8 × Std.U64))
    (fn : core.ops.function.Fn F (Slice Std.U8) (Option Std.U64)) {i : I} {before : F} {xs : List (Slice Std.U8 × Std.U64)}
    (read : Reads it.next i xs) (was : Slice Std.U8 → Option Std.U64) (asks : ∀ s, fn.call before s = ok (was s)) :
    Gives (resized it fn i before) fun v => v.val = (xs.filter fun x => was x.1 ≠ some x.2).map (·.1) := by
  unfold resized resized_loop
  refine Gives.loops (fun x : I × alloc.vec.Vec (Slice Std.U8) => ∃ left, Reads it.next x.1 left ∧
    x.2.val ++ (left.filter fun x => was x.1 ≠ some x.2).map (·.1) = (xs.filter fun x => was x.1 ≠ some x.2).map (·.1)) ?_
    ⟨xs,read,by simp⟩
  rintro ⟨i,v⟩ ⟨left,read,same⟩
  dsimp only at read same ⊢
  unfold resized_loop.body
  refine Gives.step fun ⟨o,j⟩ ran => ?_
  have step := next read ran
  cases o with
  | none =>
    subst step
    exact Gives.ret (by simpa using same)
  | some x =>
    obtain ⟨name_,size⟩ := x
    obtain ⟨rest,rfl,after⟩ := step
    simp only [asks,bind_ok]
    refine Gives.step fun b differs => ?_
    have b_ : b = decide (was name_ ≠ some size) := by
      have ne : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption core.cmp.PartialEqU64) (was name_) (some size) =
          ok (decide (was name_ ≠ some size)) := by
        cases was name_ with
        | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
        | some a =>
          simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,UScalar.eq_equiv]
      rw [ne] at differs
      simpa using differs.symm
    subst b_
    by_cases h : was name_ = some size
    · simp only [h,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
      exact Gives.ret ⟨rest,after,by simpa [h] using same⟩
    · simp only [h,ne_eq,not_false_eq_true,decide_true,ite_true]
      refine Gives.step fun w push => Gives.ret ⟨rest,after,?_⟩
      rw [PartialLoop.pushed _ push]
      simpa [h] using same

/-- What a map answer of a name. -/
def answer {S : Type} (m : std.collections.hash.map.HashMap (Slice Std.U8) (Option S)) (n : List Std.U8) : Option (Option S) :=
  (m.entries.find? fun e => e.1.val = n).map (·.2)

/-- The one of a list that has just one. -/
def one {S : Type} : List S → Option (Option S)
  | [] => none
  | [s] => some (some s)
  | _ => some none

/-- The symbols with a name. -/
def named {S : Type} (xs : List (Slice Std.U8 × S)) (n : List Std.U8) : List S := (xs.filter fun x => x.1.val = n).map (·.2)

/-- A search finds the newest entry of a name. -/
private theorem found {S : Type} (k : Slice Std.U8) (l : List (Slice Std.U8 × Option S)) :
    std.collections.hash.map.search (core.borrow.Borrow.Blanket (Slice Std.U8)) (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))
      k l = ok ((l.find? fun e => e.1.val = k.val).map (·.2)) := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    have inj : Function.Injective (UScalar.val : Std.U8 → Nat) := fun a b h => UScalar.eq_of_val_eq h
    have eq_ : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 k e.1 = ok (decide (e.1.val = k.val)) := by
      refine (core.slice.cmp.PartialEqSlice.eq_u8 k e.1).trans (congrArg ok ?_)
      rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,(List.map_injective_iff.mpr inj).eq_iff]
      exact eq_comm
    simp only [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,ih,List.find?_cons]
    refine (Straight.pass (x := e.1) rfl _).trans ((Straight.pass (x := decide (e.1.val = k.val)) eq_ _).trans ?_)
    by_cases h : e.1.val = k.val <;> simp [h]

/-- An insertion tells the old entry of the name, and changes only what the map says of it. -/
private theorem put {S : Type} (m : std.collections.hash.map.HashMap (Slice Std.U8) (Option S)) (k : Slice Std.U8) (v : Option S)
    {r : Option (Option S) × std.collections.hash.map.HashMap (Slice Std.U8) (Option S)}
    (ran : std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))
      (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash))
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = ok r) :
    r.1 = answer m k.val ∧ ∀ n, answer r.2 n = if k.val = n then some v else answer m n := by
  have ran : (do
      let old ← std.collections.hash.map.search (core.borrow.Borrow.Blanket (Slice Std.U8))
        (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) k m.entries
      ok (old,(⟨(k,v) :: m.entries⟩ : std.collections.hash.map.HashMap (Slice Std.U8) (Option S)))) = ok r := ran
  rw [found,bind_ok] at ran
  simp only [ok.injEq] at ran
  subst ran
  refine ⟨rfl,fun n => ?_⟩
  by_cases h : k.val = n <;> simp [answer,h]

/-- **A name with one definition has it, and a name with several has none.** -/
theorem single_exact {T J S : Type} (source : core.iter.traits.collect.IntoIterator T (Slice Std.U8 × S) J) {t : T} {j : J}
    {xs : List (Slice Std.U8 × S)} (starts : source.into_iter t = ok j) (read : Reads source.iteratorInst.next j xs) :
    Gives (single source t) fun m => ∀ n, answer m n = one (named xs n) := by
  unfold single
  refine Gives.step fun m empty => ?_
  have empty : ok (⟨[]⟩ : std.collections.hash.map.HashMap (Slice Std.U8) (Option S)) = ok m := empty
  simp only [ok.injEq] at empty
  subst empty
  rw [starts,bind_ok]
  unfold single_loop
  refine Gives.loops (fun x : J × std.collections.hash.map.HashMap (Slice Std.U8) (Option S) => ∃ done left, xs = done ++ left ∧
    Reads source.iteratorInst.next x.1 left ∧ ∀ n, answer x.2 n = one (named done n)) ?_
    ⟨[],xs,rfl,read,fun n => rfl⟩
  rintro ⟨i,m⟩ ⟨done,left,rfl,read,same⟩
  dsimp only at read same ⊢
  unfold single_loop.body
  refine Gives.step fun ⟨o,j⟩ ran => ?_
  have step := next read ran
  cases o with
  | none =>
    subst step
    exact Gives.ret (by simpa using same)
  | some x =>
    obtain ⟨name_,symbol⟩ := x
    obtain ⟨rest,rfl,after⟩ := step
    dsimp only
    refine Gives.step fun ⟨old,m₁⟩ first => ?_
    have first := put m name_ (some symbol) first
    have now n : named (done ++ [(name_,symbol)]) n = named done n ++ if name_.val = n then [symbol] else [] := by
      simp only [named,List.filter_append,List.map_append]
      split <;> simp_all
    have join : done ++ (name_,symbol) :: rest = (done ++ [(name_,symbol)]) ++ rest := by simp
    have at_ := same name_.val
    dsimp only at first ⊢
    cases old with
    | none =>
      simp only [core.option.Option.is_some,Option.isSome]
      refine Gives.ret ⟨_,rest,join,after,fun n => ?_⟩
      rw [first.2,now]
      by_cases h : name_.val = n
      · subst h
        rw [← first.1] at at_
        have : named done name_.val = [] := by
          cases l : named done name_.val with
          | nil => rfl
          | cons a l' => rw [l] at at_; cases l' <;> simp [one] at at_
        simp [this,one]
      · simp [h,same]
    | some o =>
      simp only [core.option.Option.is_some,Option.isSome]
      refine Gives.step fun ⟨old₂,m₂⟩ second => ?_
      have second := put m₁ name_ none second
      dsimp only at second ⊢
      refine Gives.ret ⟨_,rest,join,after,fun n => ?_⟩
      rw [second.2,now,first.2]
      by_cases h : name_.val = n
      · subst h
        rw [← first.1] at at_
        cases l : named done name_.val with
        | nil => rw [l] at at_; simp [one] at at_
        | cons a l' => cases l' <;> simp [one]
      · simp [h,same]

/-- The candidates of one name: those that spell it join the tables, and one that cannot be read ends the search. -/
private theorem one_name {E C G : Type} (entries : core.iter.traits.iterator.Iterator C (Std.Usize × E))
    (spell : core.ops.function.Fn G (Std.Usize × E) (Option (Slice Std.U8))) {g : G} (reads : Std.Usize × E → Option (Slice Std.U8))
    (spells : ∀ e, spell.call g e = ok (reads e)) (x : Slice Std.U8) {c : C} {es : List (Std.Usize × E)} (read : Reads entries.next c es)
    (v : alloc.vec.Vec Std.Usize) :
    Gives (tables_loop0_loop0 entries spell c g v x) fun r => match r.2 with
      | some r => r = none ∧ ∃ e ∈ es, reads e = none
      | none => (∀ e ∈ es, reads e ≠ none) ∧ ∀ k, k ∈ r.1.val ↔ k ∈ v.val ∨ ∃ e ∈ es, reads e = some x ∧ e.1 = k := by
  unfold tables_loop0_loop0
  refine Gives.loops (fun s : C × alloc.vec.Vec Std.Usize => ∃ done left, es = done ++ left ∧ Reads entries.next s.1 left ∧
    (∀ e ∈ done, reads e ≠ none) ∧ ∀ k, k ∈ s.2.val ↔ k ∈ v.val ∨ ∃ e ∈ done, reads e = some x ∧ e.1 = k) ?_
    ⟨[],es,rfl,read,by simp,by simp⟩
  rintro ⟨i,w⟩ ⟨done,left,rfl,read,good,same⟩
  dsimp only at read same ⊢
  unfold tables_loop0_loop0.body
  refine Gives.step fun ⟨o,j⟩ ran => ?_
  have step := next read ran
  cases o with
  | none =>
    subst step
    exact Gives.ret ⟨by simpa using good,by simpa using same⟩
  | some e =>
    obtain ⟨rest,rfl,after⟩ := step
    refine Gives.step fun o₁ asked => ?_
    have asked : ok (reads e) = ok o₁ := (spells e).symm.trans asked
    simp only [ok.injEq] at asked
    subst asked
    have join : done ++ e :: rest = (done ++ [e]) ++ rest := by simp
    cases at_ : reads e with
    | none =>
      refine Gives.step fun flow branch => ?_
      have branch : ok (core.ops.control_flow.ControlFlow.Break none) = ok flow := branch
      simp only [ok.injEq] at branch
      subst branch
      refine Gives.step fun r none_ => Gives.ret ⟨?_,e,by simp,at_⟩
      have none_ : ok (none : Option (alloc.vec.Vec Std.Usize)) = ok r := none_
      simpa using none_.symm
    | some y =>
      simp only [core.option.Try.branch,bind_ok]
      have inj : Function.Injective (UScalar.val : Std.U8 → Nat) := fun a b h => UScalar.eq_of_val_eq h
      have eq_ : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 y x = ok (decide (y = x)) := by
        refine (core.slice.cmp.PartialEqSlice.eq_u8 y x).trans (congrArg ok ?_)
        rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq,(List.map_injective_iff.mpr inj).eq_iff]
        exact (Slice.eq_iff y x).symm
      rw [eq_,bind_ok]
      have fine : ∀ f ∈ done ++ [e], reads f ≠ none := by
        intro f hf
        rcases List.mem_append.mp hf with h | h
        · exact good f h
        · rw [List.mem_singleton.mp h,at_]; simp
      by_cases h : y = x
      · subst h
        simp only [decide_true,ite_true]
        refine Gives.step fun w' push => Gives.ret ⟨_,rest,join,after,fine,fun k => ?_⟩
        rw [PartialLoop.pushed _ push]
        simp only [List.mem_append,List.mem_singleton,same]
        constructor
        · rintro ((h | ⟨f,hf,h⟩) | rfl)
          · exact .inl h
          · exact .inr ⟨f,.inl hf,h⟩
          · exact .inr ⟨e,.inr rfl,at_,rfl⟩
        · rintro (h | ⟨f,hf | rfl,h⟩)
          · exact .inl (.inl h)
          · exact .inl (.inr ⟨f,hf,h⟩)
          · exact .inr h.2.symm
      · simp only [h,decide_false,Bool.false_eq_true,ite_false]
        refine Gives.ret ⟨_,rest,join,after,fine,fun k => ?_⟩
        simp only [List.mem_append,List.mem_singleton,same]
        constructor
        · rintro (h | ⟨f,hf,h⟩)
          · exact .inl h
          · exact .inr ⟨f,.inl hf,h⟩
        · rintro (h' | ⟨f,hf | rfl,h'⟩)
          · exact .inl h'
          · exact .inr ⟨f,hf,h'⟩
          · exact absurd (by simpa [at_] using h'.1) h

/-- **The tables that spell one of the names**, each once and in order. There is no answer if a candidate of a name cannot be
read. `like` are the candidates of a name and `reads` is what an entry spells. -/
theorem tables_exact {E C N F G : Type} (copy : core.marker.Copy E) (entries : core.iter.traits.iterator.Iterator C (Std.Usize × E))
    (names : core.iter.traits.iterator.Iterator N (Slice Std.U8)) (find : core.ops.function.Fn F (Slice Std.U8) C)
    (spell : core.ops.function.Fn G (Std.Usize × E) (Option (Slice Std.U8))) {n : N} {f : F} {g : G} {xs : List (Slice Std.U8)}
    (read : Reads names.next n xs) (like : Slice Std.U8 → List (Std.Usize × E)) (reads : Std.Usize × E → Option (Slice Std.U8))
    (finds : ∀ x, ∃ c, find.call f x = ok c ∧ Reads entries.next c (like x)) (spells : ∀ e, spell.call g e = ok (reads e)) :
    Gives (tables copy entries names find spell n f g) fun r => match r with
      | none => ∃ x ∈ xs, ∃ e ∈ like x, reads e = none
      | some v => (∀ x ∈ xs, ∀ e ∈ like x, reads e ≠ none) ∧ v.val.Pairwise (·.val < ·.val) ∧
          ∀ k, k ∈ v.val ↔ ∃ x ∈ xs, ∃ e ∈ like x, reads e = some x ∧ e.1 = k := by
  unfold tables tables_loop0
  have : Std.Antisymm fun a b : Std.Usize => a.val ≤ b.val := ⟨fun a b x y => UScalar.eq_of_val_eq (Nat.le_antisymm x y)⟩
  refine Gives.loops (fun s : N × alloc.vec.Vec Std.Usize => ∃ done left, xs = done ++ left ∧ Reads names.next s.1 left ∧
    (∀ x ∈ done, ∀ e ∈ like x, reads e ≠ none) ∧ ∀ k, k ∈ s.2.val ↔ ∃ x ∈ done, ∃ e ∈ like x, reads e = some x ∧ e.1 = k) ?_
    ⟨[],xs,rfl,read,by simp,by simp⟩
  rintro ⟨i,v⟩ ⟨done,left,rfl,read,good,same⟩
  dsimp only at read same ⊢
  unfold tables_loop0.body
  refine Gives.step fun ⟨o,j⟩ ran => ?_
  have step := next read ran
  cases o with
  | none =>
    subst step
    simp only [List.append_nil,lift,bind_ok,alloc.vec.Vec.deref_mut]
    refine Gives.step fun s sort => Gives.step fun d drop => Gives.ret ⟨good,?_,fun k => ?_⟩
    all_goals
      obtain ⟨s',sort',perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable_unsigned.spec core.cmp.OrdUsize v.slice)
      obtain rfl : s' = s := by rw [sort'] at sort; simpa using sort
      obtain ⟨d',drop',is⟩ := Straight.result (alloc.vec.Vec.dedup_sorted core.cmp.PartialEqUsize
        (fun a b => by simp [core.cmp.impls.PartialEqUsize.eq,liftFun2]) (fun a b => a.val ≤ b.val) ⟨s'⟩ order)
      obtain rfl : d' = d := by
        have drop : alloc.vec.Vec.dedup core.cmp.PartialEqUsize ⟨s'⟩ = ok d := drop
        rw [drop'] at drop; simpa using drop
    · have once : d'.val.Nodup := is ▸ List.nodup_dedup _
      have up : d'.val.Pairwise fun a b => a.val ≤ b.val := is ▸ order.sublist (List.dedup_sublist _)
      exact (up.and once).imp fun ⟨x,y⟩ => Nat.lt_of_le_of_ne x fun h => y (UScalar.eq_of_val_eq h)
    · rw [is,List.mem_dedup]
      exact (perm.mem_iff).trans (same k)
  | some x =>
    obtain ⟨rest,rfl,after⟩ := step
    obtain ⟨c,call,entries_⟩ := finds x
    refine Gives.step fun c' asked => ?_
    have asked : ok c = ok c' := call.symm.trans asked
    simp only [ok.injEq] at asked
    subst asked
    refine Gives.step fun ⟨w,out⟩ ran => ?_
    have inner := one_name entries spell reads spells x entries_ v _ ran
    dsimp only at inner ⊢
    cases out with
    | some r =>
      obtain ⟨rfl,e,mem,none_⟩ := inner
      exact Gives.ret ⟨x,by simp,e,mem,none_⟩
    | none =>
      obtain ⟨fine,is⟩ := inner
      refine Gives.ret ⟨done ++ [x],rest,by simp,after,?_,fun k => ?_⟩
      · intro y hy
        rcases List.mem_append.mp hy with h | h
        · exact good y h
        · rw [List.mem_singleton.mp h]; exact fine
      · rw [is,same]
        constructor
        · rintro (⟨y,hy,h⟩ | h)
          · exact ⟨y,by simp [hy],h⟩
          · exact ⟨x,by simp,h⟩
        · rintro ⟨y,hy,h⟩
          rcases List.mem_append.mp hy with g | g
          · exact .inl ⟨y,g,h⟩
          · rw [List.mem_singleton.mp g] at h; exact .inr h

#print axioms reads_exact
#print axioms resized_exact
#print axioms single_exact
#print axioms tables_exact
end ReadersOfSize
