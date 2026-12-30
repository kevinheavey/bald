import ResolveWalk
import Straight

/-! One symbol of a file and the global of its name, in GNU and LLD mode. In LLD mode a GNU unique
definition acts as a strong one here, which leaves out names that have a weak definition too. The
theorems say what a step returns. They do not say that it never panics. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_input_types (ObjectFile InputSymbolId)
open bald_resolve_types (Global Definition)
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- What a global has settled on so far. -/
structure Choice where
  rank : Nat
  def' : Definition

/-- Rank 0 is undefined, 1 weak, 2 tentative and 3 strong. No other state is reached. -/
private def Held (g : Global) (c : Choice) : Prop := g.rank.val = c.rank ∧ g.def = c.def' ∧ g.unique = 0#u8

/-- In LLD mode Bald gives a GNU unique definition the rank of a weak one and a mark. As long as no weak definition has the
name, it acts as a strong one. -/
def Holds (g : Global) (c : Choice) : Prop :=
  g.def = c.def' ∧ (g.rank.val = c.rank ∧ g.unique = 0#u8 ∨ c.rank = 3 ∧ g.rank = 1#u8 ∧ g.unique = 1#u8)

private theorem Held.holds {g : Global} {c : Choice} (h : Held g c) : Holds g c := ⟨h.2.1,.inl ⟨h.1,h.2.2⟩⟩

private theorem Holds.cases {g : Global} {c : Choice} (h : Holds g c) :
    Held g c ∨ c.rank = 3 ∧ g.def = c.def' ∧ g.rank = 1#u8 ∧ g.unique = 1#u8 := by
  obtain ⟨d,⟨r,u⟩ | ⟨c3,r,u⟩⟩ := h
  · exact .inl ⟨r,d,u⟩
  · exact .inr ⟨c3,d,r,u⟩

theorem Holds.empty {g : Global} {c : Choice} (h : Holds g c) : g.rank = 0#u8 ↔ c.rank = 0 := by
  rcases h.2 with ⟨rank,_⟩ | ⟨three,one,_⟩
  · exact ⟨fun h => by rw [← rank,h]; rfl,fun h => UScalar.eq_of_val_eq (rank.trans h)⟩
  · simp [three,one]

/-- The name stays. The mark is new only if `now`. -/
def Since (now : Prop) (g g' : Global) : Prop := g'.name = g.name ∧ (g'.unique = 1#u8 → g.unique = 1#u8 ∨ now)

/-- What is asked of a definition in LLD mode: a unique one never meets a weak one, and --allow-multiple-definition is not
given. `kind` is the binding of the new symbol. -/
def Alone (policy : bald_resolve_binding.DefinitionPolicy) (g : Global) (c : Choice) (kind : Nat) : Prop :=
  (policy.lld_duplicates = true → kind = 10 → policy.allow_multiple_def = false ∧ c.rank ≠ 1) ∧
    (g.unique = 1#u8 → policy.lld_duplicates = true ∧ policy.allow_multiple_def = false ∧ kind ≠ 2)

/-- A definition in a section or an absolute one. The second result reports a collision. `earlier` says that its file was loaded
before that of the old definition, and `many` is --allow-multiple-definition. -/
def define (c : Choice) (source : InputSymbolId) (weak earlier many : Bool) : Choice × Bool :=
  match c.rank with
  | 0 => (⟨if weak then 1 else 3,.Section source⟩,false)
  | 1 => if weak then (if earlier then ⟨1,.Section source⟩ else c,false) else (⟨3,.Section source⟩,false)
  | 2 => (if weak then c else ⟨3,.Section source⟩,false)
  | _ => (if !weak && many && earlier then ⟨3,.Section source⟩ else c,!weak)

/-- The order of loading decides between two weak definitions, and with --allow-multiple-definition between two strong ones. -/
def Asks (c : Choice) (weak many : Bool) : Prop := c.rank = 1 ∧ weak = true ∨ c.rank = 3 ∧ weak = false ∧ many = true

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem fresh : bald_resolve_types.UniqueState.Insts.CoreCmpPartialEqUniqueState.eq 0#u8 1#u8 = ok false := by
  simp [bald_resolve_types.UniqueState.Insts.CoreCmpPartialEqUniqueState.eq]

private theorem plain : bald_resolve_types.UniqueState.is_lost 0#u8 = ok false := by
  simp [bald_resolve_types.UniqueState.is_lost]

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem indexed {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    rw [same (h.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · simp [Slice.index_usize,inside] at h

/-- One definition of the selector, for a global that has no GNU unique history. -/
private theorem define_held {F G : Type} (load : core.ops.function.Fn F InputSymbolId Bool)
    (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit) (g : Global) (c : Choice) (h : Held g c)
    (known : c.rank < 4) (source : InputSymbolId) (binding : Std.U8) (policy : bald_resolve_binding.DefinitionPolicy)
    (single : policy.lld_duplicates = true → binding.val ≠ 10) (extracted : Bool) (f : F) (n : G)
    (out : Option bald_resolve_binding.Collision × Global)
    (ran : bald_resolve_binding.select load note g source binding policy extracted f n = ok out) :
    ∃ earlier, (∀ old, c.def' = .Section old → Asks c (binding.val == 2) policy.allow_multiple_def → load.call f old = ok earlier) ∧
      (Held out.2 (define c source (binding.val == 2) earlier policy.allow_multiple_def).1 ∧ out.2.name = g.name) ∧
      out.1.isSome = ((define c source (binding.val == 2) earlier policy.allow_multiple_def).2 && !policy.allow_multiple_def) := by
  obtain ⟨rank,def_,unique⟩ := h
  obtain ⟨lld,many⟩ := policy
  have other (l : lld = true) : (binding = 10#u8) = False := by
    simp only [eq_iff_iff,iff_false]
    exact fun h => single l (by rw [h]; rfl)
  have weak : (binding = 2#u8) ↔ binding.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have cases_ : c.rank = 0 ∨ c.rank = 1 ∨ c.rank = 2 ∨ c.rank = 3 := by omega
  have is (k : Std.U8) (e : c.rank = k.val) : g.rank = k := UScalar.eq_of_val_eq (rank.trans e)
  rcases cases_ with r | r | r | r
  · cases lld <;> cases many
    all_goals
      have r' := is 0#u8 r
      by_cases w : binding.val = 2
      all_goals
        simp only [bald_resolve_binding.select,r',weak,w,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,other,
          decide_false,bald_resolve_types.RANK_UNDEF,
          Bool.false_eq_true,ite_false,ite_true,bind_ok] at ran
        obtain ⟨o,_,ran⟩ := bound ran
        obtain ⟨b,_,ran⟩ := bound ran
        simp only [uncurry,ite_self,ok.injEq] at ran
        subst ran
        exact ⟨false,fun _ _ a => by simp [Asks,r] at a,by simp [Held,define,r,w,bald_resolve_types.RANK_WEAK,
          bald_resolve_types.RANK_STRONG,bald_resolve_types.UniqueState.NONE],by simp [define,r]⟩
  · cases lld <;> cases many
    all_goals
      have r' := is 1#u8 r
      by_cases w : binding.val = 2
      · simp +decide only [bald_resolve_binding.select,r',weak,w,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
          other,decide_false,bald_resolve_types.RANK_UNDEF,
          bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
          bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,
          Bool.false_eq_true,ite_false,ite_true,bind_ok] at ran
        obtain ⟨⟨d,e⟩,first,ran⟩ := bound ran
        have first : d = g.def ∧ ∀ old, g.def = .Section old → load.call f old = ok e := by
          cases def' : g.def <;> simp only [def',ok.injEq,Prod.mk.injEq] at first
          case Section old =>
            obtain ⟨b,call,first⟩ := bound first
            cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok,ok.injEq,Prod.mk.injEq] at first <;>
              obtain ⟨rfl,rfl⟩ := first <;> exact ⟨rfl,fun _ h => by cases h; exact call⟩
          all_goals exact ⟨first.1.symm,nofun⟩
        obtain ⟨rfl,call⟩ := first
        refine ⟨e,fun old h _ => call old (def_.trans h),?_⟩
        cases e
        · simp +decide only [uncurry,Bool.false_eq_true,ite_false,ite_true,bind_ok,ok.injEq] at ran
          subst ran
          simp [Held,define,r,w,def_]
        · simp +decide only [uncurry,Bool.false_eq_true,ite_false,ite_true,bind_ok,fresh] at ran
          obtain ⟨⟨d1,i,us,b1⟩,second,ran⟩ := bound ran
          obtain ⟨o,_,second⟩ := bound second
          obtain ⟨b3,_,second⟩ := bound second
          simp only [ok.injEq,Prod.mk.injEq] at second
          obtain ⟨rfl,rfl,rfl,rfl⟩ := second
          simp only [uncurry,ite_self,ok.injEq] at ran
          subst ran
          simp [Held,define,r,w]
      · simp +decide only [bald_resolve_binding.select,r',weak,w,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
          other,decide_false,bald_resolve_types.RANK_UNDEF,
          bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
          bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,
          Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
        try
          obtain ⟨clash,quiet,ran⟩ := bound ran
          have quiet : clash = false := by
            obtain ⟨o,_,quiet⟩ := bound quiet
            split at quiet <;> exact (same quiet).symm
          subst quiet
          simp +decide only [Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
        obtain ⟨⟨d1,i,us,b1⟩,second,ran⟩ := bound ran
        obtain ⟨o,_,second⟩ := bound second
        obtain ⟨b3,_,second⟩ := bound second
        simp only [ok.injEq,Prod.mk.injEq] at second
        obtain ⟨rfl,rfl,rfl,rfl⟩ := second
        simp only [uncurry,ite_self,ok.injEq] at ran
        subst ran
        exact ⟨false,fun _ _ a => by simp [Asks,r,w] at a,by simp [Held,define,r,w],by simp [define,r,w]⟩
  · cases lld <;> cases many
    all_goals
      have r' := is 2#u8 r
      by_cases w : binding.val = 2
      · simp +decide only [bald_resolve_binding.select,r',weak,w,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
          other,decide_false,bald_resolve_types.RANK_UNDEF,
          bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
          bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,
          Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
        simp only [ok.injEq] at ran
        subst ran
        exact ⟨false,fun _ _ a => by simp [Asks,r] at a,by simp [Held,define,r,w,rank,def_,unique],by simp [define,r,w]⟩
      · simp +decide only [bald_resolve_binding.select,r',weak,w,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
          other,decide_false,bald_resolve_types.RANK_UNDEF,
          bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
          bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,
          Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
        try
          obtain ⟨clash,quiet,ran⟩ := bound ran
          have quiet : clash = false := by
            obtain ⟨o,_,quiet⟩ := bound quiet
            split at quiet <;> exact (same quiet).symm
          subst quiet
          simp +decide only [Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
        obtain ⟨⟨d1,i,us,b1⟩,second,ran⟩ := bound ran
        obtain ⟨o,_,second⟩ := bound second
        obtain ⟨b3,_,second⟩ := bound second
        simp only [ok.injEq,Prod.mk.injEq] at second
        obtain ⟨rfl,rfl,rfl,rfl⟩ := second
        simp only [uncurry,ite_self,ok.injEq] at ran
        subst ran
        exact ⟨false,fun _ _ a => by simp [Asks,r] at a,by simp [Held,define,r,w],by simp [define,r,w]⟩
  · cases lld <;> cases many
    all_goals
      have r' := is 3#u8 r
      by_cases w : binding.val = 2
      all_goals
        simp +decide only [bald_resolve_binding.select,r',weak,w,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
          other,decide_false,bald_resolve_types.RANK_UNDEF,
          bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
          bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,
          Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
        first
          | (simp only [core.bool.Bool.then_some,decide_true,ite_true,bind_ok,ok.injEq] at ran
             subst ran
             exact ⟨false,fun _ _ a => by simp [Asks,r,w] at a,by simp [Held,define,r,w,rank,def_,unique],by simp [define,r,w]⟩)
          | (obtain ⟨⟨d,e⟩,first,ran⟩ := bound ran
             have first : d = g.def ∧ ∀ old, g.def = .Section old → load.call f old = ok e := by
               cases def' : g.def <;> simp only [def',ok.injEq,Prod.mk.injEq] at first
               case Section old =>
                 obtain ⟨b,call,first⟩ := bound first
                 cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,bind_ok,ok.injEq,Prod.mk.injEq] at first <;>
                   obtain ⟨rfl,rfl⟩ := first <;> exact ⟨rfl,fun _ h => by cases h; exact call⟩
               all_goals exact ⟨first.1.symm,nofun⟩
             obtain ⟨rfl,call⟩ := first
             refine ⟨e,fun old h _ => call old (def_.trans h),?_⟩
             cases e
             · simp +decide only [uncurry,Bool.false_eq_true,ite_false,ite_true,bind_ok,ok.injEq] at ran
               subst ran
               simp [Held,define,r,w,rank,def_,unique]
             · simp +decide only [uncurry,Bool.false_eq_true,ite_false,ite_true,bind_ok,fresh] at ran
               obtain ⟨⟨d1,i,us,b1⟩,second,ran⟩ := bound ran
               obtain ⟨o,_,second⟩ := bound second
               obtain ⟨b3,_,second⟩ := bound second
               simp only [ok.injEq,Prod.mk.injEq] at second
               obtain ⟨rfl,rfl,rfl,rfl⟩ := second
               simp only [uncurry,ite_self,ok.injEq] at ran
               subst ran
               simp [Held,define,r,w])

/-- One definition of the selector. -/
theorem define_exact {F G : Type} (load : core.ops.function.Fn F InputSymbolId Bool)
    (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit) (g : Global) (c : Choice) (h : Holds g c)
    (known : c.rank < 4) (source : InputSymbolId) (binding : Std.U8) (policy : bald_resolve_binding.DefinitionPolicy)
    (alone : Alone policy g c binding.val) (extracted : Bool) (f : F) (n : G)
    (out : Option bald_resolve_binding.Collision × Global)
    (ran : bald_resolve_binding.select load note g source binding policy extracted f n = ok out) :
    ∃ earlier, (∀ old, c.def' = .Section old → Asks c (binding.val == 2) policy.allow_multiple_def → load.call f old = ok earlier) ∧
      (Holds out.2 (define c source (binding.val == 2) earlier policy.allow_multiple_def).1 ∧
        Since (policy.lld_duplicates = true ∧ binding.val = 10) g out.2) ∧
      out.1.isSome = ((define c source (binding.val == 2) earlier policy.allow_multiple_def).2 && !policy.allow_multiple_def) := by
  by_cases ordinary : g.unique = 0#u8 ∧ (policy.lld_duplicates = true → binding.val ≠ 10)
  · have held : Held g c := by
      rcases h.cases with h | ⟨_,_,_,u⟩
      · exact h
      · rw [ordinary.1] at u; cases u
    obtain ⟨e,asked,⟨now,name_⟩,hit⟩ := define_held load note g c held known source binding policy ordinary.2 extracted f n out ran
    refine ⟨e,asked,⟨now.holds,name_,fun u => ?_⟩,hit⟩
    rw [now.2.2] at u; cases u
  obtain ⟨lld,many⟩ := policy
  have mode : lld = true ∧ many = false := by
    rcases h.cases with h | ⟨_,_,_,u⟩
    · have : lld = true ∧ binding.val = 10 := by simpa [h.2.2] using ordinary
      exact ⟨this.1,(alone.1 this.1 this.2).1⟩
    · exact ⟨(alone.2 u).1,(alone.2 u).2.1⟩
  obtain ⟨rfl,rfl⟩ := mode
  have weak : (binding = 2#u8) ↔ binding.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have uniq : (binding = 10#u8) ↔ binding.val = 10 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have chosen : bald_resolve_types.UniqueState.Insts.CoreCmpPartialEqUniqueState.eq 1#u8 1#u8 = ok true := by
    simp [bald_resolve_types.UniqueState.Insts.CoreCmpPartialEqUniqueState.eq]
  have still : core.cmp.PartialEq.ne.trait_default bald_resolve_types.UniqueState.Insts.CoreCmpPartialEqUniqueState 1#u8 1#u8 = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,chosen]
  have h_ := h
  rcases h.cases with h | ⟨r,def_,rank,unique⟩
  · obtain ⟨rank,def_,unique⟩ := h
    have ten : binding.val = 10 := by simpa [unique] using ordinary
    have w : ¬binding.val = 2 := by omega
    have low := (alone.1 rfl ten).2
    have is (k : Std.U8) (e : c.rank = k.val) : g.rank = k := UScalar.eq_of_val_eq (rank.trans e)
    have cases_ : c.rank = 0 ∨ c.rank = 2 ∨ c.rank = 3 := by omega
    rcases cases_ with r | r | r
    · have r' := is 0#u8 r
      simp +decide only [bald_resolve_binding.select,r',weak,uniq,ten,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
        bald_resolve_types.RANK_UNDEF,decide_true,ite_false,ite_true,bind_ok] at ran
      obtain ⟨o,_,ran⟩ := bound ran
      obtain ⟨b,_,ran⟩ := bound ran
      simp only [uncurry,ite_self,ok.injEq] at ran
      subst ran
      exact ⟨false,fun _ _ a => by simp [Asks,r] at a,⟨⟨by simp [define,r,w],.inr ⟨by simp [define,r,w],
        by simp [bald_resolve_types.RANK_WEAK],by simp [bald_resolve_types.UniqueState.SELECTED]⟩⟩,rfl,fun _ => .inr ⟨rfl,ten⟩⟩,by simp [define,r]⟩
    · have r' := is 2#u8 r
      simp +decide only [bald_resolve_binding.select,r',weak,uniq,ten,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
        bald_resolve_types.RANK_UNDEF,bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
        bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,decide_true,
        Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry] at ran
      obtain ⟨clash,quiet,ran⟩ := bound ran
      have quiet : clash = false := by
        obtain ⟨o,_,quiet⟩ := bound quiet
        split at quiet <;> exact (same quiet).symm
      subst quiet
      simp +decide only [Bool.false_eq_true,ite_false,bind_ok,uncurry] at ran
      obtain ⟨⟨d1,i,us,b1⟩,second,ran⟩ := bound ran
      obtain ⟨o,_,second⟩ := bound second
      obtain ⟨b3,_,second⟩ := bound second
      simp only [ok.injEq,Prod.mk.injEq] at second
      obtain ⟨rfl,rfl,rfl,rfl⟩ := second
      simp only [uncurry,ite_self,ok.injEq] at ran
      subst ran
      exact ⟨false,fun _ _ a => by simp [Asks,r] at a,⟨⟨by simp [define,r,w],.inr ⟨by simp [define,r,w],rfl,rfl⟩⟩,rfl,fun _ => .inr ⟨rfl,ten⟩⟩,by simp [define,r]⟩
    · have r' := is 3#u8 r
      simp +decide only [bald_resolve_binding.select,r',weak,uniq,ten,unique,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
        bald_resolve_types.RANK_UNDEF,bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
        bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,fresh,plain,decide_true,
        Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry,core.bool.Bool.then_some] at ran
      have ran := same ran
      subst ran
      exact ⟨false,fun _ _ a => by simp [Asks,r] at a,⟨by simpa [define,r] using h_,rfl,.inl⟩,by simp [define,r,w]⟩
  · have w := (alone.2 unique).2.2
    by_cases ten : binding.val = 10
    all_goals
      simp +decide only [bald_resolve_binding.select,rank,weak,w,uniq,ten,unique,chosen,still,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
        bald_resolve_types.RANK_UNDEF,bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,
        bald_resolve_types.UniqueState.SELECTED,bald_resolve_types.UniqueState.NONE,decide_true,decide_false,
        Bool.false_eq_true,ite_false,ite_true,bind_ok,uncurry,core.bool.Bool.then_some] at ran
      obtain ⟨clash,quiet,ran⟩ := bound ran
      have quiet : clash = true := by
        obtain ⟨o,ask,quiet⟩ := bound quiet
        have ask : o = true := (same ask).symm
        subst ask
        exact (same quiet).symm
      subst quiet
      have ran := same ran
      subst ran
      exact ⟨false,fun _ _ a => by simp [Asks,r] at a,⟨by simpa [define,r] using h_,rfl,.inl⟩,by simp [define,r,w]⟩

/-- What a tentative definition does. `align` is a power of two. -/
def allot (c : Choice) (size align : Std.U64) : Choice :=
  match c.rank, c.def' with
  | 3, _ => c
  | 2, .Common s a => ⟨2,.Common (core.cmp.impls.OrdU64.max s size) (core.cmp.impls.OrdU64.max a align)⟩
  | 2, _ => c
  | _, _ => ⟨2,.Common (core.cmp.impls.OrdU64.max 0#u64 size) (core.cmp.impls.OrdU64.max 0#u64 align)⟩

/-- Bald rounds an alignment up to a power of two. -/
def Rounds (raw align : Std.U64) : Prop :=
  ∃ a, bald_arithmetic.Pow2Alignment.round_up_saturating raw = ok a ∧ bald_arithmetic.Pow2Alignment.get a = ok align

private theorem merged {previous : Std.U64 × Std.U64} {size raw : Std.U64} {out : Std.U64 × Std.U64}
    (ran : bald_resolve_binding.merge_common previous size raw = ok out) :
    ∃ align, Rounds raw align ∧ out = (core.cmp.impls.OrdU64.max previous.1 size,core.cmp.impls.OrdU64.max previous.2 align) := by
  simp only [bald_resolve_binding.merge_common,lift,bind_ok] at ran
  obtain ⟨a,round,ran⟩ := bound ran
  obtain ⟨align,get,ran⟩ := bound ran
  exact ⟨align,⟨a,round,get⟩,(same ran).symm⟩

private theorem allot_held {G : Type} (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit)
    (g : Global) (c : Choice) (h : Held g c) (known : c.rank < 4) (size raw : Std.U64) (kind : Std.U8)
    (sections : Slice Std.U32) (index : Std.Usize) (n : G) (out : Global × Slice Std.U32)
    (ran : bald_resolve_binding.select_common_with_sections note g size raw kind sections index n = ok out) :
    ∃ align, (c.rank ≠ 3 → (c.rank = 2 → ∃ s a, c.def' = .Common s a) → Rounds raw align) ∧ Held out.1 (allot c size align) ∧ out.1.name = g.name := by
  obtain ⟨rank,def_,unique⟩ := h
  have cases_ : c.rank = 0 ∨ c.rank = 1 ∨ c.rank = 2 ∨ c.rank = 3 := by omega
  have is (k : Std.U8) (e : c.rank = k.val) : g.rank = k := UScalar.eq_of_val_eq (rank.trans e)
  obtain ⟨⟨b,g1⟩,first,ran⟩ := bound ran
  have same : out.1 = g1 := by
    simp only [uncurry] at ran
    split at ran
    · obtain ⟨⟨o,back⟩,_,ran⟩ := bound ran
      cases o <;> simp only [uncurry,ok.injEq] at ran <;> exact congrArg Prod.fst ran.symm
    · exact congrArg Prod.fst (same ran).symm
  rw [same]
  clear ran same
  rcases cases_ with r | r | r | r
  · have r' := is 0#u8 r
    simp only [bald_resolve_binding.select_common,r',unique,bald_resolve_types.RANK_UNDEF,
      bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,UScalar.ofNatCore,
      bald_resolve_types.UniqueState.SELECTED,fresh,ite_false,ite_true,Bool.false_eq_true,bind_ok,uncurry] at first
    obtain ⟨t,mid,first⟩ := bound first
    obtain ⟨o,_,mid⟩ := bound mid
    obtain ⟨b4,_,mid⟩ := bound mid
    obtain ⟨m,merge,mid⟩ := bound mid
    obtain ⟨align,rounds,rfl⟩ := merged merge
    simp only [uncurry,bald_resolve_types.Global.set_unresolved_type,lift,bind_ok] at mid
    have mid := same mid
    subst mid
    simp only [uncurry,ite_self] at first
    have first := congrArg Prod.snd (same first)
    subst first
    exact ⟨align,fun _ _ => rounds,⟨by rw [allot.eq_def]; simp only [r]; exact ⟨rfl,rfl,rfl⟩,rfl⟩⟩
  · have r' := is 1#u8 r
    simp only [bald_resolve_binding.select_common,r',unique,bald_resolve_types.RANK_UNDEF,
      bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,UScalar.ofNatCore,
      bald_resolve_types.UniqueState.SELECTED,fresh,ite_false,ite_true,Bool.false_eq_true,bind_ok,uncurry] at first
    obtain ⟨t,mid,first⟩ := bound first
    obtain ⟨u,eq_,mid⟩ := bound mid
    have : u = false := (same (fresh.symm.trans eq_)).symm
    subst this
    simp only [Bool.false_eq_true,ite_false] at mid
    obtain ⟨o,_,mid⟩ := bound mid
    obtain ⟨b4,_,mid⟩ := bound mid
    obtain ⟨m,merge,mid⟩ := bound mid
    obtain ⟨align,rounds,rfl⟩ := merged merge
    simp only [uncurry,bald_resolve_types.Global.set_unresolved_type,lift,bind_ok] at mid
    have mid := same mid
    subst mid
    simp only [uncurry,ite_self] at first
    have first := congrArg Prod.snd (same first)
    subst first
    exact ⟨align,fun _ _ => rounds,⟨by rw [allot.eq_def]; simp only [r]; exact ⟨rfl,rfl,rfl⟩,rfl⟩⟩
  · have r' := is 2#u8 r
    simp only [bald_resolve_binding.select_common,r',unique,bald_resolve_types.RANK_UNDEF,
      bald_resolve_types.RANK_WEAK,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_COMMON,UScalar.ofNatCore,
      bald_resolve_types.UniqueState.SELECTED,fresh,ite_false,ite_true,Bool.false_eq_true,bind_ok,uncurry] at first
    obtain ⟨t,mid,first⟩ := bound first
    obtain ⟨d,merge,mid⟩ := bound mid
    have mid := same mid
    subst mid
    simp only [uncurry,ite_self] at first
    have first := congrArg Prod.snd (same first)
    subst first
    cases def' : g.def <;> simp only [def'] at merge
    case Common s a =>
      obtain ⟨m,merge,done⟩ := bound merge
      obtain ⟨align,rounds,rfl⟩ := merged merge
      have done := same done
      subst done
      exact ⟨align,fun _ _ => rounds,⟨by rw [allot.eq_def,← def_,def']; simp only [r]; exact ⟨rfl,rfl,rfl⟩,rfl⟩⟩
    all_goals
      have merge := same merge
      subst merge
      refine ⟨0#u64,fun _ h => ?_,⟨by rw [allot.eq_def,← def_,def']; simp only [r]; exact ⟨r.symm,by rw [← def_,def'],rfl⟩,rfl⟩⟩
      obtain ⟨_,_,h⟩ := h r
      rw [← def_,def'] at h
      cases h
  · have stay : bald_resolve_binding.select_common note g size raw kind n = ok (false,g) := by
      have r' : g.rank = UScalar.ofNatCore 3 (by decide) := is 3#u8 r
      cases g
      simp only at r'
      subst r'
      simp [bald_resolve_binding.select_common,UScalar.ofNatCore]
    have first := congrArg Prod.snd (same (stay.symm.trans first))
    subst first
    exact ⟨0#u64,fun h => absurd r h,by simp [Held,allot,r,rank,def_,unique]⟩

/-- A tentative definition. A unique one stays, like a strong one. -/
theorem allot_exact {G : Type} (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit)
    (g : Global) (c : Choice) (h : Holds g c) (known : c.rank < 4) (size raw : Std.U64) (kind : Std.U8)
    (sections : Slice Std.U32) (index : Std.Usize) (n : G) (out : Global × Slice Std.U32) {now : Prop}
    (ran : bald_resolve_binding.select_common_with_sections note g size raw kind sections index n = ok out) :
    ∃ align, (c.rank ≠ 3 → (c.rank = 2 → ∃ s a, c.def' = .Common s a) → Rounds raw align) ∧ Holds out.1 (allot c size align) ∧ Since now g out.1 := by
  have h_ := h
  rcases h.cases with h | ⟨r,def_,rank,unique⟩
  · obtain ⟨align,rounds,after,name_⟩ := allot_held note g c h known size raw kind sections index n out ran
    refine ⟨align,rounds,after.holds,name_,fun u => ?_⟩
    rw [after.2.2] at u; cases u
  · have stay : bald_resolve_binding.select_common note g size raw kind n = ok (false,g) := by
      cases g
      simp only at rank unique
      subst rank unique
      simp [bald_resolve_binding.select_common,UScalar.ofNatCore,bald_resolve_types.UniqueState.SELECTED,
        bald_resolve_types.UniqueState.Insts.CoreCmpPartialEqUniqueState.eq]
    obtain ⟨⟨b,g1⟩,first,ran⟩ := bound ran
    have first := same (stay.symm.trans first)
    cases first
    have ran := same ran
    subst ran
    exact ⟨0#u64,fun h => absurd r h,by simpa [allot,r] using h_,rfl,.inl⟩

/-! ## One symbol -/

/-- The section of a symbol, if it has one. SHN_XINDEX moves the number to another table. -/
def sectionOf (f : ObjectFile) (i : Nat) : Option Nat := do
  let x ← f.symbols.val[i]?
  if x.st_shndx.val = 0xffff then (f.shndx_ext.val[i]?).map (·.val)
  else if x.st_shndx.val = 0 ∨ 0xff00 ≤ x.st_shndx.val then none else some x.st_shndx.val

/-- The symbol lies in a section that the file lost to another COMDAT group,
or that the linker leaves out (SHF_EXCLUDE). -/
def lost (f : ObjectFile) (mask : Option (Slice Bool)) (excludes : Bool) (i : Nat) : Bool :=
  (sectionOf f i).any fun s =>
    (excludes && (f.sections.val[s]?).any fun h => h.sh_flags.val.testBit 31) || mask.any (·.val.getD s false)

private theorem flagged (flags : Std.U64) :
    (flags &&& bald_elf_types.SHF_EXCLUDE != 0#u64) = flags.val.testBit 31 := by
  have zero : (flags &&& bald_elf_types.SHF_EXCLUDE != 0#u64) = (flags.bv &&& BitVec.twoPow 64 31 != 0#64) := by
    rw [Bool.eq_iff_iff]
    simp only [bald_elf_types.SHF_EXCLUDE,bne_iff_ne,ne_eq,not_iff_not]
    exact ⟨fun h => congrArg UScalar.bv h,fun h => UScalar.eq_of_val_eq (congrArg BitVec.toNat h)⟩
  rw [zero,BitVec.and_twoPow]
  change _ = flags.bv.toNat.testBit 31
  rw [BitVec.testBit_toNat]
  cases flags.bv.getLsbD 31 <;> decide

private theorem section_exact (f : ObjectFile) (i : Std.Usize) (out : Option bald_input_types.SectionId)
    (ran : bald_input_types.ObjectFile.sym_real_section f i = ok out) :
    out.map (fun s => (show Std.U32 from s).val) = sectionOf f i.val := by
  rw [bald_input_types.ObjectFile.sym_real_section] at ran
  obtain ⟨x,read,ran⟩ := bound ran
  rw [sectionOf,indexed read]
  have number (k : Std.U16) (n : Nat) (e : k.val = n) : x.st_shndx = k ↔ x.st_shndx.val = n :=
    ⟨fun h => by rw [h,e],fun h => UScalar.eq_of_val_eq (h.trans e.symm)⟩
  have undef := number 0#u16 0 rfl
  have wide := number 65535#u16 0xffff rfl
  have reserve : x.st_shndx < 65280#u16 ↔ x.st_shndx.val < 0xff00 := by simp [UScalar.lt_equiv]
  simp only [bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_XINDEX,bne_iff_ne,ne_eq,
    undef,wide,reserve] at ran
  have table (ran : (do
      let i1 ← Slice.index_usize f.shndx_ext i
      let si ← bald_input_types.SectionId.from_u32 i1
      ok (some si)) = ok out) : out.map (fun s => (show Std.U32 from s).val) = (f.shndx_ext.val[i.val]?).map (·.val) := by
    obtain ⟨w,at_,ran⟩ := bound ran
    rw [indexed at_]
    simp only [bald_input_types.SectionId.from_u32,bind_ok] at ran
    rw [← same ran]
  by_cases u : x.st_shndx.val = 0
  · simp only [u,not_true_eq_false,ite_false,Nat.reduceEqDiff,ok.injEq] at ran
    subst ran
    simp [u]
  · by_cases low : x.st_shndx.val < 0xff00
    · simp only [u,low,not_false_eq_true,ite_true,lift,bind_ok,bald_input_types.SectionId.from_u32] at ran
      rw [← same ran]
      have : x.st_shndx.val ≠ 0xffff := by omega
      simp [u,this,Nat.not_le.mpr low]
    · by_cases w : x.st_shndx.val = 0xffff
      · simp only [u,low,w,not_false_eq_true,ite_true,ite_false] at ran
        simpa [w] using table ran
      · simp only [u,low,w,not_false_eq_true,ite_true,ite_false,ok.injEq] at ran
        subst ran
        simp [w,Nat.not_lt.mp low]

/-- What one symbol does to its global. `Rounds` and `earlier`
are what Bald computes for an alignment and for the order of two files. -/
inductive Step (files : Slice ObjectFile) (many : Bool) (fi : Nat) (f : ObjectFile) (x : bald_elf_abi.Sym) (gone : Bool) (i : Nat)
    (c : Choice) : Choice → Bool → Prop
  /-- A reference, or a definition that does not count. -/
  | keep : x.st_shndx.val = 0 ∨ gone = true → Step files many fi f x gone i c c false
  | tentative {align} : x.st_shndx.val = 0xfff2 → gone = false → (c.rank ≠ 3 → Rounds x.st_value align) →
      Step files many fi f x gone i c (allot c x.st_size align) false
  | definition {source earlier} : x.st_shndx.val ≠ 0 → x.st_shndx.val ≠ 0xfff2 → gone = false →
      (show Std.U32 from source.file).val = fi → (show Std.U32 from source.sym).val = i →
      (∀ old g, c.def' = .Section old → Asks c (x.st_info.val / 16 == 2) many →
        files.val[(show Std.U32 from old.file).val]? = some g →
          bald_input_origin.Origin.loaded_before f.origin g.origin = ok earlier) →
      Step files many fi f x gone i c (define c source (x.st_info.val / 16 == 2) earlier many).1
        (define c source (x.st_info.val / 16 == 2) earlier many).2

/-- A symbol that defines its name in a section or as an absolute value. -/
def Counts (x : bald_elf_abi.Sym) (gone : Bool) : Prop := x.st_shndx.val ≠ 0 ∧ x.st_shndx.val ≠ 0xfff2 ∧ gone = false

/-- A GNU unique definition in LLD mode. -/
def Marks (policy : bald_resolve_binding.DefinitionPolicy) (x : bald_elf_abi.Sym) (gone : Bool) : Prop :=
  policy.lld_duplicates = true ∧ x.st_info.val / 16 = 10 ∧ Counts x gone

/-- A tentative global always holds a size and alignment. -/
def Valid (c : Choice) : Prop := c.rank < 4 ∧ (c.rank = 2 → ∃ s a, c.def' = .Common s a)

/-- Its name stays, and everything else in a global can change without an effect on the choice. -/
private def Keeps (g g' : Global) : Prop := g'.rank = g.rank ∧ g'.def = g.def ∧ g'.unique = g.unique ∧ g'.name = g.name

private theorem Keeps.holds {g g' : Global} {c : Choice} (k : Keeps g g') (h : Holds g c) : Holds g' c := by
  rw [Holds,k.1,k.2.1,k.2.2.1]; exact h

private theorem Keeps.since {g g' : Global} {now : Prop} (k : Keeps g g') : Since now g g' :=
  ⟨k.2.2.2,fun u => .inl (k.2.2.1.symm.trans u)⟩

private theorem typed {g g' : Global} {kind : Std.U8} (ran : bald_resolve_types.Global.set_unresolved_type g kind = ok g') :
    Keeps g g' := by
  simp only [bald_resolve_types.Global.set_unresolved_type,lift,bind_ok] at ran
  rw [← same ran]
  exact ⟨rfl,rfl,rfl,rfl⟩

private theorem demanded {g g' : Global} {ref : Option bald_resolve_types.StrongReference}
    (ran : bald_resolve_types.Global.set_strong_ref g ref = ok g') : Keeps g g' := by
  rcases ref with _ | _ | _ | _
  case some.File =>
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    rw [← same ran]; exact ⟨rfl,rfl,rfl,rfl⟩
  all_goals rw [← same ran]; exact ⟨rfl,rfl,rfl,rfl⟩

/-- The fields of a global, as Aeneas passes them on after a branch. -/
private abbrev Fields (σ : Type) [Foreign σ] := bald_global_name.ShortBytes (σ := σ) × Std.U32 × Definition × Std.U8 × Std.U8 × Std.U8 × Std.U8 ×
  bald_resolve_types.LostCopy × Bool × Bool × bald_resolve_types.UniqueState

private def Kept (g : Global) (t : Fields σ) : Prop := t.2.2.1 = g.def ∧ t.2.2.2.1 = g.rank ∧ t.2.2.2.2.2.2.2.2.2.2 = g.unique ∧ t.1 = g.name

private theorem seen {lld : Bool} {types types' : bald_resolve_shard_state.undefined.UndefinedTypes}
    {id : bald_resolve_shard_state.ShardGlobalId} {g g' : Global} {d : bald_resolve_shard_state.undefined.Declaration}
    (ran : bald_resolve_shard_state.undefined.UndefinedTypes.observe types lld id g d = ok (types',g')) : Keeps g g' := by
  obtain ⟨o,_,ran⟩ := bound ran
  obtain ⟨t,first,ran⟩ := bound ran
  have kept : Kept g t := by
    split at first
    · rw [← same first]; exact ⟨rfl,rfl,rfl,rfl⟩
    · split at first
      · rw [← same first]; exact ⟨rfl,rfl,rfl,rfl⟩
      · obtain ⟨g1,set,first⟩ := bound first
        obtain ⟨a,b,c⟩ := demanded set
        rw [← same first]; exact ⟨b,a,c⟩
  obtain ⟨sb,i,d',i1,i2,i3,i4,lc,b,b1,us⟩ := t
  obtain ⟨rfl,rfl,rfl,rfl⟩ := kept
  cases lld
  all_goals
    simp only [uncurry,Bool.false_eq_true,ite_false,ite_true] at ran
    repeat' first
      | (have e := congrArg Prod.snd (same ran)
         rw [← show _ = g' from e]; exact ⟨rfl,rfl,rfl,rfl⟩)
      | split at ran
      | (have e := congrArg Prod.snd (same ran)
         rw [← show _ = g' from e]; exact ⟨k.1,k.2.1,k.2.2⟩)
      | (obtain ⟨g1,set,ran⟩ := bound ran
         have k := typed set)
      | obtain ⟨_,_,ran⟩ := bound ran

private theorem observed {lld : Bool} {types types' : bald_resolve_shard_state.undefined.UndefinedTypes}
    {id : bald_resolve_shard_state.ShardGlobalId} {g g' : Global} {d : bald_resolve_shard_state.undefined.Declaration}
    {touched touched' : alloc.vec.Vec Std.U32}
    (ran : bald_resolve_binding.observe_reference lld types id g d touched = ok (types',g',touched')) : Keeps g g' := by
  have body {m : Result (Std.U8 × alloc.vec.Vec Std.U32)} (ran : (do
      let (i,v) ← m
      let (u,g1) ← bald_resolve_shard_state.undefined.UndefinedTypes.observe types lld id {g with tls := i} d
      ok (u,g1,v)) = ok (types',g',touched')) : Keeps g g' := by
    obtain ⟨⟨i,v⟩,_,ran⟩ := bound ran
    obtain ⟨⟨u,g1⟩,see,ran⟩ := bound ran
    have e : g1 = g' := congrArg (·.2.1) (same ran)
    rw [← e]
    have k := seen see
    exact ⟨k.1,k.2.1,k.2.2⟩
  rw [bald_resolve_binding.observe_reference] at ran
  split at ran
  · obtain ⟨o,_,ran⟩ := bound ran
    dsimp only at ran
    split at ran
    · obtain ⟨_,_,ran⟩ := bound ran
      split at ran
      · have e : g = g' := congrArg (·.2.1) (same ran)
        rw [← e]; exact ⟨rfl,rfl,rfl,rfl⟩
      · exact body ran
    · exact body ran
  · exact body ran

private theorem noted {files : Slice ObjectFile} {f : ObjectFile} {i : Std.Usize} {g g' : Global}
    {id : bald_resolve_shard_state.ShardGlobalId} {touched touched' : alloc.vec.Vec Std.U32}
    (ran : bald_resolve_shard_state.tls.record_definition files f i g id touched = ok (g',touched')) : Keeps g g' := by
  obtain ⟨⟨d,b⟩,first,ran⟩ := bound ran
  have : d = g.def := by
    cases def' : g.def <;> simp only [def'] at first <;> exact (congrArg Prod.fst (same first)).symm
  subst this
  simp only [uncurry,lift,bind_ok] at ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  split at ran
  · obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    obtain ⟨_,_,ran⟩ := bound ran
    rw [← show _ = g' from congrArg Prod.fst (same ran)]; exact ⟨rfl,rfl,rfl,rfl⟩
  · obtain ⟨_,_,ran⟩ := bound ran
    split at ran
    · obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      split at ran <;> rw [← show _ = g' from congrArg Prod.fst (same ran)] <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · rw [← show _ = g' from congrArg Prod.fst (same ran)]; exact ⟨rfl,rfl,rfl,rfl⟩

/-- Follow every way through the part that notes a definition that does not count. -/
local macro "passes" ran:ident h:ident away:ident g:ident c:ident : tactic => `(tactic|
  repeat' first
    | (have $ran := same $ran
       subst $ran
       exact ⟨$c,false,⟨Keeps.holds ⟨rfl,rfl,rfl,rfl⟩ $h,rfl,.inl⟩,.keep (.inr $away),rfl⟩)
    | split at $ran:ident
    | (have $ran := same $ran
       subst $ran
       exact ⟨$c,false,⟨Keeps.holds ⟨k.1,k.2.1,k.2.2⟩ $h,Keeps.since ⟨k.1,k.2.1,k.2.2⟩⟩,.keep (.inr $away),rfl⟩)
    | (obtain ⟨g1,set,$ran⟩ := bound $ran
       have k := typed set)
    | (obtain ⟨t,first,$ran⟩ := bound $ran
       have kept : Kept $g t := by
         repeat' first
           | (rw [← same first]; exact ⟨rfl,rfl,rfl,rfl⟩)
           | split at first
           | (rw [← same first]; exact ⟨b.2.1.trans a.2.1,b.1.trans a.1,b.2.2.1.trans a.2.2.1,b.2.2.2.trans a.2.2.2⟩)
           | (obtain ⟨g1,set,first⟩ := bound first
              have a := demanded set)
           | (obtain ⟨g2,set2,first⟩ := bound first
              have b := typed set2)
           | obtain ⟨_,_,first⟩ := bound first
       obtain ⟨sb,i3,d,i4,i5,i6,i7,lc1,b3,b4,us⟩ := t
       obtain ⟨ed,er,eu,en⟩ := kept
       simp only at ed er eu en
       subst ed er eu en
       simp only [uncurry,bind_ok] at $ran:ident)
    | obtain ⟨_,_,$ran⟩ := bound $ran)

/-- Noting the TLS type of a definition leaves the choice alone. -/
private theorem told {m : Result (Global × alloc.vec.Vec Std.U32)} {r : alloc.vec.Vec Std.U32 → ShardNotes} {g g0 : Global}
    {t : bald_global_name.ShortBytes (σ := σ) × Std.U32 × Definition × Std.U8 × Std.U8 × Std.U8 × Std.U8 ×
      bald_resolve_types.LostCopy × Bool × Bool × bald_resolve_types.UniqueState × ShardNotes}
    (k : Keeps g g0) (on : ∀ y, m = ok y → Keeps g0 y.1) (first : (do
      let (g1,v) ← m
      ok (g1.name,g1.strong,g1.def,g1.rank,g1.undef_type,g1.visibility,g1.tls,g1.lost_copy,g1.version_alias,
        g1.variant_cc,g1.unique,r v)) = ok t) :
    t.2.2.1 = g.def ∧ t.2.2.2.1 = g.rank ∧ t.2.2.2.2.2.2.2.2.2.2.1 = g.unique ∧ t.1 = g.name := by
  obtain ⟨y,run,first⟩ := bound first
  have a := on y run
  rw [← same first]
  exact ⟨a.2.1.trans k.2.1,a.1.trans k.1,a.2.2.1.trans k.2.2.1,a.2.2.2.trans k.2.2.2⟩

/-- Pass the part that notes the TLS type of a definition, whether it counts or not. -/
local macro "noting" ran:ident g:ident visible:ident variant:ident notes:ident : tactic => do
  let g0 ← `({$g with visibility := $visible, variant_cc := $variant})
  let r ← `(fun v => {$notes with tls_touched := v})
  `(tactic|
  (obtain ⟨_,_,$ran⟩ := bound $ran
   obtain ⟨t,first,$ran⟩ := bound $ran
   have kept : t.2.2.1 = Global.def $g ∧ t.2.2.2.1 = Global.rank $g ∧ t.2.2.2.2.2.2.2.2.2.2.1 = Global.unique $g ∧ t.1 = Global.name $g := by
     split at first
     · exact told (g0 := $g0) (r := $r) ⟨rfl,rfl,rfl,rfl⟩ (fun y run => noted (touched' := y.2) run) first
     · split at first
       · exact told (g0 := $g0) (r := $r) ⟨rfl,rfl,rfl,rfl⟩ (fun y run => noted (touched' := y.2) run) first
       · rw [← same first]; exact ⟨rfl,rfl,rfl,rfl⟩
   obtain ⟨sb,i4,d,i5,i6,i7,i8,lc,b2,b3,us,notes1⟩ := t
   obtain ⟨ed,er,eu,en⟩ := kept
   simp only at ed er eu en
   subst ed er eu en
   simp only [uncurry,bind_ok] at $ran:ident
   clear first))

/-- What `resolve_symbol` computes first: whether the linker leaves out the section of the symbol, and whether the symbol counts. -/
theorem lost_exact {f : ObjectFile} {i : Std.Usize} {mask : Option (Slice Bool)} {excludes excluded discarded : Bool}
    (first : (if excludes = true then do
        let o ← bald_input_types.ObjectFile.sym_real_section f i
        core.option.Option.is_some_and resolve_symbol.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool o f.sections
      else ok false) = ok excluded)
    (second : (if excluded = true then ok true else core.option.Option.is_some_and
        resolve_symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared8SliceBoolBool mask (f,i)) = ok discarded) :
    lost f mask excludes i.val = (excluded || discarded) ∧ (excluded = true → discarded = true) := by
  have out_ : excluded = (excludes && (sectionOf f i.val).any fun s => (f.sections.val[s]?).any fun h => h.sh_flags.val.testBit 31) := by
    cases ex : excludes
    · simp only [ex,Bool.false_eq_true,ite_false] at first
      simp [← same first]
    · simp only [ex,ite_true] at first
      obtain ⟨o,sect,first⟩ := bound first
      rw [← section_exact f i o sect]
      cases o with
      | none =>
        simp only [core.option.Option.is_some_and,ok.injEq] at first
        simp [← first]
      | some s =>
        have wide : (UScalar.cast .Usize (show Std.U32 from s)).val = (show Std.U32 from s).val := by simp
        simp only [core.option.Option.is_some_and,resolve_symbol.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool,
          resolve_symbol.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,
          bald_input_types.SectionId.index,lift,bind_ok] at first
        obtain ⟨header,at_,first⟩ := bound first
        have at_ := indexed at_
        rw [wide] at at_
        simp only [Option.map_some,Option.any_some,at_,Bool.true_and]
        rw [← same first,flagged]
  have lost_ : excluded = false → discarded = mask.any fun m => (sectionOf f i.val).any fun s => m.val.getD s false := by
    intro ex
    simp only [ex,Bool.false_eq_true,ite_false] at second
    cases mask with
    | none =>
      simp only [core.option.Option.is_some_and,ok.injEq] at second
      simp [← second]
    | some m =>
      simp only [core.option.Option.is_some_and,
        resolve_symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared8SliceBoolBool,
        resolve_symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared8SliceBoolBool.call_once] at second
      obtain ⟨o,sect,second⟩ := bound second
      rw [← section_exact f i o sect]
      cases o with
      | none =>
        simp only [core.option.Option.is_some_and,ok.injEq] at second
        simp [← second]
      | some s =>
        have wide : (UScalar.cast .Usize (show Std.U32 from s)).val = (show Std.U32 from s).val := by simp
        simp only [core.option.Option.is_some_and,
          resolve_symbol.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool,
          resolve_symbol.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,
          bald_input_types.SectionId.index,lift,bind_ok] at second
        have at_ := indexed second
        rw [wide] at at_
        simp [at_]
  have both : lost f mask excludes i.val =
      ((excludes && (sectionOf f i.val).any fun s => (f.sections.val[s]?).any fun h => h.sh_flags.val.testBit 31) ||
        mask.any fun m => (sectionOf f i.val).any fun s => m.val.getD s false) := by
    unfold lost
    cases sectionOf f i.val <;> cases mask <;> simp
  cases ex : excluded
  · rw [both,← out_,← lost_ ex,ex]; simp
  · rw [both,← out_,ex]
    simp only [ex,ite_true] at second
    simp [← same second]

/-- `resolve_symbol` takes one step for each occurrence of a name, and leaves the name itself alone. -/
theorem step_exact (files : Slice ObjectFile) (fi i : Std.Usize) (f : ObjectFile) (mask : Option (Slice Bool))
    (excludes wrapped : Bool) (g : Global) (c : Choice) (h : Holds g c) (valid : Valid c)
    (policy : bald_resolve_binding.DefinitionPolicy)
    (alone : ∀ x, f.symbols.val[i.val]? = some x → Counts x (lost f mask excludes i.val) → Alone policy g c (x.st_info.val / 16))
    (narrow : fi.val < 2^32 ∧ i.val < 2^32)
    (gidx : bald_resolve_shard_state.ShardGlobalId) (sections : Slice Std.U32) (notes : ShardNotes)
    (out : Option bald_resolve_binding.Collision × Global × Slice Std.U32 × ShardNotes)
    (ran : resolve_symbol files policy (fi,f) i mask excludes wrapped g gidx sections notes = ok out) :
    ∃ x next hit, f.symbols.val[i.val]? = some x ∧ (Holds out.2.1 next ∧
        Since (Marks policy x (lost f mask excludes i.val)) g out.2.1) ∧
      Step files policy.allow_multiple_def fi.val f x (lost f mask excludes i.val) i.val c next hit ∧
      out.1.isSome = (hit && !policy.allow_multiple_def) := by
  obtain ⟨lld,many⟩ := policy
  cases lld
  all_goals
    simp only [resolve_symbol,uncurry,Bool.false_eq_true,ite_false,ite_true,lift,bind_ok] at ran
    obtain ⟨x,read,ran⟩ := bound ran
    obtain ⟨excluded,first,ran⟩ := bound ran
    obtain ⟨variant,_,ran⟩ := bound ran
    obtain ⟨discarded,second,ran⟩ := bound ran
  -- LLD ignores the visibility of a wrapped name.
  case' true => obtain ⟨_,_,ran⟩ := bound ran
  all_goals
    obtain ⟨visible,_,ran⟩ := bound ran
    refine ⟨x,?_⟩
    simp only [indexed read,true_and]
    have undef : bald_elf_abi.Sym.is_undef x = ok (decide (x.st_shndx.val = 0)) := by
      simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,ok.injEq,decide_eq_decide]
      exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    have tentative : bald_elf_abi.Sym.is_common x = ok (decide (x.st_shndx.val = 0xfff2)) := by
      simp only [bald_elf_abi.Sym.is_common,bald_elf_abi.SHN_COMMON,ok.injEq,decide_eq_decide]
      exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    have gone := lost_exact first second
    simp only [undef,tentative,bind_ok,decide_eq_true_eq] at ran
    by_cases u : x.st_shndx.val = 0
    · simp only [u,ite_true] at ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨⟨types,g1,v⟩,see,ran⟩ := bound ran
      have ran := same ran
      subst ran
      have k := observed see
      exact ⟨c,false,⟨k.holds h,k.2.2.2,fun new => .inl (k.2.2.1.symm.trans new)⟩,.keep (.inl u),rfl⟩
    · simp only [u,ite_false] at ran
      have away' (on : discarded = true) : lost f mask excludes i.val = true := by rw [gone.1,on]; simp
      by_cases ex : excluded = true
      · have away := away' (gone.2 ex)
        simp only [ex,gone.2 ex,ite_true] at ran
        obtain ⟨_,_,ran⟩ := bound ran
        split at ran
        · passes ran h away g c
        · noting ran g visible variant notes
          passes ran h away g c
      · simp only [ex,ite_false,Bool.false_eq_true] at ran
        noting ran g visible variant notes
        by_cases disc : discarded = true
        · have away := away' disc
          simp only [disc,ite_true] at ran
          passes ran h away g c
        · have here : lost f mask excludes i.val = false := by
            rw [gone.1]; simp [ex,disc]
          simp only [disc,ite_false,Bool.false_eq_true] at ran
          obtain ⟨previous,_,ran⟩ := bound ran
          by_cases com : x.st_shndx.val = 0xfff2
          · simp only [com,ite_true] at ran
            obtain ⟨_,_,ran⟩ := bound ran
            obtain ⟨⟨g1,sections1⟩,pick,ran⟩ := bound ran
            obtain ⟨align,rounds,holds,name_⟩ := allot_exact _ _ c (by unfold Holds at h ⊢; exact h) valid.1 _ _ _ _ _ _ _ pick
            have result : out.1 = none ∧ out.2.1 = g1 := by
              simp only [uncurry] at ran
              split at ran
              · rw [← same ran]; exact ⟨rfl,rfl⟩
              · split at ran
                · obtain ⟨_,_,ran⟩ := bound ran
                  rw [← same ran]; exact ⟨rfl,rfl⟩
                · rw [← same ran]; exact ⟨rfl,rfl⟩
            rw [result.1,result.2]
            exact ⟨_,false,⟨holds,name_⟩,.tentative com here fun n => rounds n valid.2,rfl⟩
          · simp only [com,ite_false] at ran
            obtain ⟨source,made,ran⟩ := bound ran
            obtain ⟨binding,which,ran⟩ := bound ran
            obtain ⟨_,_,ran⟩ := bound ran
            obtain ⟨⟨hit,g1⟩,pick,ran⟩ := bound ran
            have weak : binding.val = x.st_info.val / 16 := by
              have which := same which
              rw [← which]
              change (x.st_info.bv.ushiftRight 4).toNat = x.st_info.bv.toNat / 16
              rw [BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
            obtain ⟨earlier,asked,⟨holds,name_⟩,clash⟩ := define_exact _ _ _ c (by unfold Holds at h ⊢; exact h) valid.1 source binding _
              (by have := alone x (indexed read) ⟨u,com,here⟩; rw [weak]; exact this) _ _ _ _ pick
            have made : (show Std.U32 from source.file).val = fi.val ∧ (show Std.U32 from source.sym).val = i.val := by
              have fit {n : Std.Usize} (h : n.val < 2^32) : massert (n ≤ UScalar.cast .Usize core.num.U32.MAX) = ok () ∧
                  (UScalar.cast .U32 n).val = n.val := by
                refine ⟨Straight.holds _ ?_,?_⟩
                · rw [UScalar.le_equiv]
                  simp only [UScalar.cast_val_eq]
                  change n.val ≤ 4294967295 % 2^System.Platform.numBits
                  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
                · rw [UScalar.cast_val_eq]
                  exact Nat.mod_eq_of_lt h
              simp only [bald_input_types.InputSymbolId.from_usize_unchecked,bald_input_types.FileId.from_usize_unchecked,
                bald_input_types.SymbolId.from_usize_unchecked,lift,bind_ok,(fit narrow.1).1,(fit narrow.2).1] at made
              rw [← same made]
              exact ⟨(fit narrow.1).2,(fit narrow.2).2⟩
            have result : out.1 = hit ∧ Holds out.2.1 (define c source (binding.val == 2) earlier many).1 ∧
                out.2.1.name = g1.name ∧ out.2.1.unique = g1.unique := by
              clear asked clash which made undef tentative gone away'
              obtain ⟨⟨d1,own⟩,look,ran⟩ := bound ran
              have kept : d1 = g1.def := by
                cases def' : g1.def <;> simp only [def'] at look
                case Section =>
                  obtain ⟨_,_,look⟩ := bound look
                  obtain ⟨_,_,look⟩ := bound look
                  exact (congrArg Prod.fst (same look)).symm
                all_goals exact (congrArg Prod.fst (same look)).symm
              subst kept
              change (if own = true then _ else _) = _ at ran
              split at ran
              · obtain ⟨_,_,ran⟩ := bound ran
                obtain ⟨_,_,ran⟩ := bound ran
                obtain ⟨⟨place,_⟩,_,ran⟩ := bound ran
                cases place with
                | none => rw [← same ran]; exact ⟨rfl,holds,rfl,rfl⟩
                | some _ =>
                  obtain ⟨_,_,ran⟩ := bound ran
                  obtain ⟨_,_,ran⟩ := bound ran
                  rw [← same ran]; exact ⟨rfl,holds,rfl,rfl⟩
              · rw [← same ran]; exact ⟨rfl,holds,rfl,rfl⟩
            rw [result.1]
            refine ⟨_,_,⟨result.2.1,result.2.2.1.trans name_.1,fun new => (name_.2 (result.2.2.2.symm.trans new)).imp_right fun a => ⟨a.1,weak ▸ a.2,u,com,here⟩⟩,?_,clash⟩
            rw [weak]
            refine .definition u com here made.1 made.2 fun old g' d why at_ => ?_
            have run := asked old d (by rw [weak]; exact why)
            simp only [resolve_symbol.closure_3.Insts.CoreOpsFunctionFnTupleInputSymbolIdBool.call,
              bald_input_types.FileId.index,bind_ok] at run
            obtain ⟨o,read_,run⟩ := bound run
            have := indexed read_
            have wide : (UScalar.cast .Usize (show Std.U32 from old.file)).val = (show Std.U32 from old.file).val := by simp
            rw [wide,at_] at this
            rw [Option.some.inj this]
            exact run

#print axioms step_exact
end bald_resolve_walk
