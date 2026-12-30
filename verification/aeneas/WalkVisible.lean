import WalkKinds
import ShardTable

/-! The visibility of a name after the walk over the objects: the strictest that any of its symbols has. With
--allow-multiple-definition, GNU ld does not listen to a second strong definition, and LLD listens to all symbols but those that
--wrap gave another name. -/
open Aeneas Aeneas.Std Result
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace bald_resolve_walk
open bald_input_types (ObjectFile InputSymbolId)
open bald_resolve_types (Global)
open bald_resolve_shard_state (InitializedGlobals)
variable {σ : Type} [Foreign σ] {T R : Type}

/-- The stricter of two visibilities. Zero is the default, and of the others the smaller number is stricter. -/
def stricter (a b : Nat) : Nat := if a = 0 then b else if b = 0 then a else min a b

theorem stricter_zero (a : Nat) : stricter a 0 = a := by
  unfold stricter
  by_cases h : a = 0 <;> simp [h]

/-! ## Functions that leave the visibility alone -/

/-- The values that Aeneas passes around while a function changes a global, and what it means that the visibility in them is `v`. -/
private class Sees (α : Type) where
  sees : Std.U8 → α → Prop

private instance (priority := low) anything {α : Type} : Sees α := ⟨fun _ _ => True⟩
private instance (priority := low+1) both {α β : Type} [Sees α] [Sees β] : Sees (α × β) := ⟨fun v x => Sees.sees v x.1 ∧ Sees.sees v x.2⟩
private instance whole : Sees (Global (σ := σ)) := ⟨fun v g => g.visibility = v⟩
/-- The fields of a global, in their order. More can follow. -/
private instance fields {γ : Type} : Sees (bald_global_name.ShortBytes (σ := σ) × Std.U32 × bald_resolve_types.Definition × Std.U8 × Std.U8 × Std.U8 × γ) :=
  ⟨fun v x => x.2.2.2.2.2.1 = v⟩

private structure Spares {α : Type} [Sees α] (v : Std.U8) (m : Result α) : Prop where
  out : ∀ x, m = ok x → Sees.sees v x

private theorem Spares.ok {α : Type} [Sees α] {v : Std.U8} {x : α} (h : Sees.sees v x) : Spares v (ok x) :=
  ⟨fun y e => by have : x = y := by simpa using e
                 exact this ▸ h⟩

private theorem visible_bound {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem Spares.bind {α β : Type} [Sees α] [Sees β] {v : Std.U8} {m : Result α} {f : α → Result β}
    (first : Spares v m) (rest : ∀ x, Sees.sees v x → Spares v (f x)) : Spares v (m >>= f) := by
  refine ⟨fun y e => ?_⟩
  obtain ⟨x,at_,e⟩ := visible_bound e
  exact (rest x (first.out x at_)).out y e

private theorem Spares.unit {α : Type} [Sees α] {v : Std.U8} {m : Result α} (h : ∀ x : α, Sees.sees v x) : Spares v m := ⟨fun x _ => h x⟩

private theorem Spares.ite {α : Type} [Sees α] {v : Std.U8} {p : Prop} [Decidable p] {a b : Result α} (yes : Spares v a) (no : Spares v b) :
    Spares v (if p then a else b) := by
  split <;> assumption

/-- The visibility that a value at hand is known to have. -/
local macro "known" : tactic => `(tactic| first | rfl | trivial | exact ⟨trivial,rfl⟩ | assumption | (simp only [Sees.sees] at *; tauto))

/-- One step into a function. -/
local macro "enter" : tactic => `(tactic| first
  | exact Spares.unit fun _ => trivial
  | exact Spares.unit fun _ => ⟨trivial,trivial⟩
  | (with_reducible_and_instances refine Spares.ok ?_; known)
  | (with_reducible_and_instances refine Spares.bind ?_ ?_)
  | (with_reducible_and_instances refine Prod.forall.mpr ?_; intro _)
  | (intro x h; try simp only [uncurry])
  | (with_reducible_and_instances refine Spares.ite ?_ ?_)
  | split)

private theorem demand_leaves {v} {g : Global (σ := σ)} {r} (h : g.visibility = v) : Spares v (bald_resolve_types.Global.set_strong_ref g r) := by
  unfold bald_resolve_types.Global.set_strong_ref
  repeat' enter

private theorem kind_leaves {v} {g : Global (σ := σ)} {k} (h : g.visibility = v) : Spares v (bald_resolve_types.Global.set_unresolved_type g k) := by
  unfold bald_resolve_types.Global.set_unresolved_type
  repeat' enter

private theorem common_leaves {F : Type} {inst v} {g : Global (σ := σ)} {a b c} {d : F} (h : g.visibility = v) :
    Spares v (bald_resolve_binding.select_common inst g a b c d) := by
  unfold bald_resolve_binding.select_common
  repeat' first | (with_reducible_and_instances refine kind_leaves ?_; known) | enter

private theorem commons_leaves {F : Type} {inst v} {g : Global (σ := σ)} {a b c s i} {d : F} (h : g.visibility = v) :
    Spares v (bald_resolve_binding.select_common_with_sections inst g a b c s i d) := by
  unfold bald_resolve_binding.select_common_with_sections
  repeat' first | (with_reducible_and_instances refine common_leaves ?_; known) | enter

private theorem record_leaves {files f i v} {g : Global (σ := σ)} {a b} (h : g.visibility = v) :
    Spares v (bald_resolve_shard_state.tls.record_definition files f i g a b) := by
  unfold bald_resolve_shard_state.tls.record_definition
  repeat' enter

private theorem observe_leaves {s l i v} {g : Global (σ := σ)} {d} (h : g.visibility = v) :
    Spares v (bald_resolve_shard_state.undefined.UndefinedTypes.observe s l i g d) := by
  unfold bald_resolve_shard_state.undefined.UndefinedTypes.observe
  repeat' first | (with_reducible_and_instances refine demand_leaves ?_; known) | (with_reducible refine kind_leaves ?_; known) | enter

private theorem reference_leaves {l s i v} {g : Global (σ := σ)} {d w} (h : g.visibility = v) :
    Spares v (bald_resolve_binding.observe_reference l s i g d w) := by
  unfold bald_resolve_binding.observe_reference
  repeat' first | (with_reducible_and_instances refine observe_leaves ?_; known) | enter

private theorem select_leaves {F G : Type} {i1 i2 v} {g : Global (σ := σ)} {a b c d} {e : F} {f : G} (h : g.visibility = v) :
    Spares v (bald_resolve_binding.select i1 i2 g a b c d e f) := by
  unfold bald_resolve_binding.select
  repeat' enter

/-! ## One symbol -/

private theorem visible_same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem four {a : Std.U8} (h : a.val < 4) : a = 0#u8 ∨ a = 1#u8 ∨ a = 2#u8 ∨ a = 3#u8 := by
  have : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 := by omega
  rcases this with h | h | h | h
  · exact .inl (UScalar.eq_of_val_eq h)
  · exact .inr (.inl (UScalar.eq_of_val_eq h))
  · exact .inr (.inr (.inl (UScalar.eq_of_val_eq h)))
  · exact .inr (.inr (.inr (UScalar.eq_of_val_eq h)))

/-- `merge_visibility` takes the stricter one. -/
theorem merged_exact {a b out : Std.U8} (one : a.val < 4) (two : b.val < 4) (ran : bald_resolve_types.merge_visibility a b = ok out) :
    out.val = stricter a.val b.val := by
  have r0 : bald_resolve_types.merge_visibility.closure.Insts.CoreOpsFunctionFnTupleU8I32.call () 0#u8 = ok 0#i32 := rfl
  have r1 : bald_resolve_types.merge_visibility.closure.Insts.CoreOpsFunctionFnTupleU8I32.call () 1#u8 = ok 3#i32 := rfl
  have r2 : bald_resolve_types.merge_visibility.closure.Insts.CoreOpsFunctionFnTupleU8I32.call () 2#u8 = ok 2#i32 := rfl
  have r3 : bald_resolve_types.merge_visibility.closure.Insts.CoreOpsFunctionFnTupleU8I32.call () 3#u8 = ok 1#i32 := rfl
  rcases four one with rfl | rfl | rfl | rfl <;> rcases four two with rfl | rfl | rfl | rfl <;>
    simp [bald_resolve_types.merge_visibility,r0,r1,r2,r3] at ran <;>
    subst ran <;> rfl

private theorem visible_indexed {α : Type} {s : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  by_cases inside : i.val < s.val.length
  · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec s i inside)
    rw [visible_same (h.symm.trans run),is]
    exact List.getElem?_eq_getElem inside
  · simp [Slice.index_usize,inside] at h

/-- The visibility that the walk hears from a symbol. LLD does not listen if --wrap gave the symbol another name. -/
def spoken (policy : bald_resolve_binding.DefinitionPolicy) (wrapped : Bool) (x : bald_elf_abi.Sym) : Nat :=
  if policy.lld_duplicates && wrapped then 0 else x.st_other.val % 4

/-- What a symbol does to the visibility of its global. GNU ld ignores that of a second strong definition. -/
structure Heeds (policy : bald_resolve_binding.DefinitionPolicy) (wrapped strong : Bool) (x : bald_elf_abi.Sym) (g g' : Global (σ := σ)) : Prop where
  either : g'.visibility.val = stricter g.visibility.val (spoken policy wrapped x) ∨
    g'.visibility = g.visibility ∧ policy.lld_duplicates = false ∧ strong = true ∧ g.rank = 3#u8
  ignored : policy.lld_duplicates = false → policy.allow_multiple_def = true → strong = true → g.rank = 3#u8 → g'.visibility = g.visibility

private theorem masked (x : Std.U8) : (x &&& 3#u8).val = x.val % 4 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.val 2

/-- The symbol defines its name in a section or as an absolute value, and is not weak. -/
def Firm (x : bald_elf_abi.Sym) (gone : Bool) : Bool := x.st_shndx.val != 0 && !gone && x.st_shndx.val != 0xfff2 && x.st_info.val / 16 != 2

theorem visible_exact {files : Slice (ObjectFile (σ := σ))} {fi i : Std.Usize} {f : ObjectFile (σ := σ)} {mask : Option (Slice Bool)}
    {excludes wrapped : Bool} {g : Global (σ := σ)} (small : g.visibility.val < 4) {policy : bald_resolve_binding.DefinitionPolicy}
    {gidx : bald_resolve_shard_state.ShardGlobalId} {sections : Slice Std.U32} {notes : ShardNotes}
    {out : Option bald_resolve_binding.Collision × Global (σ := σ) × Slice Std.U32 × ShardNotes}
    (ran : resolve_symbol files policy (fi,f) i mask excludes wrapped g gidx sections notes = ok out) :
    ∃ x, f.symbols.val[i.val]? = some x ∧ Heeds policy wrapped (Firm x (lost f mask excludes i.val)) x g out.2.1 := by
  unfold resolve_symbol at ran
  simp only [uncurry] at ran
  obtain ⟨x,read,ran⟩ := visible_bound ran
  obtain ⟨excluded,first,ran⟩ := visible_bound ran
  obtain ⟨high,_,ran⟩ := visible_bound ran
  obtain ⟨variant,_,ran⟩ := visible_bound ran
  obtain ⟨discarded,second,ran⟩ := visible_bound ran
  obtain ⟨said,says_,ran⟩ := visible_bound ran
  obtain ⟨now,hears_,ran⟩ := visible_bound ran
  have kept : out.2.1.visibility = now := by
    have all : Spares now (ok out) := by
      rw [← ran]
      clear ran hears_ says_ second first read
      repeat' first
        | (with_reducible_and_instances refine reference_leaves ?_; known)
        | (with_reducible_and_instances refine commons_leaves ?_; known)
        | (with_reducible_and_instances refine record_leaves ?_; known)
        | (with_reducible_and_instances refine demand_leaves ?_; known)
        | (with_reducible_and_instances refine kind_leaves ?_; known)
        | enter
        | (refine select_leaves ?_; known)
    exact (all.out _ rfl).2.1
  clear ran
  have low : said.val = spoken policy wrapped x ∧ said.val < 4 := by
    unfold spoken
    have := masked x.st_other
    cases l : policy.lld_duplicates <;> cases w : wrapped <;> simp only [l,w,Bool.false_eq_true,ite_true,ite_false] at says_ <;>
      rw [← visible_same says_] <;> simp [this] <;> omega
  have gone := lost_exact first second
  refine ⟨x,visible_indexed read,?_⟩
  have undef : bald_elf_abi.Sym.is_undef x = ok (decide (x.st_shndx.val = 0)) := by
    simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,ok.injEq,decide_eq_decide]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have tentative : bald_elf_abi.Sym.is_common x = ok (decide (x.st_shndx.val = 0xfff2)) := by
    simp only [bald_elf_abi.Sym.is_common,bald_elf_abi.SHN_COMMON,ok.injEq,decide_eq_decide]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have weak : ∀ b, bald_elf_abi.Sym.binding x = ok b → b.val = x.st_info.val / 16 := by
    intro b h
    rw [← visible_same h]
    change (x.st_info.bv.ushiftRight 4).toNat = x.st_info.bv.toNat / 16
    rw [BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  have listens {v} (h : bald_resolve_types.merge_visibility g.visibility said = ok v) : v.val = stricter g.visibility.val (spoken policy wrapped x) := by
    rw [← low.1]; exact merged_exact small low.2 h
  -- Either the walk merges, or it ignores a second strong definition.
  have cases_ : now.val = stricter g.visibility.val (spoken policy wrapped x) ∧ ¬ (policy.lld_duplicates = false ∧ policy.allow_multiple_def = true ∧
        Firm x (lost f mask excludes i.val) = true ∧ g.rank = 3#u8 ∧ said ≠ 0#u8) ∨
      now = g.visibility ∧ policy.lld_duplicates = false ∧ Firm x (lost f mask excludes i.val) = true ∧ g.rank = 3#u8 := by
    have lost_ : lost f mask excludes i.val = discarded := by
      rw [gone.1]; cases ex : excluded
      · simp
      · simp [gone.2 ex]
    have top : bald_resolve_types.RANK_STRONG = 3#u8 := by unfold bald_resolve_types.RANK_STRONG; rfl
    have two (b : Std.U8) : ¬b = bald_elf_types.STB_WEAK ↔ b.val ≠ 2 := by
      have two_ : bald_elf_types.STB_WEAK = 2#u8 := by unfold bald_elf_types.STB_WEAK; rfl
      rw [two_]
      exact not_congr ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    rw [lost_]
    clear first second gone kept says_ lost_
    by_cases zero : said = 0#u8
    · subst zero
      simp only [bne_self_eq_false,Bool.false_eq_true,ite_false] at hears_
      refine .inl ⟨?_,by simp⟩
      rw [← low.1,← visible_same hears_]
      exact (stricter_zero _).symm
    · simp only [bne_iff_ne,ne_eq,zero,not_false_eq_true,ite_true] at hears_
      simp only [undef,tentative,bind_ok,top,decide_eq_true_eq] at hears_
      by_cases l : policy.lld_duplicates = true
      · simp only [l,ite_true] at hears_
        exact .inl ⟨listens hears_,by simp [l]⟩
      simp only [l,ite_false,Bool.false_eq_true] at hears_
      by_cases d : discarded = true
      · simp only [d,ite_true] at hears_
        exact .inl ⟨listens hears_,by simp [Firm,d]⟩
      simp only [d,ite_false,Bool.false_eq_true] at hears_
      have l : policy.lld_duplicates = false := by simpa using l
      have d : discarded = false := by simpa using d
      -- What happens to a second strong definition that the walk may ignore.
      have rest (ran : (if g.rank = 3#u8 then
            if x.st_shndx.val = 0 then bald_resolve_types.merge_visibility g.visibility said
            else if x.st_shndx.val = 0xfff2 then bald_resolve_types.merge_visibility g.visibility said
            else do
              let b ← bald_elf_abi.Sym.binding x
              if ¬b = bald_elf_types.STB_WEAK then ok g.visibility else bald_resolve_types.merge_visibility g.visibility said
          else bald_resolve_types.merge_visibility g.visibility said) = ok now) :
          now.val = stricter g.visibility.val (spoken policy wrapped x) ∧ ¬ (Firm x discarded = true ∧ g.rank = 3#u8) ∨
            now = g.visibility ∧ Firm x discarded = true ∧ g.rank = 3#u8 := by
        by_cases r : g.rank = 3#u8
        · simp only [r,ite_true] at ran
          split at ran
          · next u => exact .inl ⟨listens ran,by simp [Firm,u]⟩
          split at ran
          · next c => exact .inl ⟨listens ran,by simp [Firm,c]⟩
          next u c =>
          obtain ⟨b,which,ran⟩ := visible_bound ran
          have which := weak b which
          simp only [two,which] at ran
          split at ran
          · next w => exact .inr ⟨(visible_same ran).symm,by simp [Firm,u,c,d,w],r⟩
          · next w => exact .inl ⟨listens ran,by simp [Firm,w]⟩
        · simp only [r,ite_false] at ran
          exact .inl ⟨listens ran,by simp [r]⟩
      split at hears_
      · exact (rest hears_).imp (fun h => ⟨h.1,fun a => h.2 ⟨a.2.2.1,a.2.2.2.1⟩⟩) fun h => ⟨h.1,l,h.2⟩
      · next many =>
        obtain ⟨twin,_,hears_⟩ := visible_bound hears_
        split at hears_
        · exact (rest hears_).imp (fun h => ⟨h.1,fun a => h.2 ⟨a.2.2.1,a.2.2.2.1⟩⟩) fun h => ⟨h.1,l,h.2⟩
        · exact .inl ⟨listens hears_,fun a => many a.2.1⟩
  constructor
  · rw [kept]
    exact cases_.imp (·.1) id
  · intro l many firm rank
    rw [kept]
    rcases cases_ with ⟨same,not⟩ | ⟨same,_⟩
    · by_cases zero : said = 0#u8
      · apply UScalar.eq_of_val_eq
        rw [same,← low.1,zero]
        exact stricter_zero _
      · exact absurd ⟨l,many,firm,rank,zero⟩ not
    · exact same

#print axioms merged_exact
#print axioms visible_exact

/-! ## All symbols of a name -/

/-- The symbols of a name with whether --wrap gave each its name. -/
def mentions (inputs : Inputs (σ := σ)) (on : Contents) (done : List Place) (n : Nat) : List (Visit σ × Bool) :=
  (done.filter fun p => nameAt on p == n).filterMap fun p => (row inputs on p).map (·,(on.at_ p.1 p.2).wrapped)

theorem mentions_symbols (inputs : Inputs (σ := σ)) (on : Contents) (done : List Place) (n : Nat) :
    (mentions inputs on done n).map Prod.fst = symbolsOf inputs on done n := by
  simp only [mentions,symbolsOf,List.map_filterMap,Option.map_map]
  refine List.filterMap_congr fun p _ => ?_
  cases row inputs on p <;> rfl

/-- One more symbol: the visibility so far, and whether there was a strong definition. -/
def hear (policy : bald_resolve_binding.DefinitionPolicy) (s : Nat × Bool) (o : Visit σ × Bool) : Nat × Bool :=
  (if !policy.lld_duplicates && policy.allow_multiple_def && s.2 && o.1.strong then s.1 else stricter s.1 (spoken policy o.2 o.1.sym),
    s.2 || o.1.strong)

/-- **The visibility of a name**: the strictest of its symbols. With --allow-multiple-definition, GNU ld leaves out all strong
definitions but the first. -/
def visible (policy : bald_resolve_binding.DefinitionPolicy) (os : List (Visit σ × Bool)) : Nat := (os.foldl (hear policy) (0,false)).1

private theorem hear_strong (policy : bald_resolve_binding.DefinitionPolicy) (os : List (Visit σ × Bool)) (s : Nat × Bool) :
    (os.foldl (hear policy) s).2 = (s.2 || os.any fun o => o.1.strong) := by
  induction os generalizing s with
  | nil => simp
  | cons o os ih => rw [List.foldl_cons,ih]; simp [hear,Bool.or_assoc]

/-- A name has the highest rank exactly after a strong definition. -/
private theorem rank_strong {files : Slice (ObjectFile (σ := σ))} {os : List (Visit σ)} {c : Choice} {many clash : Bool}
    (steps : Steps files many os c clash) : c.rank = 3 ↔ os.any (·.strong) = true := by
  induction steps with
  | nil => simp [start]
  | @snoc os o c next hit clash prev step ih =>
    rw [List.any_append,Bool.or_eq_true,← ih]
    have kind := steps_kind prev
    cases step with
    | keep reason =>
      have : o.strong = false := by rcases reason with h | h <;> simp [Visit.strong,Visit.live,h]
      simp [this]
    | tentative common =>
      have : o.strong = false := by simp [Visit.strong,common]
      cases kind with
      | nothing | common => simp [this,allot,start]
      | placed _ _ rank => rcases rank with rfl | rfl <;> simp [this,allot]
    | @definition source earlier present plain live =>
      have : o.strong = !(o.sym.st_info.val / 16 == 2) := by simp [Visit.strong,Visit.live,present,plain,live,bne]
      simp only [List.any_cons,List.any_nil,Bool.or_false,this]
      generalize (o.sym.st_info.val / 16 == 2) = weak
      cases kind with
      | nothing | common => cases weak <;> simp [define,start]
      | placed _ _ rank => rcases rank with rfl | rfl <;> cases weak <;> cases earlier <;> cases many <;> simp [define]

/-- What a visit does to the visibility, in the words of the walk. -/
def Hears (inputs : Inputs (σ := σ)) (on : Contents) (p : Place) (g g' : Global (σ := σ)) : Prop :=
  g.visibility.val < 4 → ∃ o, row inputs on p = some o ∧ Heeds inputs.policy (on.at_ p.1 p.2).wrapped o.strong o.sym g g'

/-- `resolve_symbol` does this. -/
theorem hears_steady (inputs : Inputs (σ := σ)) (on : Contents) : Steady (Hears inputs on) inputs on := by
  intro f a file g s notes out readf _ ran small
  obtain ⟨x,read,heeds⟩ := visible_exact small ran
  refine ⟨_,by simp only [row,readf,read,Option.bind_eq_bind,Option.bind_some]; rfl,?_⟩
  exact heeds

/-- A table that needs to know nothing about a visit allows this one. -/
theorem LawfulFor.any {inst : Table (σ := σ) T} {on : Contents} {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop}
    (laws : Lawful inst on shows Inv) (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop) : LawfulFor Does inst on shows Inv where
  enter := laws.enter
  excludes := laws.excludes
  number := laws.number
  global t done f a g back inv here ran :=
    let ⟨old,after⟩ := laws.global t done f a g back inv here ran
    ⟨old,fun g' same _ => after g' same trivial⟩

private theorem stricter_small {a b : Nat} (h : a < 4) (k : b < 4) : stricter a b < 4 := by
  unfold stricter
  split <;> [skip; split] <;> omega

private theorem spoken_small (policy : bald_resolve_binding.DefinitionPolicy) (w : Bool) (x : bald_elf_abi.Sym) : spoken policy w x < 4 := by
  unfold spoken; split <;> omega

variable {inst : Table (σ := σ) T} {inputs : Inputs (σ := σ)} {on : Contents} {shows : T → Nat → Option (Global (σ := σ))}

/-- Two strong definitions are an error, unless the linker was asked to take the first. -/
def Single (policy : bald_resolve_binding.DefinitionPolicy) (os : List (Visit σ)) : Prop :=
  policy.lld_duplicates = true ∨ policy.allow_multiple_def = true ∨ (os.filter (·.strong)).length ≤ 1

private theorem trail_visible {Inv : T → Option Nat → List Place → Prop} (fresh : ∀ p g, Made inst on shows Inv p g → g.visibility = 0#u8) {n : Nat} {done : List Place} {shown : Option (Global (σ := σ))}
    (trail : Trail inst inputs on shows Inv (Hears inputs on) n done shown) (single : Single inputs.policy (symbolsOf inputs on done n)) :
    (shown = none → mentions inputs on done n = []) ∧
      ∀ g, shown = some g → g.visibility.val = visible inputs.policy (mentions inputs on done n) ∧ g.visibility.val < 4 := by
  induction trail with
  | nil => exact ⟨fun _ => rfl,fun g h => by cases h⟩
  | @other done p g trail away ih =>
    have same : mentions inputs on (done ++ [p]) n = mentions inputs on done n := by simp [mentions,List.filter_append,away]
    have same' : symbolsOf inputs on (done ++ [p]) n = symbolsOf inputs on done n := by simp [symbolsOf,List.filter_append,away]
    rw [same]; rw [same'] at single
    exact ih single
  | @visit done p old g g' c clash trail named was holds steps mark some_ does ih =>
    obtain ⟨o,at_⟩ := Option.isSome_iff_exists.mp some_
    have grown : mentions inputs on (done ++ [p]) n = mentions inputs on done n ++ [(o,(on.at_ p.1 p.2).wrapped)] := by
      simp [mentions,List.filter_append,named,at_]
    have grown' : symbolsOf inputs on (done ++ [p]) n = symbolsOf inputs on done n ++ [o] := by
      simp [symbolsOf,List.filter_append,named,at_]
    rw [grown'] at single
    have ih := ih (single.imp_right (Or.imp_right fun h => by
      rw [List.filter_append,List.length_append] at h; omega))
    have before : g.visibility.val = visible inputs.policy (mentions inputs on done n) ∧ g.visibility.val < 4 := by
      rcases was with was | ⟨none_,made⟩
      · exact ih.2 g was
      · rw [ih.1 none_,fresh p g made]; exact ⟨rfl,by decide⟩
    refine ⟨fun h => by (cases h),fun h e => ?_⟩
    obtain rfl := Option.some.inj e
    obtain ⟨o',at',heeds⟩ := does before.2
    obtain rfl := Option.some.inj (at_.symm.trans at')
    have strong_ : ((mentions inputs on done n).any fun o => o.1.strong) = (symbolsOf inputs on done n).any (·.strong) := by
      rw [← mentions_symbols,List.any_map]; rfl
    have next : visible inputs.policy (mentions inputs on (done ++ [p]) n) =
        if !inputs.policy.lld_duplicates && inputs.policy.allow_multiple_def && (symbolsOf inputs on done n).any (·.strong) && o.strong
          then g.visibility.val else stricter g.visibility.val (spoken inputs.policy (on.at_ p.1 p.2).wrapped o.sym) := by
      rw [grown,visible,List.foldl_append,List.foldl_cons,List.foldl_nil,hear,hear_strong,strong_,before.1]
      simp only [Bool.false_or]; rfl
    have rank (l : inputs.policy.lld_duplicates = false) : g.rank = 3#u8 ↔ (symbolsOf inputs on done n).any (·.strong) = true := by
      rw [← rank_strong steps]
      rcases holds.2 with ⟨r,_⟩ | ⟨_,_,u⟩
      · exact ⟨fun h => by rw [← r,h]; rfl,fun h => UScalar.eq_of_val_eq (r.trans h)⟩
      · rw [mark u] at l; cases l
    have result : g'.visibility.val = visible inputs.policy (mentions inputs on (done ++ [p]) n) := by
      rw [next]
      split
      · next h =>
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
        rw [heeds.ignored h.1.1.1 h.1.1.2 h.2 ((rank h.1.1.1).mpr h.1.2)]
      · next h =>
        rcases heeds.either with e | ⟨_,l,s,r⟩
        · exact e
        · have r := (rank l).mp r
          exfalso
          rcases single with l' | many | few
          · rw [l] at l'; cases l'
          · exact h (by simp [l,many,r,s])
          · obtain ⟨q,mq,sq⟩ := List.any_eq_true.mp r
            have : 0 < ((symbolsOf inputs on done n).filter (·.strong)).length := List.length_pos_of_mem (List.mem_filter.mpr ⟨mq,sq⟩)
            rw [List.filter_append,List.length_append] at few
            have : ([o].filter (·.strong)).length = 1 := by simp [s]
            omega
    refine ⟨result,?_⟩
    rw [result,next]
    split
    · exact before.2
    · exact stricter_small before.2 (spoken_small _ _ _)

/-- **After the walk over a shard, each global has the visibility of its name** (`visible`), unless the name has two strong
definitions, which is an error without --allow-multiple-definition. A name without a symbol has no global. -/
theorem walk_visible {hears : Report (σ := σ) R} {Inv : T → Option Nat → List Place → Prop}
    (laws : Lawful inst on shows Inv) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    (fresh : ∀ p g, Made inst on shows Inv p g → g.visibility = 0#u8)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) {n : Nat}
    (single : Single inputs.policy (symbolsOf inputs on (places on inputs.files.val.length) n)) {g : Global (σ := σ)} (has : shows out.1 n = some g) :
    g.visibility.val = visible inputs.policy (mentions inputs on (places on inputs.files.val.length) n) :=
  ((trail_visible fresh (walk_trail (laws.any (Hears inputs on)) (hears_steady inputs on) plain few inv empty ran n) single).2 g has).1

/-! ## Bald's table -/

/-- `Region` makes a global with the default visibility. -/
private theorem region_fresh (names : region.Names (σ := σ)) (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool) {p : Place} {g : Global (σ := σ)}
    (made : Made (table names shard base lld exclude) (contents names shard base lld exclude) (fun t n => (t.cells.val[n]?).join)
      (fun t cur _ => FirstWrites.Fits t.cells t.ready ∧ ∀ f, cur = some f → hereOf names f = some t.here) p g) : g.visibility = 0#u8 := by
  obtain ⟨t,f,a,back,done,inv,rfl,ran,none_⟩ := made
  obtain ⟨⟨g',put,ready⟩,got,ran⟩ := visible_bound ran
  have ran := visible_same ran
  simp only [Prod.mk.injEq] at ran
  obtain ⟨rfl,_⟩ := ran
  rcases (FirstWrites.get_exact (makes names) inv.1 got).1 with there | ⟨_,first⟩
  · change (t.cells.val[FirstWrites.place _]?).join = none at none_
    rw [there] at none_; cases none_
  · obtain ⟨text,_,first⟩ := visible_bound first
    unfold bald_resolve_types.Global.undefined at first
    obtain ⟨short,_,first⟩ := visible_bound first
    rw [← visible_same first]

/-- **The visibilities of a shard**, for the walk of `Region` over memory that nothing wrote. -/
theorem region_visible {hears : Report (σ := σ) R} (names : region.Names (σ := σ)) (shard : Std.Usize) (base : Std.U32) (lld exclude : Bool)
    (plain : Plain inputs (contents names shard base lld exclude)) (few : inputs.files.val.length ≤ 2^32) {cells : FirstWrites.Cells (Global (σ := σ))}
    {ready : InitializedGlobals} (fresh : ∀ c ∈ cells.val, c = none) (fits : FirstWrites.Fits cells ready) {here : region.Here}
    {s : Slice Std.U32} {notes : ShardNotes} {r : R} {out : Walk σ × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard (table names shard base lld exclude) hears inputs ⟨here,cells,ready⟩ s notes r = ok out) {n : Nat}
    (single : Single inputs.policy (symbolsOf inputs (contents names shard base lld exclude) (places (contents names shard base lld exclude) inputs.files.val.length) n))
    {g : Global (σ := σ)} (has : (out.1.cells.val[n]?).join = some g) :
    g.visibility.val = visible inputs.policy (mentions inputs (contents names shard base lld exclude)
      (places (contents names shard base lld exclude) inputs.files.val.length) n) := by
  refine walk_visible (table_lawful names shard base lld exclude) plain few (fun _ _ => region_fresh names shard base lld exclude)
    ⟨fits,fun f h => by simp at h⟩ (fun n => ?_) ran single has
  cases e : cells.val[n]? with
  | none => rfl
  | some c => rw [fresh c (List.mem_of_getElem? e)]; rfl

#print axioms walk_visible
#print axioms region_visible
end bald_resolve_walk
