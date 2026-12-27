import WalkKinds
import Batteries.Tactic.OpenPrivate

/-! A plain unresolved symbol at the diagnostic boundary needs an encoded
file reference. The shard walk already gives a nonzero reference, which
alone also allows the forced and expression encodings. Track the stronger
fact through the translated declaration step and the same walk. -/
namespace LinkReference.Equivalence.DriverRefusalWeak
open Aeneas Aeneas.Std Result bald_resolve_walk
open bald_resolve_walk.bald_input_types (ObjectFile)
open bald_resolve_walk.bald_resolve_types (Global StrongReference)
open private walk_bound walk_same walk_indexed from ShardWalk
open private typed_strong has_strong from SymbolWanted

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {σ : Type} [bald_resolve_walk.Foreign σ] {T R : Type}

private theorem encodesFile {g g' : Global (σ := σ)} {file}
    (ran : Global.set_strong_ref g (some (.File file)) = ok g') :
    3 ≤ g'.strong.val := by
  obtain ⟨i,_,ran⟩ := walk_bound ran
  obtain ⟨o,is,ran⟩ := walk_bound ran
  obtain rfl := walk_same is
  obtain ⟨z,sum,ran⟩ := walk_bound ran
  rw [← walk_same ran]
  change 3 ≤ z.val
  have spec := U32.checked_add_bv_spec i StrongReference.FILE_BASE
  cases h : U32.checked_add i StrongReference.FILE_BASE with
  | none => simp [h,core.option.Option.expect] at sum
  | some y =>
    have eq : y = z := by simpa [h,core.option.Option.expect] using sum
    rw [h] at spec
    rw [← eq,spec.2.1]
    simp [StrongReference.FILE_BASE]

private def Clean (g : Global (σ := σ)) : Prop :=
  g.strong = 0#u32 ∨ 3 ≤ g.strong.val

private theorem declaration {lld : Bool} {types types' gid} {g g' : Global (σ := σ)}
    {d : bald_resolve_shard_state.undefined.Declaration}
    (clean : Clean g) (strong : d.weak = false)
    (ran : bald_resolve_shard_state.undefined.UndefinedTypes.observe types lld gid g d = ok (types',g')) :
    3 ≤ g'.strong.val := by
  obtain ⟨o,asked,ran⟩ := walk_bound ran
  obtain ⟨t,first,ran⟩ := walk_bound ran
  have kept : 3 ≤ t.2.1.val := by
    simp only [strong,Bool.false_eq_true,ite_false] at first
    split at first
    · next seen =>
      rw [← walk_same first]
      exact clean.resolve_left (has_strong asked seen)
    · obtain ⟨g1,set,first⟩ := walk_bound first
      rw [← walk_same first]
      exact encodesFile set
  obtain ⟨sb,i,defn,i1,i2,i3,i4,lc,b,b1,us⟩ := t
  simp only [uncurry] at ran
  suffices g'.strong = i by rw [this]; exact kept
  repeat' first
    | (have e := congrArg Prod.snd (walk_same ran)
       rw [← show _ = g' from e]; done)
    | split at ran
    | (have e := congrArg Prod.snd (walk_same ran)
       rw [← show _ = g' from e]; exact k)
    | (obtain ⟨g1,set,ran⟩ := walk_bound ran
       have k := typed_strong set)
    | obtain ⟨_,_,ran⟩ := walk_bound ran

private theorem reference {lld : Bool} {types types' gid} {g g' : Global (σ := σ)}
    {d : bald_resolve_shard_state.undefined.Declaration} {touched touched'}
    (clean : Clean g) (strong : d.weak = false)
    (ran : bald_resolve_binding.observe_reference lld types gid g d touched = ok (types',g',touched')) :
    3 ≤ g'.strong.val := by
  have body {m : Result (Std.U8 × alloc.vec.Vec Std.U32)} (ran : (do
      let (i,v) ← m
      let (u,g1) ← bald_resolve_shard_state.undefined.UndefinedTypes.observe types lld gid {g with tls := i} d
      ok (u,g1,v)) = ok (types',g',touched')) : 3 ≤ g'.strong.val := by
    obtain ⟨⟨i,v⟩,_,ran⟩ := walk_bound ran
    obtain ⟨⟨u,g1⟩,see,ran⟩ := walk_bound ran
    have e : g1 = g' := congrArg (·.2.1) (walk_same ran)
    rw [← e]
    exact declaration (g := {g with tls := i}) clean strong see
  rw [bald_resolve_binding.observe_reference] at ran
  split at ran
  · obtain ⟨o,asked,ran⟩ := walk_bound ran
    dsimp only at ran
    split at ran
    · next some_ =>
      obtain ⟨_,_,ran⟩ := walk_bound ran
      split at ran
      · have e : g = g' := congrArg (·.2.1) (walk_same ran)
        rw [← e]
        exact clean.resolve_left (has_strong asked some_)
      · exact body ran
    · exact body ran
  · exact body ran

private def Request (o : Visit σ) : Prop := o.sym.st_info = 0x10#u8 ∧ o.sym.st_shndx = 0#u16

variable {inputs : Inputs (σ := σ)} {on : Contents}

private def Observed (inputs : Inputs (σ := σ)) (on : Contents) (p : Place)
    (g g' : Global (σ := σ)) : Prop :=
  ∃ o, row inputs on p = some o ∧ (Request o → Clean g → 3 ≤ g'.strong.val)

private theorem observes : Steady (Observed inputs on) inputs on := by
  intro f a file g s notes out atFile _ ran
  unfold resolve_symbol at ran
  simp only [uncurry] at ran
  obtain ⟨x,read,ran⟩ := walk_bound ran
  have atSym := walk_indexed read
  simp only [Observed,row,atFile,Option.bind_eq_bind,Option.bind_some,atSym]
  refine ⟨_,rfl,?_⟩
  intro req clean
  have info : x.st_info = 0x10#u8 := req.1
  have undef : x.st_shndx = 0#u16 := req.2
  iterate 2 obtain ⟨_,_,ran⟩ := walk_bound ran
  obtain ⟨variant,_,ran⟩ := walk_bound ran
  iterate 2 obtain ⟨_,_,ran⟩ := walk_bound ran
  obtain ⟨visible,_,ran⟩ := walk_bound ran
  obtain ⟨b,is,ran⟩ := walk_bound ran
  have yes : b = true := by
    simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,undef] at is
    rw [← walk_same is]; rfl
  simp only [yes,ite_true] at ran
  iterate 2 obtain ⟨_,_,ran⟩ := walk_bound ran
  obtain ⟨binding,bits,ran⟩ := walk_bound ran
  obtain ⟨⟨ut,g1,v⟩,see,ran⟩ := walk_bound ran
  simp only [uncurry] at ran
  rw [← walk_same ran]
  have weak : decide (binding = bald_elf_types.STB_WEAK) = false := by
    obtain ⟨z,shift,is,_⟩ := Straight.result (U8.ShiftRight_IScalar_spec x.st_info 4#i32 (by decide) (by decide))
    have val : binding.val = x.st_info.val / 16 := by
      rw [walk_same (bits.symm.trans shift),is,Nat.shiftRight_eq_div_pow]; rfl
    exact decide_eq_false (fun h => by rw [h,info] at val; simp [bald_elf_types.STB_WEAK] at val)
  exact reference (g := {g with visibility := visible, variant_cc := variant}) clean weak see

variable {inst : Table (σ := σ) T} {hears : Report (σ := σ) R}
  {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop}
  {Does : Place → Global (σ := σ) → Global (σ := σ) → Prop}

/-- Extra fact about the initial value of a new slot. No forced symbol or
expression has yet been installed. No fact about later values is needed. -/
def Fresh (inst : Table (σ := σ) T) (on : Contents)
    (shows : T → Nat → Option (Global (σ := σ))) : Prop :=
  ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
    shows t (nameAt on (f.val,a.val)) = none → g.strong = 0#u32

private def Tracked (inputs : Inputs (σ := σ)) (on : Contents)
    (shown : Nat → Option (Global (σ := σ))) (done : List Place) : Prop :=
  ∀ n g, shown n = some g → (∀ o ∈ symbolsOf inputs on done n, Request o) → 3 ≤ g.strong.val

/-- Strengthen the invariant used by walk_exact. A visit adds a place at
numbering, before writing the global. All earlier occurrences remain in
the list, so a previous global already carries a file code. -/
private theorem track (laws : LawfulFor Does inst on shows Inv) (fresh : Fresh inst on shows) :
    LawfulFor (fun p g h => Does p g h ∧ Observed inputs on p g h) inst on shows
      (fun t cur done => Inv t cur done ∧ Tracked inputs on (shows t) done) where
  enter t cur done f r t' inv ran := by
    obtain ⟨x,y,z⟩ := laws.enter _ _ _ _ _ _ inv.1 ran
    exact ⟨x,y,z,by rw [y]; exact inv.2⟩
  excludes t done f b inv ran := laws.excludes _ _ _ _ inv.1 ran
  number t done f a o t' inv new ran := by
    obtain ⟨x,y,z,v⟩ := laws.number _ _ _ _ _ _ inv.1 new ran
    refine ⟨x,y,z,v,fun n g atG all => inv.2 n g (z ▸ atG) ?_⟩
    intro u mem
    apply all
    simp only [symbolsOf,List.filter_append,List.filterMap_append]
    exact List.mem_append_left _ mem
  global t done f a g back inv here ran := by
    obtain ⟨old,write⟩ := laws.global _ _ _ _ _ _ inv.1 here ran
    refine ⟨old,fun h same ⟨more,o,read,got⟩ => ?_⟩
    obtain ⟨next,updated⟩ := write h same more
    refine ⟨⟨next,fun n x atX all => ?_⟩,updated⟩
    rw [updated] at atX
    by_cases eq : n = nameAt on (f.val,a.val)
    · subst n
      rw [nameAt,Function.update_self] at atX
      cases atX
      refine got (all o (List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨here,by simp⟩,read⟩)) ?_
      rcases old with hit | ⟨empty,_⟩
      · exact .inr (inv.2 _ g hit all)
      · exact .inl (fresh _ _ _ _ _ ran empty)
    · unfold nameAt at eq
      rw [Function.update_of_ne eq] at atX
      exact inv.2 n x atX all

private theorem absent {files many clash c} {os : List (Visit σ)}
    (steps : Steps files many os c clash) (all : ∀ o ∈ os, Request o) : c = start := by
  induction steps with
  | nil => rfl
  | @snoc os o c next hit clash prev step ih =>
    have zero : o.sym.st_shndx.val = 0 := by rw [(all o (by simp)).2]; rfl
    cases step with
    | keep => exact ih (fun x m => all x (List.mem_append_left _ m))
    | tentative common => rw [zero] at common; contradiction
    | definition present => exact absurd zero present

private theorem occupied {done ids n} {shown : Nat → Option (Global (σ := σ))}
    (good : Settles inputs on shown done ids n) (ne : symbolsOf inputs on done n ≠ []) :
    ∃ g c clash, shown n = some g ∧ Holds g c ∧
      Steps inputs.files inputs.policy.allow_multiple_def (symbolsOf inputs on done n) c clash ∧
      (g.unique = 1#u8 → inputs.policy.lld_duplicates = true) := by
  rcases good with ⟨no,_⟩ | ⟨g,c,clash,slot,h,steps,_,unique,_⟩
  · apply False.elim
    apply ne
    rw [symbolsOf,List.filter_eq_nil_iff.mpr (fun p m => by simpa using no p m)]
    rfl
  · exact ⟨g,c,clash,slot,h,steps,fun mark => (unique mark).1⟩

variable {t : T} {s : Slice Std.U32} {notes : ShardNotes} {r : R}
  {out : T × Slice Std.U32 × ShardNotes × R}

/-- A nonempty list of plain global undefined declarations. The ordinal of
the requesting file may change, but the encoding always denotes a file. -/
theorem walkMissingMany (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on)
    (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32) (fresh : Fresh inst on shows)
    (inv : Inv t none []) (empty : ∀ n, shows t n = none)
    (ran : walk_shard inst hears inputs t s notes r = ok out) {n : Nat}
    (ne : symbolsOf inputs on (places on inputs.files.val.length) n ≠ [])
    (all : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) n,
      o.sym.st_info = 0x10#u8 ∧ o.sym.st_shndx = 0#u16) :
    ∃ g, shows out.1 n = some g ∧ g.rank = 0#u8 ∧ g.def = .WeakUndef ∧ 3 ≤ g.strong.val := by
  have next : Steady (fun p g h => Does p g h ∧ Observed inputs on p g h) inputs on :=
    fun f a file g s notes out read valid run =>
      ⟨steady f a file g s notes out read valid run,observes f a file g s notes out read valid run⟩
  obtain ⟨_,good,_,_,_,tracked⟩ := walk_exact (track laws fresh) next plain few
    ⟨inv,fun n g atG => by rw [empty] at atG; cases atG⟩ empty ran
  obtain ⟨g,c,_,slot,h,steps,_⟩ := occupied (good n) ne
  cases absent steps all
  exact ⟨g,slot,h.empty.mpr rfl,h.1,tracked _ g slot all⟩

theorem walkMissing (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on)
    (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32) (fresh : Fresh inst on shows)
    (inv : Inv t none []) (empty : ∀ n, shows t n = none)
    (ran : walk_shard inst hears inputs t s notes r = ok out) {n : Nat} {o : Visit σ}
    (one : symbolsOf inputs on (places on inputs.files.val.length) n = [o])
    (info : o.sym.st_info = 0x10#u8) (undef : o.sym.st_shndx = 0#u16) :
    ∃ g, shows out.1 n = some g ∧ g.rank = 0#u8 ∧ g.def = .WeakUndef ∧ 3 ≤ g.strong.val := by
  exact walkMissingMany laws steady plain few fresh inv empty ran (n := n) (by simp [one])
    (by simp [one,info,undef])

private theorem alone {files many clash c} {os : List (Visit σ)} {o : Visit σ}
    (steps : Steps files many os c clash) (one : os = [o]) (strong : o.strong = true) :
    c = ⟨3,.Section o.source⟩ := by
  cases steps with
  | nil => cases one
  | @snoc os v c next hit clash prev step =>
    have zero : os = [] := by simpa using congrArg List.length one
    subst os
    cases one
    have same := absent prev (by simp)
    subst c
    cases step with
    | keep dead => rcases dead with h | h <;> simp [Visit.strong,Visit.live,h] at strong
    | tentative common => simp [Visit.strong,common] at strong
    | @definition source earlier present plain live file sym _ =>
      have eq : source = o.source := by
        have e₁ := UScalar.eq_of_val_eq file
        have e₂ := UScalar.eq_of_val_eq sym
        cases source; cases hs : o.source; simp_all
      rw [eq]
      have weak : (o.sym.st_info.val / 16 == 2) = false := by
        simp [Visit.strong] at strong
        exact beq_eq_false_iff_ne.mpr strong.2.2
      rw [weak]; rfl

/-- A retained plain definition yields the actual file and symbol index. -/
theorem walkDefined (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on)
    (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    (inv : Inv t none []) (empty : ∀ n, shows t n = none)
    (ran : walk_shard inst hears inputs t s notes r = ok out) {n : Nat} {o : Visit σ}
    (one : symbolsOf inputs on (places on inputs.files.val.length) n = [o])
    (strong : o.strong = true) (gnu : inputs.policy.lld_duplicates = false) :
    ∃ g, shows out.1 n = some g ∧ g.rank = 3#u8 ∧ g.def = .Section o.source := by
  obtain ⟨_,good,_⟩ := walk_exact laws steady plain few inv empty ran
  obtain ⟨g,c,_,slot,h,steps,unique⟩ := occupied (good n) (by simp [one])
  cases alone steps one strong
  refine ⟨g,slot,?_,h.1⟩
  rcases h.2 with ⟨level,_⟩ | ⟨_,_,mark⟩
  · exact UScalar.eq_of_val_eq level
  · exact absurd (unique mark) (by simp [gnu])

#print axioms walkMissingMany
#print axioms walkMissing
#print axioms walkDefined
end LinkReference.Equivalence.DriverRefusalWeak
