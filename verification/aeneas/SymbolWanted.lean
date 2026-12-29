import SymbolWalk

/-! A name that a file needs keeps a strong reference as long as nothing defines it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_walk
open bald_input_types (ObjectFile InputSymbolId)
open bald_resolve_types (Global Definition)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-- No later step drops a strong reference. -/
def Stronger (g g' : Global (σ := σ)) : Prop := g.strong ≠ 0#u32 → g'.strong ≠ 0#u32

omit [Foreign σ] in
private theorem file_set {i z : Std.U32} (h : core.option.Option.expect (U32.checked_add i bald_resolve_types.StrongReference.FILE_BASE)
    (toStr "input file index overflow") = ok z) : z ≠ 0#u32 := by
  have spec := U32.checked_add_bv_spec i bald_resolve_types.StrongReference.FILE_BASE
  cases e : U32.checked_add i bald_resolve_types.StrongReference.FILE_BASE with
  | none => rw [e] at h; simp [core.option.Option.expect] at h
  | some y =>
    rw [e] at h spec
    have : y = z := by simpa [core.option.Option.expect] using h
    subst this
    intro zero
    have v := spec.2.1
    rw [zero] at v
    simp [bald_resolve_types.StrongReference.FILE_BASE] at v

/-- A file as the reference is a strong one. -/
private theorem set_file {g g' : Global (σ := σ)} {f} (ran : bald_resolve_types.Global.set_strong_ref g (some (.File f)) = ok g') : g'.strong ≠ 0#u32 := by
  obtain ⟨i,_,ran⟩ := unbind ran
  obtain ⟨o,is,ran⟩ := unbind ran
  obtain rfl := equal is
  obtain ⟨z,sum,ran⟩ := unbind ran
  rw [← equal ran]
  exact file_set sum

private theorem typed_strong {g g' : Global (σ := σ)} {kind} (ran : bald_resolve_types.Global.set_unresolved_type g kind = ok g') : g'.strong = g.strong := by
  simp only [bald_resolve_types.Global.set_unresolved_type,lift,bind_ok] at ran
  rw [← equal ran]

private theorem has_strong {g : Global (σ := σ)} {o} (ran : bald_resolve_types.Global.strong_ref g = ok o) (some_ : core.option.Option.is_some o = true) :
    g.strong ≠ 0#u32 := by
  intro zero
  unfold bald_resolve_types.Global.strong_ref at ran
  rw [zero] at ran
  change ok none = ok o at ran
  rw [← equal ran] at some_; simp at some_

/-- A declaration that needs the name leaves a strong reference. -/
private theorem wanted_seen {lld : Bool} {types types' gid} {g g' : Global (σ := σ)} {d : bald_resolve_shard_state.undefined.Declaration}
    (ran : bald_resolve_shard_state.undefined.UndefinedTypes.observe types lld gid g d = ok (types',g')) :
    Stronger g g' ∧ (d.weak = false → g'.strong ≠ 0#u32) := by
  obtain ⟨o,asked,ran⟩ := unbind ran
  obtain ⟨t,first,ran⟩ := unbind ran
  have kept : (g.strong ≠ 0#u32 → t.2.1 ≠ 0#u32) ∧ (d.weak = false → t.2.1 ≠ 0#u32) := by
    split at first
    · next w => rw [← equal first]; exact ⟨id,fun h => by simp [h] at w⟩
    · split at first
      · next s => rw [← equal first]; exact ⟨id,fun _ => has_strong asked s⟩
      · obtain ⟨g1,set,first⟩ := unbind first
        rw [← equal first]; exact ⟨fun _ => set_file set,fun _ => set_file set⟩
  obtain ⟨sb,i,d',i1,i2,i3,i4,lc,b,b1,us⟩ := t
  simp only [uncurry] at ran
  suffices g'.strong = i by unfold Stronger; rw [this]; exact kept
  repeat' first
    | (have e := congrArg Prod.snd (equal ran)
       rw [← show _ = g' from e]; done)
    | split at ran
    | (have e := congrArg Prod.snd (equal ran)
       rw [← show _ = g' from e]; exact k)
    | (obtain ⟨g1,set,ran⟩ := unbind ran
       have k := typed_strong set)
    | obtain ⟨_,_,ran⟩ := unbind ran

private theorem wanted_observed {lld : Bool} {types types' gid} {g g' : Global (σ := σ)} {d : bald_resolve_shard_state.undefined.Declaration} {touched touched'}
    (ran : bald_resolve_binding.observe_reference lld types gid g d touched = ok (types',g',touched')) :
    Stronger g g' ∧ (d.weak = false → g'.strong ≠ 0#u32) := by
  have body {m : Result (Std.U8 × alloc.vec.Vec Std.U32)} (ran : (do
      let (i,v) ← m
      let (u,g1) ← bald_resolve_shard_state.undefined.UndefinedTypes.observe types lld gid {g with tls := i} d
      ok (u,g1,v)) = ok (types',g',touched')) : Stronger g g' ∧ (d.weak = false → g'.strong ≠ 0#u32) := by
    obtain ⟨⟨i,v⟩,_,ran⟩ := unbind ran
    obtain ⟨⟨u,g1⟩,see,ran⟩ := unbind ran
    have e : g1 = g' := congrArg (·.2.1) (equal ran)
    rw [← e]
    exact wanted_seen (g := {g with tls := i}) see
  rw [bald_resolve_binding.observe_reference] at ran
  split at ran
  · obtain ⟨o,asked,ran⟩ := unbind ran
    dsimp only at ran
    split at ran
    · next some_ =>
      obtain ⟨_,_,ran⟩ := unbind ran
      split at ran
      · have e : g = g' := congrArg (·.2.1) (equal ran)
        rw [← e]; exact ⟨id,fun _ => has_strong asked some_⟩
      · exact body ran
    · exact body ran
  · exact body ran

private theorem wanted_noted {files : Slice (ObjectFile (σ := σ))} {f : ObjectFile (σ := σ)} {i : Std.Usize} {g g' : Global (σ := σ)} {gid} {touched touched'}
    (ran : bald_resolve_shard_state.tls.record_definition files f i g gid touched = ok (g',touched')) : g'.strong = g.strong := by
  unfold bald_resolve_shard_state.tls.record_definition at ran
  -- Discard intermediate computations before splitting. Their internal branches
  -- only choose TLS flags, the definition and the list of touched names.
  obtain ⟨⟨d,b⟩,_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  repeat' first
    | obtain ⟨_,_,ran⟩ := unbind ran
    | split at ran
    | rw [← show _ = g' from congrArg Prod.fst (equal ran)]

/-- Each result of `m` has the property. -/
private def Ends {α : Type} (P : α → Prop) (m : Result α) : Prop := ∀ x, m = ok x → P x
private theorem Ends.done {α : Type} {P : α → Prop} {x : α} (h : P x) : Ends P (ok x) := fun _ e => equal e ▸ h
private theorem Ends.skip {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β} (h : ∀ x, Ends P (f x)) : Ends P (Std.bind m f) :=
  fun _ e => by obtain ⟨x,_,e⟩ := unbind e; exact h x _ e
private theorem Ends.step {α β : Type} {Q : α → Prop} {P : β → Prop} {m : Result α} {f : α → Result β} (one : Ends Q m) (h : ∀ x, Q x → Ends P (f x)) :
    Ends P (Std.bind m f) := fun _ e => by obtain ⟨x,is,e⟩ := unbind e; exact h x (one x is) _ e
private theorem Ends.failed {α : Type} {P : α → Prop} {e} : Ends P (fail e : Result α) := fun _ h => by simp at h

private theorem Ends.ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {m n : Result α} (h : Ends P m) (k : Ends P n) : Ends P (if c then m else n) := by
  split
  · exact h
  · exact k

/-- Follow every way to a result. -/
local macro "every" : tactic => `(tactic| repeat' first
  | exact Ends.done rfl
  | exact Ends.done (by assumption)
  | exact Ends.failed
  | refine Ends.ite ?_ ?_
  | (refine Ends.step (Q := fun x : Global (σ := σ) => x.strong = _) (fun _ e => (typed_strong e).trans rfl) fun x h => ?_)
  | (refine Ends.skip fun x => ?_)
  | split)

/-- No choice of a definition changes the reference. -/
private theorem selected {F G : Type} (load : core.ops.function.Fn F InputSymbolId Bool)
    (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit) {g : Global (σ := σ)} {source binding policy extracted} {f : F} {n : G} :
    Ends (fun out => out.2.strong = g.strong) (bald_resolve_binding.select load note g source binding policy extracted f n) := by
  unfold bald_resolve_binding.select
  every

private theorem allotted {G : Type} (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit) {g : Global (σ := σ)} {size align kind} {n : G} :
    Ends (fun out => out.2.strong = g.strong) (bald_resolve_binding.select_common note g size align kind n) := by
  unfold bald_resolve_binding.select_common
  refine Ends.step (Q := fun t => t.2.2.1 = g.strong) ?_ fun t h => ?_
  · every
  · obtain ⟨b,sb,i,d,i1,i2,i3,i4,lc,b1,b2,us,b3⟩ := t
    dsimp only at h
    subst h
    dsimp only [uncurry]
    every

/-- What one symbol does to the reference of a name, if nothing defines the name after it. -/
def Needs (x : bald_elf_abi.Sym) (g g' : Global (σ := σ)) : Prop :=
  Stronger g g' ∧ (x.st_shndx.val = 0 → x.st_info.val / 16 ≠ 2 → g'.strong ≠ 0#u32)

private theorem allotted_sections {G : Type} (note : core.ops.function.FnOnce G bald_resolve_binding.Displaced Unit) {g : Global (σ := σ)} {size align kind sections index} {n : G} :
    Ends (fun out => out.1.strong = g.strong) (bald_resolve_binding.select_common_with_sections note g size align kind sections index n) := by
  unfold bald_resolve_binding.select_common_with_sections
  refine Ends.step (allotted note) fun x h => ?_
  obtain ⟨b,g1⟩ := x
  dsimp only [uncurry] at h ⊢
  repeat' first
    | exact Ends.done h
    | refine Ends.ite ?_ ?_
    | (refine Ends.skip fun x => ?_
       obtain ⟨o,back⟩ := x
       dsimp only [uncurry])
    | split

/-- An equal reference is strong too. -/
private theorem on {a b : Std.U32} (e : a = b) (h : b ≠ 0#u32) : a ≠ 0#u32 := e ▸ h

/-- Follow every way of a definition: what it passes on has a strong reference. -/
local macro "every_strong" : tactic => `(tactic| repeat' first
  | exact Ends.done (by assumption)
  | exact Ends.failed
  | refine Ends.ite ?_ ?_
  | (refine Ends.step (Q := fun x : Global (σ := σ) => x.strong ≠ 0#u32) (fun _ e => set_file e) fun x h => ?_)
  | (refine Ends.step (Q := fun x : Global (σ := σ) => x.strong ≠ 0#u32) (fun _ e => on (typed_strong e) (by first | assumption | (dsimp only; assumption))) fun x h => ?_)
  | (refine Ends.step (Q := fun x : Global (σ := σ) × alloc.vec.Vec Std.U32 => x.1.strong ≠ 0#u32) (fun y e =>
        on (wanted_noted (g' := y.1) (touched' := y.2) e) (by first | assumption | (dsimp only; assumption))) fun x h => ?_
     obtain ⟨g1,v⟩ := x
     dsimp only [uncurry] at h ⊢)
  | (refine Ends.step (Q := fun x : Global (σ := σ) × Slice Std.U32 => x.1.strong ≠ 0#u32) (fun y e =>
        on (allotted_sections _ y e) (by first | assumption | (dsimp only; assumption))) fun x h => ?_
     obtain ⟨g1,v⟩ := x
     dsimp only [uncurry] at h ⊢)
  | (refine Ends.step (Q := fun x : Option bald_resolve_binding.Collision × Global (σ := σ) => x.2.strong ≠ 0#u32) (fun y e =>
        on (selected _ _ y e) (by first | assumption | (dsimp only; assumption))) fun x h => ?_
     obtain ⟨o,g1⟩ := x
     dsimp only [uncurry] at h ⊢)
  | (refine Ends.step (Q := fun t : bald_global_name.ShortBytes (σ := σ) × Std.U32 × Definition × Std.U8 × Std.U8 × Std.U8 × Std.U8 ×
        bald_resolve_types.LostCopy × Bool × Bool × bald_resolve_types.UniqueState × ShardNotes => t.2.1 ≠ 0#u32) ?_ fun t h => ?_
     rotate_left
     obtain ⟨sb,i4,d,i5,i6,i7,i8,lc,b2,b3,us,notes1⟩ := t
     dsimp only [uncurry] at h ⊢)
  | (refine Ends.step (Q := fun t : bald_global_name.ShortBytes (σ := σ) × Std.U32 × Definition × Std.U8 × Std.U8 × Std.U8 × Std.U8 ×
        bald_resolve_types.LostCopy × Bool × Bool × bald_resolve_types.UniqueState => t.2.1 ≠ 0#u32) ?_ fun t h => ?_
     rotate_left
     obtain ⟨sb,i4,d,i5,i6,i7,i8,lc,b2,b3,us⟩ := t
     dsimp only [uncurry] at h ⊢)
  | (refine Ends.skip fun x => ?_
     try dsimp only [uncurry])
  | split)

/-- **A strong reference stays, and a file that needs the name leaves one.** -/
theorem symbol_needs {files : Slice (ObjectFile (σ := σ))} {fi i : Std.Usize} {f : ObjectFile (σ := σ)} {mask : Option (Slice Bool)}
    {excludes wrapped : Bool} {g : Global (σ := σ)} {policy : bald_resolve_binding.DefinitionPolicy} {gid} {sections : Slice Std.U32} {notes : ShardNotes} {out}
    (ran : resolve_symbol files policy (fi,f) i mask excludes wrapped g gid sections notes = ok out) :
    ∃ x, f.symbols.val[i.val]? = some x ∧ Needs x g out.2.1 := by
  unfold resolve_symbol at ran
  simp only [uncurry] at ran
  obtain ⟨x,read,ran⟩ := unbind ran
  have at_ : f.symbols.val[i.val]? = some x := by
    by_cases inside : i.val < f.symbols.val.length
    · obtain ⟨y,run,is⟩ := Straight.result (Slice.index_usize_spec f.symbols i inside)
      rw [equal (read.symm.trans run),is]; exact List.getElem?_eq_getElem inside
    · simp [Slice.index_usize,inside] at read
  refine ⟨x,at_,?_⟩
  obtain ⟨excluded,_,ran⟩ := unbind ran
  obtain ⟨_,_,ran⟩ := unbind ran
  obtain ⟨variant,_,ran⟩ := unbind ran
  obtain ⟨discarded,_,ran⟩ := unbind ran
  obtain ⟨_,_,ran⟩ := unbind ran
  obtain ⟨visible,_,ran⟩ := unbind ran
  obtain ⟨undef,is,ran⟩ := unbind ran
  have undef_ : undef = decide (x.st_shndx.val = 0) := by
    simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF] at is
    rw [← equal is]
    exact decide_eq_decide.mpr ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  cases undef with
  | true =>
    simp only [ite_true] at ran
    obtain ⟨_,_,ran⟩ := unbind ran
    obtain ⟨_,_,ran⟩ := unbind ran
    obtain ⟨binding,bits,ran⟩ := unbind ran
    obtain ⟨⟨ut,g1,v⟩,see,ran⟩ := unbind ran
    simp only [uncurry] at ran
    rw [← equal ran]
    obtain ⟨on,new⟩ := wanted_observed (g := {g with visibility := visible, variant_cc := variant}) see
    refine ⟨on,fun _ strong => new (decide_eq_false fun weak => strong ?_)⟩
    have value : binding.val = x.st_info.val / 16 := by
      obtain ⟨z,shift,is,_⟩ := Straight.result (U8.ShiftRight_IScalar_spec x.st_info 4#i32 (by decide) (by decide))
      rw [equal (bits.symm.trans shift),is,Nat.shiftRight_eq_div_pow]; rfl
    rw [← value,weak]; simp [bald_elf_types.STB_WEAK]
  | false =>
    refine ⟨fun strong => ?_,fun zero => by rw [zero] at undef_; simp at undef_⟩
    simp only [Bool.false_eq_true,ite_false] at ran
    refine (?_ : Ends (fun out => out.2.1.strong ≠ 0#u32) _) out ran
    clear ran
    every_strong

#print axioms symbol_needs
end bald_resolve_walk
