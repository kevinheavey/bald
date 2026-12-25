import OrderedNames
import WalkKinds
import MarkedNames

/-! The steps after the walk, joined. Three crates handle the same globals, and each translation has types of its own for
them. `Alike` relates the globals of two translations. The theorems assume that two translations of one Rust value are alike. -/
open Aeneas Aeneas.Std Result
namespace BindFinish
open bald_resolve_bind_undefined (Sure Marked Static Becomes Kept Open Reserved Loose)
open bald_resolve_assign (Left Binds Settled)
set_option linter.unusedSectionVars false

namespace Assign
export bald_resolve_assign.bald_resolve_types (Global Definition)
end Assign
namespace Undef
export bald_resolve_bind_undefined.bald_resolve_types (Global Definition)
end Undef
namespace Walk
export bald_resolve_walk.bald_resolve_types (Global Definition)
end Walk

/-- One definition in the translations of `bald-resolve-assign` and `bald-resolve-bind-undefined`. Only shared objects give
the kind that is left out, and a static link has none. -/
inductive Same : Assign.Definition → Undef.Definition → Prop
  | placed {s t} : s.file = t.file → s.sym = t.sym → Same (.Section s) (.Section t)
  | common {size align} : Same (.Common size align) (.Common size align)
  | absolute {value size kind named} : Same (.Absolute value size kind named) (.Absolute value size kind named)
  | linker : Same .LinkerDefined .LinkerDefined
  | weak : Same .WeakUndef .WeakUndef
  | deferred : Same .DeferredUndef .DeferredUndef
  | discarded {size} : Same (.DiscardedCommon size) (.DiscardedCommon size)

theorem Same.once {a b : Assign.Definition} {c : Undef.Definition} (h : Same a c) (k : Same b c) : a = b := by
  cases h <;> cases k <;> try rfl
  rename_i s t f g u i j
  cases s; cases u; simp_all

variable {σ τ ρ : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_bind_undefined.Foreign τ] [bald_resolve_bind_undefined.Calls τ] [bald_resolve_walk.Foreign ρ]
  [bald_resolve_assign.Calls σ]

/-- One global in both translations. -/
structure Alike (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) (g : Assign.Global (σ := σ))
    (h : Undef.Global (σ := τ)) : Prop where
  spelt : ∃ n, bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name h = ok n ∧ NameBytes.bytes n = spell g.name
  rank : g.rank = h.rank
  «def» : Same g.def h.def

/-- The two lists have the same globals. -/
def Listed (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) (gs : List (Assign.Global (σ := σ)))
    (hs : List (Undef.Global (σ := τ))) : Prop :=
  gs.length = hs.length ∧ ∀ (i : Nat) (g : Assign.Global (σ := σ)) h, gs[i]? = some g → hs[i]? = some h → Alike spell g h

/-- The step `bind` of `resolve_finish` lets `bind_all` handle the names that nothing defines, out of a list without
repetitions. The names that Bald surely defines are all on it: the fixed ones, and
in GNU mode the bounds `__start_X` and `__stop_X` (`marks`) of sections that it finds. Before that it only stores uses of lost definitions, unless names have versions or LLD wraps names.
So a strong reference that a name has stays. -/
def Handled {O S : Type} (inst : bald_resolve_assign.order.Others (σ := σ) O) (inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S)
    (rules : bald_resolve_bind_undefined.bind.Rules) (marks : List Nat → Prop) (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r → r.1 = sh ∧ ∃ (hs hs' : Slice (Undef.Global (σ := τ)))
    (candidates : Slice bald_resolve_bind_undefined.bald_input_types.GlobalId) (undefined : alloc.vec.Vec Std.Usize) (t t' : S) (out out' : _),
    Listed spell gs.val hs.val ∧ Listed spell r.2.1.val hs'.val ∧ (candidates.val.map fun c => (show Std.U32 from c).val).Nodup ∧
    (∀ (i : Nat) h n, hs.val[i]? = some h → h.rank = 0#u8 → bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name h = ok n →
      Sure rules (NameBytes.bytes n) ∨ marks (NameBytes.bytes n) → h.version_alias = false ∧ i ∈ candidates.val.map fun c => (show Std.U32 from c).val) ∧
    (∀ n, marks (NameBytes.bytes n) → rules.symbols.ld_lld = false ∧ Marked inner t n) ∧
    bald_resolve_bind_undefined.bind.pending hs candidates = ok undefined ∧
    bald_resolve_bind_undefined.bind.bind_all inner rules t hs (alloc.vec.Vec.deref undefined) out = ok (hs',out',t') ∧
    (∀ (i : Nat) (g : Assign.Global (σ := σ)) h, gs.val[i]? = some g → hs.val[i]? = some h → g.strong ≠ 0#u32 → h.strong ≠ 0#u32) ∧
    ∀ (i : Nat) (g : Assign.Global (σ := σ)) h, r.2.1.val[i]? = some g → hs'.val[i]? = some h → h.strong ≠ 0#u32 → g.strong ≠ 0#u32

/-- **`bind_all` does what the order of the steps needs.** The names that it lets the linker define are reserved ones. -/
theorem binds {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O} {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop} {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    (static_ : Static inner rules) (handled : Handled inst inner rules marks spell) : Binds inst spell Reserved (fun n => Sure rules n ∨ marks n) := by
  intro s sh gs v r ran
  obtain ⟨table,hs,hs',candidates,undefined,t,t',out,out',before,after,once,listed,finds,pending,all,-⟩ := handled ran
  have list := bald_resolve_bind_undefined.pending_exact pending
  have plain : (alloc.vec.Vec.deref undefined).val = undefined.val := by simp [alloc.vec.Vec.deref]
  have few : ((alloc.vec.Vec.deref undefined).val.map (·.val)).Nodup := by rw [plain,list]; exact once.filter _
  have done_ := bald_resolve_bind_undefined.all_exact static_ (undefined := alloc.vec.Vec.deref undefined) few all
  rw [plain,list] at done_
  refine ⟨table,by rw [after.1,done_.1,before.1],fun i g here => ?_⟩
  have inside : i < gs.val.length := (List.getElem?_eq_some_iff.mp here).1
  have i1 : i < hs.val.length := by rw [← before.1]; exact inside
  have i2 : i < hs'.val.length := by rw [done_.1]; exact i1
  have i3 : i < r.2.1.val.length := by rw [after.1]; exact i2
  have a1 := List.getElem?_eq_getElem i1
  have a2 := List.getElem?_eq_getElem i2
  have a3 := List.getElem?_eq_getElem i3
  have old := before.2 i g _ here a1
  have new := after.2 i _ _ a3 a2
  have step := done_.2 i _ _ a1 a2
  have mark {n} (mem : i ∈ (alloc.vec.Vec.deref undefined).val.map (·.val)) (named : _) (m : marks (NameBytes.bytes n)) :=
    bald_resolve_bind_undefined.all_marked (finds n m).1 few all mem a1 a2 named (finds n m).2
  rw [plain,list] at mark
  refine ⟨_,a3,?_⟩
  generalize r.2.1.val[i] = g' at *
  generalize hs.val[i] = h at *
  generalize hs'.val[i] = h' at *
  obtain ⟨n,named,bytes_⟩ := old.spelt
  obtain ⟨n',named',bytes'⟩ := new.spelt
  split at step
  · next pend =>
    obtain ⟨becomes,kept,sure⟩ := step
    have same_name : bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name h' = bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name h := by
      simp only [bald_resolve_bind_undefined.bald_resolve_types.Global.impl.name,kept.same.1]
    have eq : n' = n := by simpa using named'.symm.trans (same_name.trans named)
    subst eq
    have ranks : g'.rank = g.rank := by rw [new.rank,old.rank,kept.same.2.1]
    have zero : g.rank = 0#u8 := by
      have := (List.mem_filter.mp pend).2
      rw [Open,a1] at this
      simp only [Option.any_some,Bool.and_eq_true,beq_iff_eq] at this
      rw [old.rank]
      exact UScalar.eq_of_val_eq this.1
    refine ⟨bytes'.symm.trans bytes_,ranks,fun no => absurd zero no,?_,fun _ must => by
      have d := (bytes_.symm ▸ must : Sure rules (NameBytes.bytes n') ∨ marks (NameBytes.bytes n')).elim (sure n' named) (mark pend named)
      have k := new.def
      rw [d] at k
      generalize g'.def = e at k
      cases k; rfl⟩
    have k := new.def
    generalize h'.def = d at becomes k
    cases becomes with
    | stays => exact .inl (k.once old.def)
    | made own reserved =>
      obtain rfl : _ = n' := by simpa using own.symm.trans named
      rw [← bytes_]
      generalize g'.def = e at k
      cases k
      exact .inr (.inl ⟨rfl,reserved⟩)
    | deferred =>
      generalize g'.def = e at k
      cases k
      exact .inr (.inr rfl)
  · next pend =>
    subst step
    have eq : n' = n := by simpa using named'.symm.trans named
    subst eq
    exact ⟨bytes'.symm.trans bytes_,by rw [new.rank,old.rank],fun _ => new.def.once old.def,.inl (new.def.once old.def),fun zero must => by
      have z := old.rank.symm.trans zero
      obtain ⟨plain_,mem⟩ := listed i _ n' a1 z named (bytes_.symm ▸ must)
      exact absurd (List.mem_filter.mpr ⟨mem,by rw [Open,a1]; simp [z,plain_]⟩) pend⟩

/-- **`bind_all` forgets no strong reference**, unless an option makes undefined names weak. In LLD mode it can. -/
theorem keeps {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O} {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop} {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
    (static_ : Static inner rules) (handled : Handled inst inner rules marks spell) (tight : ¬Loose rules) : bald_resolve_assign.Keeps inst := by
  intro s sh gs v r ran i g g' here there needs
  obtain ⟨_,hs,hs',candidates,undefined,t,t',out,out',before,after,once,_,_,pending,all,start,stop⟩ := handled ran
  have list := bald_resolve_bind_undefined.pending_exact pending
  have plain : (alloc.vec.Vec.deref undefined).val = undefined.val := by simp [alloc.vec.Vec.deref]
  have few : ((alloc.vec.Vec.deref undefined).val.map (·.val)).Nodup := by rw [plain,list]; exact once.filter _
  have done_ := bald_resolve_bind_undefined.all_exact static_ (undefined := alloc.vec.Vec.deref undefined) few all
  have i1 : i < hs.val.length := by rw [← before.1]; exact (List.getElem?_eq_some_iff.mp here).1
  have i2 : i < hs'.val.length := by rw [done_.1]; exact i1
  have a1 := List.getElem?_eq_getElem i1
  have a2 := List.getElem?_eq_getElem i2
  refine stop i _ _ there a2 ?_
  have old := start i _ _ here a1 needs
  have step := done_.2 i _ _ a1 a2
  split at step
  · rcases step.2.1.strong with same | ⟨_,loose⟩
    · rw [same]; exact old
    · exact absurd loose tight
  · rw [step]; exact old

/-- One definition in the translations of `bald-resolve-assign` and `bald-resolve-walk`. -/
inductive Walked : Assign.Definition → Walk.Definition → Prop
  | placed {s t} : s.file = t.file → s.sym = t.sym → Walked (.Section s) (.Section t)
  | common {size align} : Walked (.Common size align) (.Common size align)
  | absolute {value size kind named} : Walked (.Absolute value size kind named) (.Absolute value size kind named)
  | linker : Walked .LinkerDefined .LinkerDefined
  | weak : Walked .WeakUndef .WeakUndef
  | deferred : Walked .DeferredUndef .DeferredUndef
  | discarded {size} : Walked (.DiscardedCommon size) (.DiscardedCommon size)

/-- The globals that the steps after the walk start with are those that the walks over the shards leave. LLD's names
for `--wrap` would come in between. -/
def Merged (gs : List (Assign.Global (σ := σ))) : Prop :=
  ∀ g ∈ gs, ∃ (h : Walk.Global (σ := ρ)) (c : bald_resolve_walk.Choice) (os : List (bald_resolve_walk.Visit ρ)),
    bald_resolve_walk.Holds h c ∧ bald_resolve_walk.Kind os c ∧ Walked g.def h.def

/-- **The inputs define no name as the linker does**, as `Settled.linker` and `Settled.reserved` ask. -/
theorem inputs {gs : List (Assign.Global (σ := σ))} (merged : Merged (ρ := ρ) gs) : ∀ g ∈ gs, g.def ≠ .LinkerDefined := by
  intro g mem eq
  obtain ⟨h,c,os,holds,kind,same⟩ := merged g mem
  have own := (bald_resolve_walk.walk_own holds kind).1
  rw [eq] at same
  generalize h.def = d at own same
  cases same
  exact own rfl

section Finished
variable {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}
  {keys : bald_resolve_assign.bald_input_name.NameHashKeys (σ := σ)}

omit [bald_resolve_assign.Calls σ] in
/-- One name has one global. -/
theorem once {shards} {gs : List (Assign.Global (σ := σ))} (tabled : bald_resolve_assign.Tabled look spell shards gs) {j k : Nat}
    {g h : Assign.Global (σ := σ)} (here : gs[j]? = some g) (there : gs[k]? = some h) (same : spell g.name = spell h.name) : j = k :=
  Option.some.inj (((tabled _ j).mpr ⟨g,here,same⟩).symm.trans ((tabled _ k).mpr ⟨h,there,rfl⟩))

/-- **The finished table, from the walk on.** Every name has the definition that `Settled` says, with no assumption about
the names that stay undefined: `bind_all` handles them. A name that the linker defines itself is a reserved one, and the table has each name of `-u`. -/
theorem finished {O S : Type} {inst : bald_resolve_assign.order.Others (σ := σ) O} {inner : bald_resolve_bind_undefined.bind.Surroundings (σ := τ) S}
    {rules : bald_resolve_bind_undefined.bind.Rules} {marks : List Nat → Prop} (static_ : Static inner rules) (handled : Handled inst inner rules marks spell)
    (finds : bald_resolve_assign.Finds look spell keys) (idle : bald_resolve_assign.Idle inst) {plan : bald_resolve_assign.order.Plan}
    {arena shards values s r} {gs : alloc.vec.Vec (Assign.Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32)
    (tabled : bald_resolve_assign.Tabled look spell shards gs.val) (merged : Merged (ρ := ρ) gs.val)
    (ran : bald_resolve_assign.order.settle inst arena shards gs values keys plan s = ok r) :
    Settled look spell Reserved (fun n => Sure rules n ∨ marks n) plan.bounds (bald_resolve_assign.rows plan.numbers.val) shards gs.val r.2.1 r.2.2.1.val ∧
      (∀ (i : Nat) (g : Assign.Global (σ := σ)), r.2.2.1.val[i]? = some g → g.def = .LinkerDefined → LinkReserved.ordinary (spell g.name) = false) ∧
      (∀ n ∈ plan.forced.val.map bald_resolve_assign.written, ∃ g, bald_resolve_assign.At look r.2.1 r.2.2.1.val n = some g) ∧
      (¬Loose rules → ∀ n g g', (plan.bounds = true → ¬ bald_resolve_assign.Three n) → bald_resolve_assign.latest (bald_resolve_assign.rows plan.numbers.val) n = none →
        bald_resolve_assign.At look shards gs.val n = some g → g.strong ≠ 0#u32 → bald_resolve_assign.At look r.2.1 r.2.2.1.val n = some g' → g'.strong ≠ 0#u32) := by
  obtain ⟨s,forced,stays⟩ := bald_resolve_assign.settled finds idle (binds static_ handled) few tabled ran
  exact ⟨s,fun i g here made => s.reserved (inputs merged) (fun _ m => m) here made,forced,fun tight => stays (keeps static_ handled tight)⟩
end Finished

#print axioms binds
#print axioms keeps
#print axioms inputs
#print axioms once
#print axioms finished
end BindFinish
