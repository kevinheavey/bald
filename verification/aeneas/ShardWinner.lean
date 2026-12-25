import ShardWalk
import SymbolWinner

/-! After the walk over a shard, every global has the definition that the
reference linker picks for its name. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open bald_resolve_types (Global)
open LinkResolve (Defn unmasked ordinaryDefs)
open LinkReference.Selector (rows)
variable {σ : Type} [Foreign σ] {T R : Type}

private theorem own {inputs : Inputs (σ := σ)} (few : inputs.files.val.length ≤ 2^32) {on : Contents} {done : List Place}
    {n : Nat} : ∀ o ∈ symbolsOf inputs on done n,
      inputs.files.val[(show Std.U32 from o.source.file).val]? = some o.file := by
  intro o m
  obtain ⟨p,_,m⟩ := List.mem_filterMap.mp m
  simp only [row,Option.bind_eq_bind,Option.bind_eq_some_iff] at m
  obtain ⟨f,at_,x,_,m⟩ := m
  cases m
  have here : p.1 < 2^32 := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp at_).1 few
  change inputs.files.val[(BitVec.ofNat 32 p.1).toNat]? = _
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt here]
  exact at_

/-- What is assumed about one name: both linkers list the same definitions,
Bald's load ranks order the weak ones and with --allow-multiple-definition the strong ones, and tentative alignments are powers of two. -/
structure Named (inputs : Inputs (σ := σ)) (os : List (Visit σ)) (i : LinkResolve.Input) (turn : Visit σ → Nat)
    (row : Visit σ → Defn) (k : Nat) : Prop where
  lists : Lists turn row os (unmasked i) k
  order : ∀ before o after, os = before ++ o :: after → ∀ p ∈ before, Rivals inputs.policy.allow_multiple_def p o →
    bald_input_origin.Origin.loaded_before o.file.origin p.file.origin = ok (decide (turn o < turn p))
  powers : ∀ o ∈ os, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k

/-- Without --allow-multiple-definition, Bald reports the name exactly if the
reference has two strong definitions of it. With the option, or if there are not
two, its global has the definition that the reference picks. This holds in GNU and LLD mode. -/
theorem shard_exact {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {on : Contents}
    {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop} {Does : Place → Global (σ := σ) → Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) {inputs : Inputs (σ := σ)} (steady : Steady Does inputs on) (plain : Plain inputs on) (few : inputs.files.val.length ≤ 2^32)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) :
    ∃ ids, Heard hears r ids out.2.2.2 ∧ ∀ p ∈ places on inputs.files.val.length, ∀ i turn row k,
      Named inputs (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) i turn row k →
        (nameAt on p ∈ ids ↔ inputs.policy.allow_multiple_def = false ∧ 2 ≤ (LinkResolve.strong (rows (ordinaryDefs (unmasked i)) k)).length) ∧
        (inputs.policy.allow_multiple_def = true ∨ ¬2 ≤ (LinkResolve.strong (rows (ordinaryDefs (unmasked i)) k)).length → ∃ g c, shows out.1 (nameAt on p) = some g ∧ Holds g c ∧
          Agree row (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (unmasked i) k c (LinkPlan.oracle i k)) := by
  obtain ⟨ids,good,heard,_⟩ := walk_exact laws steady plain few inv empty ran
  refine ⟨ids,heard,fun p here i turn row k named => ?_⟩
  rcases good (nameAt on p) with ⟨none_,_⟩ | ⟨g,c,clash,has,holds,steps,report,_⟩
  · exact absurd rfl (none_ p here)
  · obtain ⟨twice,agrees⟩ := winner_exact inputs.files turn row steps (own few) named.order named.powers i k named.lists
    refine ⟨by rw [← report,← twice]; simp [and_comm],fun quiet => ⟨g,c,has,holds,agrees ?_⟩⟩
    rcases quiet with many | quiet
    · exact .inr many
    · cases clash with
      | false => exact .inl rfl
      | true => exact absurd (twice.mp rfl) quiet

#print axioms shard_exact
end bald_resolve_walk
