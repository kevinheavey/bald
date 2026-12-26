import BindLeaves

/-! Feed the actual shard result and computed omissions into the definition
disjunction used by BindFinish.Whole.finished. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_walk
open LinkObjects (decodeWith key LinkOptions ReadMode)
open BindLeaves (omitted membership)
open Relr.Elf.Objects (FileInfo)
variable {σ : Type} [Foreign σ] {τ : Type} [bald_output_apply_types.Foreign τ]
  {inputs : Inputs (σ := σ)} {on : Contents} {us : List (BaldStage.Parsed τ)} {m : BaldStage.Match}
  {infos after : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat}
  {reg : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input}
  {ps : List LinkObjects.Part} {xs : List LinkObjects.Absolute}

/-- For a defined symbol in an ordinary section, a visit skips exactly the masked
section. For a definition outside the losing groups this is exactly Unplaced. -/
theorem DirectHeaders.skips (headers : DirectHeaders inputs on reg) (static : LinkReference.Targets.Static mode)
    (decoded : decodeWith reg [] opt mode = .ok (i,ps,xs)) (plain : opt.definitions = [])
    (order : BindLeaves.Owners i ps) {a j k : Nat} {v : bald_input_types.ObjectFile (σ := σ)}
    (file : inputs.files.val[a]? = some v) (home : sectionOf v j = some k) (low : k < 2^32)
    (groups : ((maskOf inputs a).any (·.val.getD k false)) =
      (LinkResolve.discarded i).contains (k + LinkIndex.stride * a))
    {d : LinkResolve.Defn} (mem : d ∈ LinkResolve.unmasked i) (id_ : d.sectionId = k + LinkIndex.stride * a) :
    (look v (maskOf inputs a) (on.leaves a) a j).gone = true ↔ BaldStage.Unplaced i ps d := by
  have kept := (List.mem_filter.mp mem).2
  change (!(LinkResolve.discarded i).contains d.sectionId) = true at kept
  rw [id_,Bool.not_eq_true'] at kept
  change lost v (maskOf inputs a) (on.leaves a) j = true ↔ _
  rw [← (headers.leaves static decoded plain order).exact_ d mem,id_,membership (by unfold LinkIndex.stride; omega)]
  simp only [lost,home,Option.any_some,groups,kept,Bool.or_false,low,true_and,file_bits file,Option.some.injEq,exists_eq_left']
  cases e : v.sections.val[k]? <;> simp [e]

open private occurrence from BindVisits in
/-- A successful walk of a shard, for any nonempty global name without a duplicate
error. There is no hypothesis about which definitions disappear or which one wins. -/
theorem DirectHeaders.winner (headers : DirectHeaders inputs on reg)
    (together : Together inputs on us m reg (LinkResolve.discarded i ++ omitted (exclusions inputs on)) infos after)
    (occurs : Occurs inputs on infos route sh)
    {T R : Type} {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {shows : T → Nat → Option (bald_resolve_types.Global (σ := σ))}
    {Inv : T → Option Nat → List Place → Prop} {Does : Place → bald_resolve_types.Global (σ := σ) → bald_resolve_types.Global (σ := σ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out)
    (static : LinkReference.Targets.Static mode) (decoded : decodeWith reg [] opt mode = .ok (i,ps,xs))
    (free : opt.definitions = []) (order : BindLeaves.Owners i ps)
    (selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔ n ∈ m.slots ∨ m.note = some n)
    (single : ((LinkResolve.select i).map LinkResolve.Object.fileSlot).Nodup)
    (follows : ∀ files : List Nat, (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: files.map some →
      ∀ nm, Follows inputs on nm files m.slots)
    (powers : ∀ nm, ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm, o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k)
    {p : Place} (here : p ∈ places on inputs.files.val.length) (full : spelling infos on p ≠ [])
    (quiet : inputs.policy.allow_multiple_def = true ∨
      ¬2 ≤ (LinkResolve.strong (LinkReference.Selector.rows (LinkResolve.ordinaryDefs (rest i (omitted (exclusions inputs on))))
        (key (spelling infos on p)))).length) :
    ∃ g, shows out.1 (nameAt on p) = some g ∧
      (BaldStage.SameDefinition us m i ps (spelling infos on p) (shown g.def) ∨
        BaldStage.Passes us m i ps (spelling infos on p) (shown g.def)) := by
  have public_ : LinkObjects.external (key (spelling infos on p)) = true := by
    obtain ⟨a,inside,mine⟩ := List.mem_flatMap.mp here
    obtain ⟨_,s,at_,_,_,spelled⟩ := occurrence occurs (List.mem_range.mp inside) mine
    apply LinkObjects.external_key _ full
    rw [spelled]
    exact occurs.bytes a _ s (List.mem_range.mp inside) at_
  rw [← List.append_nil reg] at together
  obtain ⟨_,_,all⟩ := together.files.winners occurs laws steady plain inv empty ran static decoded rfl rfl selected single follows powers
  obtain ⟨g,c,found,holds,agree⟩ := (all p here _ rfl full (by simp [free])).2 quiet
  exact ⟨g,found,together.definition occurs decoded here holds agree (headers.leaves static decoded free order)
    (fun _ mem live => SameName.has static decoded public_ (together.files.objects occurs here).name selected mem live)⟩

#print axioms DirectHeaders.skips
#print axioms DirectHeaders.winner
end bald_resolve_walk
