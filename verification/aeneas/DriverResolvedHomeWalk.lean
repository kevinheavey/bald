import DriverResolvedHomeSlots
import BindDefinition

/-! What a successful walk supplies to the finish, before any assignment
or binding. Use the direct slot sequence for both coverage and order. -/
namespace DriverResolvedHome
open Aeneas Aeneas.Std Result bald_resolve_walk
open LinkObjects (key)
open DriverBindingOffers BaldStage
open Relr.Elf.Objects (FileInfo)

variable {ρ α : Type} [Foreign ρ] [bald_output_apply_types.Foreign α]

/-- A property of the input symbol tables alone, including undefined
references. Local symbol zero may have an empty name. -/
def Named (infos : Nat → FileInfo) (count : Nat) : Prop :=
  ∀ f < count, ∀ (j : Nat) z, (infos f).symbols[j]? = some z → z.binding ≠ 0 → z.name ≠ []

structure Shard (inputs : Inputs (σ := ρ)) (on : Contents) (infos after : Nat → FileInfo)
    (m : Match) (i : LinkResolve.Input) (more : List Nat)
    (read : bald_global_name.ShortBytes (σ := ρ) → List Nat)
    (table : Nat → Option (bald_resolve_types.Global (σ := ρ))) : Prop where
  called : Called on (fun p x => read x = spelling infos on p) table (places on inputs.files.val.length)
  choice : ∀ p ∈ places on inputs.files.val.length, ∃ h c,
    table (nameAt on p) = some h ∧ Holds h c ∧
    Agree (rowOf m.slots after m.symbol) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p))
      (rest i more) (key (spelling infos on p)) c (LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p))) ∧
    (∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.live = true →
      rowOf m.slots after m.symbol o ∈ rest i more ∧ (rowOf m.slots after m.symbol o).key = key (spelling infos on p)) ∧
    ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.wants → h.strong ≠ 0#u32

open private occurrence from BindVisits in
theorem shard {inputs : Inputs (σ := ρ)} {on : Contents} {infos after : Nat → FileInfo}
    {route : List Nat → Nat} {sh : Nat} {read : bald_global_name.ShortBytes (σ := ρ) → List Nat}
    {d : Demand} {raw : List ByteArray} {us : List (Parsed α)} {m : Match}
    {i : LinkResolve.Input} {ps : List LinkObjects.Part} {more : List Nat}
    (a : Direct d raw us m) (ordinary : d.mode = .ordinary) (decoded : Decoded d d.request.options i ps)
    (empty : i.archive = []) (note : m.note = none) (free : d.request.options.definitions = [])
    (t : Together inputs on us m raw (LinkResolve.discarded i ++ more) infos after)
    (occurs : Occurs inputs on infos route sh) (named : Named infos raw.length)
    {T R : Type} {inst : Table (σ := ρ) T} {hears : Report (σ := ρ) R}
    {shows : T → Nat → Option (bald_resolve_types.Global (σ := ρ))}
    {Inv : T → Option Nat → List Place → Prop}
    {Does : Place → bald_resolve_types.Global (σ := ρ) → bald_resolve_types.Global (σ := ρ) → Prop}
    (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (plain : Plain inputs on)
    (fresh : ∀ t f a g back, inst.global t f a (on.at_ f.val a.val).id = ok (g,back) →
      shows t (show Std.U32 from (on.at_ f.val a.val).id).val = none →
        read g.name = spelling infos on (f.val,a.val))
    {start : T} (inv : Inv start none []) (clear : ∀ n, shows start n = none)
    {s : Slice Std.U32} {notes : ShardNotes} {r : R} {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard inst hears inputs start s notes r = ok out)
    (order : ∀ nm, Follows inputs on nm m.slots m.slots)
    (powers : ∀ nm, ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) nm,
      o.tentative = true → ∃ k < 64, o.sym.st_value.val = 2^k)
    (unique : ∀ k, inputs.policy.allow_multiple_def = true ∨
      ¬2 ≤ (LinkResolve.strong (LinkReference.Selector.rows (LinkResolve.ordinaryDefs (rest i more)) k)).length) :
    Shard inputs on infos after m i more read (shows out.1) := by
  have seq := slots a ordinary decoded empty
  have selected : ∀ n, some n ∈ (LinkResolve.select i).map LinkResolve.Object.fileSlot ↔
      n ∈ m.slots ∨ m.note = some n := by simp [seq,note]
  have single : ((LinkResolve.select i).map LinkResolve.Object.fileSlot).Nodup := by
    rw [seq,List.nodup_cons]
    exact ⟨by simp,(show m.slots.Nodup by rw [a.slots]; exact List.nodup_range).map (fun _ _ h => Option.some.inj h)⟩
  have follows : ∀ files : List Nat, (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: files.map some →
      ∀ nm, Follows inputs on nm files m.slots := by
    intro files same
    have eq := (List.map_inj_right (fun _ _ => Option.some.inj)).mp (List.cons.inj (seq.symm.trans same)).2
    rwa [← eq]
  obtain ⟨ms,ys,members,ok⟩ := decoded.read
  obtain ⟨ms',members',files⟩ := a.contents
  obtain rfl := Except.ok.inj (members.symm.trans members')
  have static_ := reading_static d
  obtain ⟨_,_,all⟩ := t.files.winners occurs laws steady plain inv clear ran static_ ok files rfl selected single follows powers
  obtain ⟨_,done_,_⟩ := walk_exact laws steady plain t.few inv clear ran
  refine ⟨walk_named laws steady plain t.few fresh inv clear ran,fun p place => ?_⟩
  obtain ⟨f,inside,spot⟩ := List.mem_flatMap.mp place
  have lt := List.mem_range.mp inside
  obtain ⟨_,z,row,glob,_,spell⟩ := occurrence occurs lt spot
  have full : spelling infos on p ≠ [] := by
    rw [spell]
    exact named f (by rw [a.length,← List.length_range (n := us.length),← a.slots,t.length]; exact lt) _ _ row glob
  have ext := LinkObjects.external_key (by rw [spell]; exact occurs.bytes f _ z lt row) full
  obtain ⟨h,c,here,holds,agree⟩ := (all p place _ rfl full (by simp [free])).2 (unique _)
  refine ⟨h,c,here,holds,agree,fun _ mem live => t.has occurs static_ ok files rfl selected place ext mem live,?_⟩
  rcases done_ (nameAt on p) with ⟨absent,_⟩ | ⟨g,_,_,found,_,_,_,_,wants⟩
  · exact absurd rfl (absent p place)
  obtain rfl := Option.some.inj (found.symm.trans here)
  exact wants

#print axioms shard
end DriverResolvedHome
