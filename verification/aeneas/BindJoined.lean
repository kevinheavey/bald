import BindLast

/-! The shards' globals in one table. Each symbol has the global of its name, to the end. -/
open Aeneas Aeneas.Std Result
namespace BindFinish
open bald_resolve_walk (Holds Choice Kind Agree Leaves rest Together Occurs Contents Inputs Place places nameAt symbolsOf rowOf spelling Called Heard)
open bald_resolve_assign (At Settled Tabled Three latest)
open LinkObjects (key decodeWith ReadMode LinkOptions)
open Relr.Elf.Objects (FileInfo)
variable {σ ρ α : Type} [bald_resolve_assign.Foreign σ] [bald_resolve_walk.Foreign ρ] [bald_output_apply_types.Foreign α]
  {look : bald_resolve_assign.bald_resolve_names.NameIndex (σ := σ) → List Nat → Option Nat}
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat}

/-- The table that the steps after the walk start with: shard `s` left the globals `shown s`, and they lie behind each other
from `base s` on. `read` gives the bytes of a name in the translation of the walk. `merge_mid` and the regions of the
shards make it so, but are not translated. -/
structure Joined (spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := σ) → List Nat)
    (read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ρ) → List Nat) (base : Nat → Nat) (shown : Nat → Nat → Option (Walk.Global (σ := ρ)))
    (gs : List (Assign.Global (σ := σ))) : Prop where
  placed : ∀ s n h, shown s n = some h → ∃ g, gs[base s + n]? = some g ∧ Walked g.def h.def ∧ g.rank = h.rank ∧ spell g.name = read h.name ∧ (h.strong ≠ 0#u32 → g.strong ≠ 0#u32)
  all : ∀ i g, gs[i]? = some g → ∃ s n h, i = base s + n ∧ shown s n = some h

/-- Then no input defined a name as the linker does. -/
theorem Joined.merged {read base} {shown : Nat → Nat → Option (Walk.Global (σ := ρ))} {gs : List (Assign.Global (σ := σ))}
    (joined : Joined spell read base shown gs)
    (kinds : ∀ s n h, shown s n = some h → ∃ (c : Choice) (os : List (bald_resolve_walk.Visit ρ)), Holds h c ∧ Kind os c) : Merged (ρ := ρ) gs := by
  intro g mem
  obtain ⟨i,here⟩ := List.getElem?_of_mem mem
  obtain ⟨s,n,h,rfl,some_⟩ := joined.all i g here
  obtain ⟨x,at_,same,_⟩ := joined.placed s n h some_
  obtain rfl := Option.some.inj (here.symm.trans at_)
  obtain ⟨c,os,holds,kind⟩ := kinds s n h some_
  exact ⟨h,c,os,holds,kind,same⟩

variable {inputs : Inputs (σ := ρ)} {on : Contents} {infos : Nat → FileInfo} {route : List Nat → Nat} {sh : Nat}

/-- **Each symbol has the global of its name**, in the table after the walks and in the finished one, and under the number that
the walk gave the symbol. `once` says that no other global has that name. -/
theorem spelt {read base} {shown : Nat → Nat → Option (Walk.Global (σ := ρ))} {may must bounds xs shards gs shards' gs'}
    (joined : Joined spell read base shown gs) (occurs : Occurs inputs on infos route sh) (tabled : Tabled look spell shards gs)
    (called : Called on (fun p x => read x = spelling infos on p) (shown sh) (places on inputs.files.val.length))
    (s : Settled look spell may must bounds xs shards gs shards' gs') {p : Place} (place : p ∈ places on inputs.files.val.length)
    {h : Walk.Global (σ := ρ)} (here : shown sh (nameAt on p) = some h) :
    (∃ g, At look shards gs (spelling infos on p) = some g ∧ Walked g.def h.def ∧ g.rank = h.rank ∧ (h.strong ≠ 0#u32 → g.strong ≠ 0#u32)) ∧
      ∃ g', gs'[base sh + nameAt on p]? = some g' ∧ spell g'.name = spelling infos on p ∧ At look shards' gs' (spelling infos on p) = some g' := by
  obtain ⟨g,at_,same,rank,name_,strong⟩ := joined.placed _ _ _ here
  obtain ⟨q,mem,number,bytes⟩ := called _ _ here
  have spelled : spell g.name = spelling infos on p := by rw [name_,bytes]; exact (occurs.numbers q mem p place).mp number
  have found := (tabled (spelling infos on p) (base sh + nameAt on p)).mpr ⟨g,at_,spelled⟩
  have still := s.numbers _ _ found
  obtain ⟨g',at',spelled'⟩ := (s.tabled _ _).mp still
  exact ⟨⟨g,by unfold At; rw [found]; exact at_,same,rank,strong⟩,g',at',spelled',by unfold At; rw [still]; exact at'⟩

variable {us : List (BaldStage.Parsed α)} {m : BaldStage.Match} {held : List ByteArray} {lost : List Nat} {after : Nat → FileInfo}

/-- **What a symbol of an object is bound to in the end**: the global with its number has its name and the definition of
the reference, or one of the rest if the program cannot contain that one. -/
theorem symbol {read base} {shown : Nat → Nat → Option (Walk.Global (σ := ρ))} {may must bounds xs shards gs shards' gs'}
    (t : Together inputs on us m held lost infos after) (joined : Joined spell read base shown gs) (occurs : Occurs inputs on infos route sh)
    (tabled : Tabled look spell shards gs)
    (called : Called on (fun p x => read x = spelling infos on p) (shown sh) (places on inputs.files.val.length))
    (s : Settled look spell may must bounds xs shards gs shards' gs')
    {reg arc : List ByteArray} {opt : LinkOptions} {mode : ReadMode} {i : LinkResolve.Input} {ps : List LinkObjects.Part} {ys} {more : List Nat}
    (static_ : LinkReference.Targets.Static mode) (decoded : decodeWith reg arc opt mode = .ok (i,ps,ys))
    (simple : ∀ o ∈ LinkResolve.select i, o.linkonce.entries = []) (single : (opt.definitions.map (·.name.bytes)).Nodup)
    {p : Place} (place : p ∈ places on inputs.files.val.length)
    {h : Walk.Global (σ := ρ)} (here : shown sh (nameAt on p) = some h) {c : Choice} (holds : Holds h c)
    (agree : latest xs (spelling infos on p) = none → (bounds = true → ¬ Three (spelling infos on p)) →
      Agree (rowOf m.slots after m.symbol) (symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p)) (rest i more)
        (key (spelling infos on p)) c (LinkResolve.Visit.winnerOf (rest i more) (key (spelling infos on p))))
    (left : Leaves i ps more) (has : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.live = true →
      rowOf m.slots after m.symbol o ∈ rest i more ∧ (rowOf m.slots after m.symbol o).key = key (spelling infos on p))
    (given : ∀ v, latest xs (spelling infos on p) = some v → ∃ a ∈ opt.definitions, a.name.bytes = spelling infos on p ∧ a.value = v.val)
    (own : bounds = true → Three (spelling infos on p) →
      (∃ a ∈ opt.definitions, a.name.bytes = spelling infos on p) ∨ LinkPlan.oracle i (key (spelling infos on p)) = none)
    (stays : inputs.policy.lld_duplicates = false → ∀ n g g', (bounds = true → ¬ Three n) → latest xs n = none → At look shards gs n = some g →
      g.strong ≠ 0#u32 → At look shards' gs' n = some g' → g'.strong ≠ 0#u32)
    (wants : ∀ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.wants → h.strong ≠ 0#u32) :
    ∃ g', gs'[base sh + nameAt on p]? = some g' ∧ spell g'.name = spelling infos on p ∧
      (BaldStage.SameDefinition us m i ps (spelling infos on p) (last g'.def) ∨ BaldStage.Passes us m i ps (spelling infos on p) (last g'.def)) ∧
      (Missing g'.def → ∀ t, LinkPlan.oracle i (key (spelling infos on p)) = some t → BaldStage.Unplaced i ps t) ∧
      (LinkPlan.oracle i (key (spelling infos on p)) = none → must (spelling infos on p) → last g'.def = .LinkerDefined) ∧
      (last g'.def = .LinkerDefined → Three (spelling infos on p) ∨ LinkReference.Steady.Vacant i ps (spelling infos on p)) ∧
      (Missing g'.def → g'.rank = 0#u8 ∧ (inputs.policy.lld_duplicates = false →
        (∃ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.wants) → g'.strong ≠ 0#u32)) := by
  obtain ⟨⟨g,start_,same,rank,strong⟩,g',at_,name_,there⟩ := spelt joined occurs tabled called s place here
  refine ⟨g',at_,name_,?_⟩
  have pick {x : Assign.Global (σ := σ)} (e : At look shards' gs' (spelling infos on p) = some x)
      (d : (BaldStage.SameDefinition us m i ps (spelling infos on p) (last x.def) ∨ BaldStage.Passes us m i ps (spelling infos on p) (last x.def)))
      (n : Missing x.def → ∀ t, LinkPlan.oracle i (key (spelling infos on p)) = some t → BaldStage.Unplaced i ps t)
      (l : LinkPlan.oracle i (key (spelling infos on p)) = none → must (spelling infos on p) → last x.def = .LinkerDefined)
      (o : last x.def = .LinkerDefined → Three (spelling infos on p) ∨ LinkReference.Steady.Vacant i ps (spelling infos on p))
      (r : Missing x.def → x.rank = 0#u8 ∧ (inputs.policy.lld_duplicates = false →
        (∃ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.wants) → x.strong ≠ 0#u32)) :
      (BaldStage.SameDefinition us m i ps (spelling infos on p) (last g'.def) ∨ BaldStage.Passes us m i ps (spelling infos on p) (last g'.def)) ∧
        (Missing g'.def → ∀ t, LinkPlan.oracle i (key (spelling infos on p)) = some t → BaldStage.Unplaced i ps t) ∧
        (LinkPlan.oracle i (key (spelling infos on p)) = none → must (spelling infos on p) → last g'.def = .LinkerDefined) ∧
        (last g'.def = .LinkerDefined → Three (spelling infos on p) ∨ LinkReference.Steady.Vacant i ps (spelling infos on p)) ∧
        (Missing g'.def → g'.rank = 0#u8 ∧ (inputs.policy.lld_duplicates = false →
        (∃ o ∈ symbolsOf inputs on (places on inputs.files.val.length) (nameAt on p), o.wants) → g'.strong ≠ 0#u32)) := by
    obtain rfl := Option.some.inj (there.symm.trans e); exact ⟨d,n,l,o,r⟩
  by_cases three : bounds = true ∧ Three (spelling infos on p)
  · obtain ⟨rfl,three⟩ := three
    obtain ⟨x,e,d,n⟩ := bound (us := us) (m := m) static_ decoded simple single s three (own rfl three)
    exact pick e (.inl d) (fun h => by simp [Missing,n] at h) (fun _ _ => n) (fun _ => .inl three) fun h => by simp [Missing,n] at h
  · have free : bounds = true → ¬ Three (spelling infos on p) := fun a b => three ⟨a,b⟩
    cases v : latest xs (spelling infos on p) with
    | some v' =>
      obtain ⟨x,e,d,n,has_,other⟩ := defsym (us := us) (m := m) static_ decoded simple single s free v (given _ v)
      exact pick e (.inl d) (fun h => absurd h n) (fun h => absurd h has_) (fun h => absurd h other) fun h => absurd h n
    | none =>
      obtain ⟨x,e,d,n,l,o,zero⟩ := definition t occurs decoded place holds (agree v free) left has s start_ same rank free v
      exact pick e d n l (fun h => .inr (o h)) fun h => ⟨zero h,fun gnu ⟨w,mw,want⟩ => stays gnu _ g x free v start_ (strong (wants w mw want)) e⟩

#print axioms Joined.merged
#print axioms spelt
#print axioms symbol
end BindFinish
