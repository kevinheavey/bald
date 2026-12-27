import DriverScanUsesRows
import DriverBindOrdinaryNumber
import DriverBindOrdinaryOwner
import DriverBindOrdinarySelection

namespace LinkReference.Equivalence.DriverScanUses
open SystemLink SystemLink.Meaning SystemLink.Stages DriverBindOrdinary
open BaldStage (Binding Parsed Match)
open Relr.Elf.Objects (FileInfo)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {δ ω σ : Type} [bald_output_apply_types.Foreign σ] [bald_resolve_assign.Foreign δ] [bald_resolve_walk.Foreign ω]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := δ) → List Nat}
  {inputs : bald_resolve_walk.Inputs (σ := ω)} {on : Nat → bald_resolve_walk.Contents}
  {infos : Nat → FileInfo} {route : List Nat → Nat}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ω) → List Nat}
  {shown : Nat → Nat → Option (BindFinish.Walk.Global (σ := ω))}
  {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {p : Selection} {c : Choosing} {a i f j : Nat} {y : Relr.Elf.Objects.Symbol}

/-- Only sections defining this name need to be outside COMDATs
and clear of SHF_EXCLUDE. No uniqueness condition. -/
def Standalone (c : Choosing) (n : String) : Prop :=
  ∀ f j, DriverStrongHome.Strong c.files n f j → ∀ sec,
    c.files[f]!.symbols[j]!.location = .inside sec →
    c.files[f]!.sections[sec]!.flags &&& 0x80000000 = 0 ∧ ∀ g ∈ c.files[f]!.comdats, sec ∉ g.members

private theorem survives {n} (plain : Standalone c n) {es}
    (h : (request o).Chooses xs c es) (strong : DriverStrongHome.Strong c.files n f j) :
    ∃ lost, c.dropped[f]? = some lost ∧ c.files[f]!.loses lost c.files[f]!.symbols[j]! = false := by
  have file : c.files[f]? = some c.files[f]! := by simp [strong.file]
  rw [← Array.getElem?_toList,h.history.files,List.getElem?_map] at file
  obtain ⟨⟨a,b,lost⟩,pos,eq⟩ := Option.map_eq_some_iff.mp file
  change b = c.files[f]! at eq
  subst b
  refine ⟨lost,?_,?_⟩
  · rw [← Array.getElem?_toList,h.history.dropped,List.getElem?_map,pos]; rfl
  obtain ⟨e,mem,atFile⟩ := List.mem_filterMap.mp (List.mem_of_getElem? pos)
  cases e with
  | shared => cases atFile
  | object x y d =>
    cases atFile
    obtain ⟨before,after,split⟩ := List.append_of_mem mem
    have groups := (h.history.groups _ _ _ _ _ split).2
    unfold ObjectFile.loses
    split
    · rename_i sec loc
      obtain ⟨flags,alone⟩ := plain _ _ strong _ loc
      have no : sec ∉ lost := by
        intro bad
        obtain ⟨l,g,r,eq,member,_⟩ := (groups _).mp bad
        exact alone g (by rw [eq]; simp) member
      simp [flags,no]
    · rfl

open private candidate from DriverResolvedStrongOwner in
private theorem owner {n} (plain : Standalone c n) (rows : DriverResolvedStrong.Plain c.files)
    (opts : OrdinaryOptions o) (search : (request o).choose xs = .ok c)
    (strong : DriverStrongHome.Strong c.files n f j) : c.owner n = (.regular f j,false) := by
  obtain ⟨_,history,_⟩ := Request.choose_chooses search
  obtain ⟨_,lost,live⟩ := survives plain history strong
  have file : c.files[f]? = some c.files[f]! := by simp [strong.file]
  exact (referenceOwner history opts.strict ((request o).assigned_none opts.script)
    opts.machine file lost (candidate rows strong live)).1

/-- Number the undefined reference in the GNU search. Strict success
gives uniqueness for the implementation walk. The reference's section
and symbol type are read at that same provider position. -/
theorem reference (run : DriverResolvedStrong.Run spell inputs on infos route read shown raw us m b c.files)
    (opts : OrdinaryOptions o) (search : (request o).choose xs = .ok c)
    (chosen : Chosen.choose o xs named = .ok p) (size : p.link.source.files.size = c.files.size)
    (plain : Standalone c (CoreLink.ofLetters y.name)) (order : DirectOrder c)
    (valid : a < c.files.size) (use : (infos a).symbols[i]? = some y)
    (one : y.binding = 1) (undef : y.sect = 0)
    (free : CoreLink.ofLetters y.name ∉ Resolved.assignedNames)
    (strong : DriverStrongHome.Strong c.files (CoreLink.ofLetters y.name) f j) :
    (∀ g k, DriverStrongHome.Strong c.files (CoreLink.ofLetters y.name) g k → g = f ∧ k = j) ∧
    (∃ sec, p.plan.place (p.link.key a i) = .inside f sec c.files[f]!.symbols[j]!.value) ∧
    p.plan.kind (p.link.key a i) = c.files[f]!.symbols[j]!.kind := by
  have d := run.direct 0 (by decide)
  have global : y.binding ≠ 0 := by rw [one]; decide
  have pos := (d.rows.plain a valid i _ use global).1
  obtain ⟨lt,nm,bind,_,zero,_⟩ := d.rows.symbol valid use pos
  obtain ⟨_,_,_,_,_,_,no⟩ := record d valid use global
  have small := (run.occurs 0 (by decide)).bytes _ _ _ (d.size ▸ valid) use
  obtain ⟨k,atKey,has⟩ := number (request o) order valid (Nat.pos_of_ne_zero pos)
    lt (bind.trans one) (zero undef)
  have keep := selection opts search chosen size
  obtain ⟨g,row,spelled⟩ := keep.has _ _ has
  have key : p.link.key a i = k := by simp [Linkage.key,keep.names,atKey]
  have glob : p.link.isGlobal k = true := by
    simpa [Linkage.isGlobal] using (Array.getElem?_eq_some_iff.mp row).1
  have spelling : p.link.name k = CoreLink.ofLetters y.name := by
    rw [nm,unversioned small no] at spelled
    simp [Linkage.name,glob,getElem!_def,row,spelled]
  have rows := d.plain (run.occurs 0 (by decide))
  have win := owner plain rows opts search strong
  refine ⟨fun g j h => ?_,?_⟩
  · have eq := (owner plain rows opts search h).symm.trans win
    simpa using eq
  obtain ⟨z,_,_,_,_,_,loc,_⟩ := d.rows.provider strong
  rw [← spelling] at free win
  have own := selectedOwner (p := p) keep glob free win
  have defn : p.link.definition k = some (f,c.files[f]!.symbols[j]!) := by
    simp [Linkage.definition,glob,own,keep.files]
  have place : p.plan.place k = .inside f z.sect c.files[f]!.symbols[j]!.value := by
    change p.link.place k = _
    simp [Linkage.place,glob,own,defn,loc]
  rw [key]
  refine ⟨⟨_,place⟩,?_⟩
  simp only [Plan.kind,Plan.libraryRow,place,show p.plan.link = p.link from rfl,defn]

#print axioms reference
end LinkReference.Equivalence.DriverScanUses
