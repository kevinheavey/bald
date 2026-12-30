import DriverOpenStatic
import DriverIdentifyCall

/-! The static suffix of a driver run. Opening and finishing use the same
write, including the bytes beyond the loaded part of the image. -/
namespace DriverStaticOpenFinish
open LinkReference.Equivalence LinkRoutes SystemLink.Meaning

variable {i : Between} {c : Calls i.types}
  {m : Meanings (Program i.types) i.Slots (i.Sections × i.Addresses)}

/-- Writer obligations before identification. Only the last writer needs
to establish the ELF fields and the empty startup range. -/
structure StaticWrite (c : Calls i.types)
    (m : Meanings (Program i.types) i.Slots (i.Sections × i.Addresses)) : Prop where
  extent : ∀ files args p extra kept x t l n,
    Ready (driven c) m files args p extra kept x t l →
    Stage.extent c x l.1 l.2 = some n → n ≤ Relr.Mapping.limit
  headers : ∀ files args p extra kept x t l (image old b : ByteArray),
    Ready (driven c) m files args p extra kept x t l →
    Stage.extent c x l.1 l.2 = some old.size →
    Stage.apply c x l.1 l.2 (zeros old.size) = some image →
    Stage.rewrite c x l.1 l.2 image = some old →
    Stage.headers c x l.1 l.2 old = some b →
    DriverOpenStatic.Fields b ∧ ∃ a, (m.places t l).startup = some (a,a)

/-- The startup range is there, so the file has no dynamic section and exports nothing. -/
theorem StaticWrite.started (h : StaticWrite c m) {files args p extra kept x t l b}
    (ready : Ready (driven c) m files args p extra kept x t l)
    (ok : (driven c).write x t l = some b) : (m.places t l).startup.isSome = true := by
  obtain ⟨image,old,len,same,applied,rewritten,last⟩ := DriverOpenStatic.written ok
  obtain ⟨_,a,start⟩ := h.headers _ _ _ _ _ _ _ _ image old b ready
    (same.symm ▸ len) (same.symm ▸ applied) rewritten last
  rw [start]; rfl

/-- Selection and scan already contribute through Ready. Only five stages
own conditions of the final file. -/
def OutputOwes (c : Calls i.types)
    (m : Meanings (Program i.types) i.Slots (i.Sections × i.Addresses)) : Prop :=
  ∀ stage, stage ≠ .selection → stage ≠ .slots → Owes (driven c) m stage

theorem allStages (owes : OutputOwes c m) : ∀ stage, Owes (driven c) m stage := by
  have late : ∀ name ∈ owners.map Prod.fst, owner name ≠ .selection ∧ owner name ≠ .slots := by
    decide
  intro stage files args p extra kept x t l b f ready written bytes opened condition mem assigned
  have name := List.mem_map_of_mem (f := Prod.fst) mem
  rw [every_condition] at name
  obtain ⟨selection,slots⟩ := late _ name
  subst stage
  exact owes _ selection slots files args p extra kept x t l b f ready written bytes opened
    condition mem rfl

/-- A disabled request strengthens the usual finish frame to equality.
Keep the actual opened case available to consumers of individual conditions. -/
theorem shows (staticWrite : StaticWrite c m)
    (off : FinishInputs (fun _ _ _ => none) c m)
    (owes : OutputOwes c m)
    {files args p extra kept x t l b}
    (ready : Ready (driven c) m files args p extra kept x t l)
    (written : (driven c).write x t l = some b) :
    (driven c).finish x l b = some b ∧
    (∃ f, File.open b (m.places t l).startup = .ok f ∧ f.bytes = b ∧
      ∀ stage, Delivers stage ⟨p.grown extra,m.places t l,f⟩) ∧ Shows p b := by
  obtain ⟨f,opened⟩ := DriverOpenStatic.opens staticWrite.extent staticWrite.headers
    _ _ _ _ _ _ _ _ _ ready written
  have bytes := File.open_bytes opened
  have all := fun stage => allStages owes stage _ _ _ _ _ _ _ _ _ f ready written bytes opened
  obtain ⟨out,finished,frame⟩ := driver_finish off _ _ _ _ _ _ _ _ _ ready written
  have same : (driven c).finish x l b = some b := (off _ _ _ _ _ _ _ _ _ ready written).1
  cases Option.some.inj (finished.symm.trans same)
  exact ⟨finished,⟨f,opened,bytes,all⟩,b,frame,
    SystemLink.Meaning.Means.tells ready.chose.allowed opened (delivered all) (staticWrite.started ready written)⟩

abbrev disabled (c : Calls i.types) := DriverIdentifyCall.install c (fun _ => none)

/-- Once selection returns the ready program, the driver itself returns
exactly the written image. No success or agreement premise for link. -/
theorem link (staticWrite : StaticWrite (disabled c) m)
    (owes : OutputOwes (disabled c) m)
    {files args p extra kept x t l b}
    (chosen : (driven (disabled c)).select files args = some x)
    (ready : Ready (driven (disabled c)) m files args p extra kept x t l)
    (written : (driven (disabled c)).write x t l = some b) :
    LinkRoutes.Stage.link (disabled c) files args = some b ∧ Shows p b := by
  obtain ⟨finished,_,right⟩ := shows staticWrite (DriverIdentifyCall.disabled c m) owes ready written
  rw [← driven_link]
  exact ⟨by simp [Pipeline.link,chosen,ready.scanned,ready.placed,written,finished],right⟩

#print axioms allStages
#print axioms shows
#print axioms link
end DriverStaticOpenFinish
