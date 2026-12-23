import Lean
import LinkDeltaFrontend
import LinkReferenceOverlayProofs
import LinkReferenceArchLoad
import LinkReferenceEntityImage
import LinkReferenceScriptPhdrRuntimeProofs

namespace LinkDelta.Frontend
open LinkReference LinkObjects LinkPlan Relr.Elf

variable {s : LinkDelta.State Cache} {cmd : Command} {extra : Cache} {u : Update s}

theorem installed (ok : repair s extra cmd = .ok u) :
    fresh cmd = .ok u.file ∧ u.patch.run s.input = some u.file ∧
    ∃ x : Runtime.Image, x.encode = some u.file ∧ x.check u.file = true ∧
      (∀ row ∈ u.cache, usable x.source.input row.key row) ∧
      (u.patch.writes = [] ↔ u.file = resize s.input x.dir.size) := by
  obtain ⟨x,plan,cache⟩ := planned ok
  have full : x.encode = some u.file := by
    rw [show x.encode = LinkDelta.full x.source x.placement x.dir from rfl,
      ← prepare_exact s.input (extra ++ s.cache),plan,Option.bind_some]
    exact u.wrote
  refine ⟨by rw [← equivalent s extra cmd,ok]; rfl,u.wrote,x,full,Runtime.Image.roundTrip full,
    by rw [cache]; exact updated _ _,?_⟩
  obtain ⟨apart,fits,p⟩ := prepare_plan plan
  have wrote := u.wrote
  rw [p,patch_exact _ apart fits] at wrote
  rw [p,patch_null _ apart fits,wrote,Option.some.injEq]

/-- The command's own validation predicate, including the selected
layout variant. Architecture-specific input plans also give the
loader guarantees for the machine and instruction alignment. -/
def Accepted : Command → ByteArray → Prop
  | .regular r .runtime, b => Runtime.check r b
  | .regular r .ordinary, b => Entities.check r b
  | .arch x, b => ∃ j, x.finish = .ok j ∧ (Arch.image x.arch j).check b ∧
      Arch.Loaded x.arch j (layout j) b
  | .declared spec j machine flags, b => ScriptPhdr.check spec j machine flags b
  | .declaredRuntime spec x, b => ScriptPhdr.Metadata.check spec x b
  | .overlay x, b => x.check b

private theorem overlay_encoded {x : Runtime.Image}
    (ok : repair s extra (.overlay x) = .ok u) : x.encode = some u.file := by
  have done := (installed ok).1
  simp only [fresh] at done
  split at done <;> try contradiction
  cases done
  assumption

/-- Repair of a prepared ROM preserves the same live inputs, physical
program rows and relocated contents as fresh emission. -/
theorem overlay_installed {xs : List Overlay.Spec} {j : Job} {machine flags : Nat} {x : Runtime.Image}
    (ready : Overlay.prepare xs j machine flags = .ok x) (ok : repair s extra (.overlay x) = .ok u) :
    ∃ rs, Overlay.Valid xs j rs ∧ ((Overlay.slots rs).map Slot.part).Perm j.parts ∧
      loads u.file = Overlay.programs rs ∧ ValidAt j.source (Overlay.placement j rs) u.file :=
  Overlay.linked ready (overlay_encoded ok)

theorem accepted (ok : repair s extra cmd = .ok u) : Accepted cmd u.file := by
  have done := (installed ok).1
  match cmd with
  | .regular r .runtime => exact Runtime.link_correct done
  | .regular r .ordinary => exact Entities.link_correct done
  | .arch x =>
    obtain ⟨j,finish,_,_,check,loaded⟩ := Arch.linked (p := x) done
    exact ⟨j,finish,check,loaded⟩
  | .declared .. => exact ScriptPhdr.link_checked done
  | .declaredRuntime .. => exact ScriptPhdr.Metadata.link_checked done
  | .overlay x => exact Runtime.Image.roundTrip (overlay_encoded ok)

theorem resume (same : s.file = some u.file) (ok : repair s extra cmd = .ok u) :
    u.patch.writes = [] := by
  obtain ⟨_,plan,_⟩ := planned ok
  apply unchanged plan
  have prev : s.input = u.file := by simp [LinkDelta.State.input,same]
  exact u.wrote.trans (congrArg some prev.symm)

run_cmd do
  for name in [``equivalent,``edits,``planned,``installed,``overlay_installed,``accepted,``resume] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end LinkDelta.Frontend
