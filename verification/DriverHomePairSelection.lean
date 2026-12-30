import DriverHomePair

/-! The definitions condition for any report on the PC32 pair. Only the
retention of the caller's text decides whether f counts as a use. -/
namespace LinkReference.Equivalence.DriverHomePair
open DriverPositiveExample.PC DriverStrongHome
open SystemLink SystemLink.Meaning SystemLink.Stages

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000
attribute [local cbv_opaque] LinkReference.System.named

def pc32 : Reloc := ⟨3,2,2,-4,none,none⟩

private theorem originals :
    (program.atoms.toList.flatMap fun x =>
      (Chosen.original program x).relocs.toList.map fun r => ((x.file,x.data.index),r)) =
      [((0,1),pc32)] := by kernel_rfl

variable (c : Chosen)

theorem uses : c.uses program = if c.keeps program (0,1) then [(0,pc32)] else [] := by
  let keep := fun (p : Section × Reloc) =>
    if c.keeps program p.1 then [(p.1.1,p.2)] else []
  change _ = keep ((0,1),pc32)
  rw [← List.flatMap_singleton keep ((0,1),pc32),← originals,List.flatMap_assoc]
  unfold Chosen.uses
  refine congrArg List.flatten (List.map_congr_left fun x mem => ?_)
  have absent : Frames.named x.data = false := by
    obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp mem)
    have no := ordinary.1 i lt
    rwa [getElem!_pos program.atoms i lt] at no
  rw [absent,ite_eq_right Bool.false_ne_true,List.flatMap_map]
  cases h : c.keepsIn program (Chosen.units program) (x.file,x.data.index) <;>
    simp [keep,Chosen.keeps,h,List.map_eq_flatMap]

theorem used : c.used program =
    if c.keeps program (0,1) then [entry,target] else [entry] := by
  have roots : Chosen.roots program = [entry] := by cbv
  have offered : c.offered program = [] := by
    have static : program.options.static = true := by kernel_rfl
    simp [Chosen.offered,exportable,exportedFor,static]
  rw [Chosen.used,roots,offered,uses]
  split <;> kernel_rfl

theorem passes (report : c.homes = binding.homes) :
    (c.conditions program)[2]? = some ("definitions",true) := by
  apply definitions report
  intro k mem
  rw [used] at mem
  split at mem
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact boundEntry
    · exact boundTarget
  · obtain rfl := List.mem_singleton.mp mem
    exact boundEntry

theorem home : Chosen.home program target = .inside ("b.o",0) 1 0 ∧
    binding.homes["f"]? = some (.inside ("b.o",0) 1 0) ∧
    program.plan.kind target ≠ 10 := by
  have h := boundTarget.homeIn
  rw [lookup.2.2.2.1] at h
  have place : program.link.place target = .inside 1 1 0 := by kernel_rfl
  have addr : Chosen.homeIn program (Chosen.units program) target = .inside ("b.o",0) 1 0 :=
    by rw [Chosen.homeIn,place,pairUnits]; rfl
  exact ⟨addr,h.trans (congrArg some addr),DriverNoResolvers.inside ordinary.2 place⟩

/-- A report can carry arbitrary other names. The live relocation detects
every incorrect home for f, including a missing entry. -/
theorem moved_iff (live : c.keeps program (0,1) = true) :
    target ∈ c.moved program ↔ c.homes["f"]? ≠ some (.inside ("b.o",0) 1 0) := by
  have addr := home.1
  unfold Chosen.home at addr
  simp [Chosen.moved,used,live,lookup.2.2.2.1,addr]

noncomputable def report : Chosen where
  files := [("a.o",0),("b.o",0)]
  homes := binding.homes
  kept := {(("a.o",0),1),(("a.o",0),3),(("a.o",0),4),
    (("b.o",0),1),(("b.o",0),2),(("b.o",0),3)}

theorem live : report.keeps program (0,1) = true := by
  rw [Chosen.keeps,pairUnits]
  cbv

/-- All six comparisons hold at once for this witness. -/
theorem fits : report.Fits program := by
  have static : program.options.static = true := by kernel_rfl
  have exports : report.misexported program = [] := by
    simp [Chosen.misexported,exported,exportable,exportedFor,static,show report.exports = {} from rfl]
  have defs : (report.moved program).isEmpty = true :=
    congrArg Prod.snd (Option.some.inj (passes report rfl))
  have all : (report.conditions program).all Prod.snd = true := by
    rw [Chosen.conditions,defs,exports]
    cbv
  exact List.all_eq_true.mp all

theorem remote :
    target ∈ report.used program ∧ target ∉ report.moved program ∧
    ∃ g j, g ≠ 0 ∧ program.link.definition target =
      some (g,program.link.source.files[g]!.symbols[j]!) ∧
      binding.winners[program.link.name target]? = some (g,j) ∧
      report.homes[program.link.name target]? = some (binding.read (g,j)) := by
  refine crossFile (r := pc32) (by rw [uses,live]; exact .head _)
    (by decide +kernel) (by decide +kernel) (by kernel_rfl) (by kernel_rfl) ?_
    lookup.2.1 boundTarget rfl
  intro j lt _ same
  rw [pair] at lt same
  change j < 3 at lt
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact absurd same (by decide +kernel)
  · exact absurd same (by decide +kernel)
  · rfl

private theorem keeps_homes (p : Selection) (s : Section) (homes) :
    {c with homes}.keeps p s = c.keeps p s := rfl

theorem wrongFile :
    target ∈ {report with homes := report.homes.insert "f" (.inside ("a.o",0) 1 0)}.moved program := by
  refine (moved_iff _ ?_).mpr ?_
  · rw [keeps_homes,live]
  simp

#print axioms fits
#print axioms passes
#print axioms home
#print axioms remote
#print axioms wrongFile
end LinkReference.Equivalence.DriverHomePair
