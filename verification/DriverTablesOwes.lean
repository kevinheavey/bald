import DriverLatePair
import DriverStaticOpenFinishExample
import DriverStartArrayPairLayout
import DriverDirectLibPairCommand
import DriverGnuDomainExamples

/-! Tables for the fixed GNU PC32 replay. The model supplies the computed
image and uses the driver stores. This does not identify a Rust execution. -/
namespace LinkReference.Equivalence.DriverTablesOwes
open SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC DriverLatePair
open DriverRouteEvidence.Witness (args src j1)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (calls meaning run ready written)
open DriverDirectLibPair (report)
open DriverNoLibChoice (LibraryRow)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Use the layout to recover both IPLT bounds and the symbol count.
The late reader supplies the header and constructor observations. -/
theorem startupChecks : DriverStartArrayPair.Pair output := by
  have opts : output.options = image.plan.options := by
    change (⟨program.grown [],places,opened⟩ : Case).options = _
    rw [case_is]
    exact image_options.symm
  have fixed := facts.static
  rw [opts] at fixed
  refine DriverStartArrayPair.fromImage (x := image) (p := program) (v := view) (b := own)
    layout_same.symm opts fixed (by kernel_rfl) read
    facts.kind facts.interp facts.arrays ?_
  have zero : image.layout.size ".rela.plt" = 0 := by
    set_option maxHeartbeats 0 in
      set_option cbv.maxSteps 100000000 in
        decide_cbv
  exact fun ne => (ne zero).elim

/-- Static directory checking can skip the library comparison. Check it
independently against both input readers, even for an arbitrary initial report. -/
structure Checked (c : Case) (r : Chosen) : Prop where
  tables : Delivers .tables c
  paths : r.files = Chosen.numbered ["a.o","b.o"]
  libraries : LibraryRow r c.program
  needed : c.strings 1 = r.libraries.map (fun n => some (SystemLink.letters n))
  loads : c.link.source.loads (c.strings 1) = true

theorem checked (r : Chosen) : Checked output (report files src r) := by
  have domain : DriverGnuDomain.Domain files (DriverGnuDomain.argv true ["a.o","b.o"]) :=
    DriverGnuDomain.pc
  have jobEq : (DriverStripParity.state true ["a.o","b.o"]).job = j1 := by kernel_rfl
  have raw : (DriverStripParity.job true ["a.o","b.o"] >>= System.program).run files =
      .ok program := by
    rw [DriverStripParity.exactJob domain,jobEq]
    have selected := DriverPositiveExample.PC.programs
    rw [LinkEvaluate.go_is] at selected
    exact selected
  obtain ⟨s,o,xs,ok,_,_,_,_,_,_,_,paths,none,row⟩ := DriverDirectLibPair.direct domain raw r []
  have input := opens
  rw [LinkEvaluate.go_is] at input
  rw [jobEq,input] at ok
  cases ok
  have names : output.strings 1 =
      (report files src r).libraries.map (fun n => some (SystemLink.letters n)) := by
    rw [Case.strings,DriverLatePair.startup.2.1,none]
    rfl
  refine ⟨startupChecks.tables,paths,row,names,?_⟩
  rw [names]
  exact (DriverNoLibChoice.row_iff _ _).mp row

/-- Transport both observations along the same scan, write and open.
No assumption about the other owners is needed. -/
theorem replay (r : Chosen) :
    ∀ fs argv p extra kept x t l b (f : File),
    Ready (driven (disabled calls)) meaning fs argv p extra kept x t l →
    (driven (disabled calls)).write x t l = some b →
    File.open b (meaning.places t l).startup = .ok f →
    Checked ⟨p.grown extra,meaning.places t l,f⟩ (report fs src r) := by
  intro fs argv p extra kept x t l b f h made openedFile
  have disk : fs = files := h.chose.linked.1.1
  obtain ⟨rfl,grown,_⟩ := h.chose.knows
  have scan : run = t := Option.some.inj h.scanned
  have bytes := Option.some.inj (made.symm.trans (written t l))
  subst fs t b
  change File.open file places.startup = .ok f at openedFile
  rw [file_is] at openedFile
  have same : f = opened := Except.ok.inj (openedFile.symm.trans read)
  subst f
  rw [grown]
  exact checked r

theorem owes : Owes (driven (disabled calls)) meaning .tables := by
  intro fs argv p extra kept x t l b f h made _ openedFile
  exact (replay {} fs argv p extra kept x t l b f h made openedFile).tables

/-- The concrete write inhabits Owes. Every positive dynamic symbol
count fails on precisely this opened file with unchanged startup bounds. -/
theorem control (n : Nat) :
    Delivers .tables output ∧
    ¬ Delivers .tables { output with places := { places with count := n+1 } } := by
  have made := written run ((),())
  rw [file_is] at made
  refine ⟨owes _ _ _ _ _ _ _ _ _ _ ready made (File.open_bytes read) read,?_⟩
  intro bad
  obtain ⟨a,bounds⟩ := empty
  have failed := (DriverStaticTableJoin.tables_iff
    (c := { output with places := { places with count := n+1 } })
    (b := own) (a := a) (z := a) facts.static read bounds).mp bad
  exact Nat.succ_ne_zero n failed.2.2.1

#print axioms checked
#print axioms replay
#print axioms owes
#print axioms control
end LinkReference.Equivalence.DriverTablesOwes
