import DriverPcDispatchedRows

/-! From Feeds at the original header ordinals to bin_finish bb213.
No result, successful walk, placement, ordering or permutation is an
input. The MIR projections use the same normal-return, allocation,
reader and GNU option boundaries as Dispatch and Handoff. In particular
this does not derive Feeds, the production option copies or the parser's
profile cache. The merge vector is universally quantified at the cut so
that the consumer can retain its own translated element type. -/
open Aeneas Aeneas.Std
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcDispatch
open DriverPcHandoff (Core beforeMerge)
open DriverPcHandoff.Hosts (names Exact place)
namespace DriverPcDispatched

variable {row : Mir.Classifier} {links : Nat → Nat → Bool}
  {threads masks : Nat} {out : OutSecs} {rows : List Mir.Table}
  {seed : BaldStage.Addresses} {M : Type}

/-- Projected successful return of the *same* two arena borrows. -/
def Borrowed (row : Mir.Classifier) (out : OutSecs) (rows : List Mir.Table) :=
  ∃ mid u v,
    Mir.classify aFile.machine (Mir.projected row 0) (List.range 8)
      DriverPcHosts.initial (DriverPcHosts.blank 8#usize) mid u ∧
    Mir.classify bFile.machine (Mir.projected row 1) (List.range 6)
      mid (DriverPcHosts.blank 6#usize) out v ∧ rows = [u,v]

/-- Consumer interface. SideFields supplies the guards for initialization
and the ordinary assign calls (no Merge exit, priority or link push and
zero group operand). The tuple arms in bin_core carry None for merge
preparation, distinct from the merge input vector in BinCore.4. -/
structure AtMerge (row : Mir.Classifier) (links : Nat → Nat → Bool)
    (threads masks : Nat) (seed : BaldStage.Addresses) (out : OutSecs)
    (rows : List Mir.Table) : Prop where
  serial : Mir.bin_core gnu (original.map source) = .serial false false
  inlineClassify : Mir.classified 14 threads = false
  returned : Mir.bin_impl gnu (original.map source) masks threads (Mir.projected row) links out rows
  borrowed : Borrowed row out rows
  fields : ResultFields (Mir.projected row) seed out rows
  side : SideFields row links
  exactRows : Exact out rows
  carry : ∀ {M : Type} (merge : M),
    beforeMerge (finishInputs row links) (names out) (⟨out,rows,merge⟩ : Core _ _ _) =
      some (⟨out,rows,merge⟩,0)

/-- Any returned bin_impl fields, including larger valid discarded masks. -/
theorem coverage (h : Feeds row) (seed : BaldStage.Addresses)
    (r : Mir.bin_impl gnu (original.map source) masks threads (Mir.projected row) links out rows) :
    AtMerge row links threads masks seed out rows := by
  have f := DriverPcDispatch.coverage h.inputs r seed
  have s := sides h links
  have run : Mir.run (original.map source) (Mir.projected row) links out rows :=
    r.2.2.2.2.2.2.2.2.2.2.2
  rw [files] at run
  have borrow := (pair (a := aFile) (b := bFile) rfl rfl _ _ _ _).mp run
  have p := f.2.2.1
  refine ⟨r.1,(cutoffs threads).2.2.2.1,r,borrow,f,s,DriverPcHandoff.Hosts.exactRows p,?_⟩
  intro M merge
  rw [s.finish]
  exact (DriverPcHandoff.Hosts.handoff p merge).1

theorem dispatched (h : Feeds row) (seed : BaldStage.Addresses) (threads : Nat)
    (links : Nat → Nat → Bool) :
    ∃ out rows, AtMerge row links threads 2 seed out rows ∧
      ∀ other more, Mir.bin_impl gnu (original.map source) 2 threads (Mir.projected row)
        links other more → other = out ∧ more = rows := by
  obtain ⟨_,_,_,_,o,rs,r,_,unique⟩ := pc_dispatch h.inputs seed threads links
  exact ⟨o,rs,coverage h seed r,unique⟩

/-- The placements and previously established address coverage remain
available on the returned value selected by the consumer. -/
theorem AtMerge.combine (a : AtMerge row links threads masks seed out rows)
    (merge : M) {c : Core OutSecs (List Mir.Table) M} {n : Nat}
    (cut : beforeMerge (finishInputs row links) (names out) ⟨out,rows,merge⟩ = some (c,n)) :
    c.out = out ∧ c.rows = rows ∧ c.merge = merge ∧ n = 0 ∧
      Borrowed row c.out c.rows ∧ Preserved (Mir.projected row) c.rows ∧
      DriverPcHosts.Run PC.program c.out c.rows ∧
      Exact c.out c.rows ∧ DriverPcHosts.DataRows c.rows ∧ DriverPcHosts.Covered seed c.out := by
  rw [a.carry] at cut
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj cut)
  exact ⟨rfl,rfl,rfl,rfl,a.borrowed,a.fields.2.1,a.fields.2.2.1,a.exactRows,a.fields.2.2.2.2⟩

section
open bald_layout_bin_order
variable {σ : Type} [Foreign σ]

theorem onObjects {a b : bald_input_types.ObjectFile (σ := σ)}
    (first : Reads a PC.first) (second : Reads b LinkShared.second)
    (h : Feeds row) (seed : BaldStage.Addresses) (room : 2 ≤ masks)
    (threads : Nat) (links : Nat → Nat → Bool) :
    ∃ out rows, Mir.bin_impl gnu [project a,project b] masks threads (Mir.projected row) links out rows ∧
      AtMerge row links threads masks seed out rows := by
  obtain ⟨o,rs,r,_⟩ := DriverPcDispatch.onObjects first second h.inputs seed room threads links
  refine ⟨o,rs,r,coverage h seed ?_⟩
  rwa [projectPair first second] at r
end

open scoped DriverPcHosts.Geometry in
theorem inhabited (seed : BaldStage.Addresses) (threads : Nat) :
    ∃ a b : bald_layout_bin_order.bald_input_types.ObjectFile (σ := Unit),
      Reads a PC.first ∧ Reads b LinkShared.second ∧
      ∃ out rows, Mir.bin_impl gnu [project a,project b] 2 threads (Mir.projected required)
        (fun _ _ => false) out rows ∧ AtMerge required (fun _ _ => false) threads 2 seed out rows := by
  obtain ⟨a,b,l,r⟩ := readsExist
  exact ⟨a,b,l,r,onObjects l r required_ok seed (le_refl 2) threads _⟩

theorem AtMerge.reverse (a : AtMerge row links threads masks seed out rows) :
    DriverPcHandoff.Hosts.reversedData out rows = some [(1,1,2),(0,0,3)] ∧
    place rows 1 2 ≠ some (1,0) := by
  refine ⟨DriverPcHandoff.Hosts.reverseControl a.fields.2.2.1,?_⟩
  rw [a.exactRows.bData]
  decide

#print axioms coverage
#print axioms dispatched
#print axioms AtMerge.combine
#print axioms onObjects
#print axioms inhabited
#print axioms AtMerge.reverse
end DriverPcDispatched
