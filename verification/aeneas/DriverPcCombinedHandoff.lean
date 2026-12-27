import DriverPcHandoffHosts
import DriverPcCombinePair

/-! Join the two bin_finish projections at bb213. Core carries locals
_15, _16 and _19. The graph prefix returned alongside Core is not _28.
Pass _28 (prescanned) and _18 (script plans) separately. The specialization
uses the serial, unscripted constructor's None and empty plans. Their Rust
provenance, the classifier's agreement with pcMerge, resolution's agreement
with pcCommon and the remaining options of Hosts.options are upstream
interfaces. This file does not extract the BinCore constructor. -/
open Aeneas.Std bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHandoff DriverPcHandoff.Hosts DriverPcCombine

namespace DriverPcCombinedHandoff

abbrev Rows := List (Slice Placement)
abbrev Cut := Core OutSecs Rows (List InputId)
abbrev Output := Stage OutSecs Rows

noncomputable def through (start : Cut) (pre : Option (Bool × Dedup))
    (forceCommon hasCommon : Bool) (plans : List Unit) : Option Output := do
  let (c,_) ← beforeMerge options (names start.out) start
  bin_finish c.out c.rows c.out.secs.val.length pre forceCommon c.merge hasCommon plans

variable {out : OutSecs} {rows : Rows} {c : Cut} {n : Nat} {force : Bool} {result : Output}

/-- Identify every successful handoff with its caller, including the
actual vector and the graph prefix. No merge emptiness needed. -/
theorem atCut (r : DriverPcHosts.Run PC.program out rows) {inputs : List InputId}
    (arrived : beforeMerge options (names out) ⟨out,rows,inputs⟩ = some (c,n)) :
    c = ⟨out,rows,inputs⟩ ∧ n = 0 ∧ Exact c.out c.rows ∧ c.out.secs.val.length = 3 := by
  obtain ⟨h,e⟩ := handoff r inputs
  rw [h] at arrived
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj arrived)
  exact ⟨rfl,rfl,e,by change out.secs.val.length = 3; rw [e.state.secs]; rfl⟩

/-- Read back an arbitrary successful no-prescan return. The scan on
the incoming vector selects Small, even though on_return permits either
dedup variant and an arbitrary fragment flag. -/
theorem returned {inputs : List InputId} {hasCommon plans}
    (r : DriverPcHosts.Run PC.program out rows)
    (ok : through ⟨out,rows,inputs⟩ none force hasCommon plans = some result) :
    inputs = [] ∧ hasCommon = false ∧ plans = [] ∧
    prepare inputs none = some (false,emptyDedup 16) ∧
    result = emptyResult out rows 3 ∧ Exact result.outsecs result.placements := by
  obtain ⟨h,e⟩ := handoff r inputs
  change (beforeMerge options (names out) ⟨out,rows,inputs⟩ >>= _) = _ at ok
  rw [h] at ok
  change bin_finish out rows out.secs.val.length none force inputs hasCommon plans = _ at ok
  obtain ⟨rfl,rfl,rfl,large,d,read,eq⟩ := on_return ok
  have small : prepare ([] : List InputId) none = some (false,emptyDedup 16) := dedup_empty
  rw [small] at read
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj read)
  have count : out.secs.val.length = 3 := by rw [e.state.secs]; rfl
  rw [count] at eq
  rw [eq]
  exact ⟨rfl,rfl,rfl,small,rfl,e⟩

/-- Consume the Run projection of a dispatch result and its *own*
bb213 return. The equality to emptyResult fixes every Stage field,
including the two temporary columns, names and section ends. -/
theorem resume (r : DriverPcHosts.Run PC.program out rows) (forceCommon : Bool)
    (arrived : beforeMerge options (names out) ⟨out,rows,pcMerge⟩ = some (c,n)) :
    c = ⟨out,rows,pcMerge⟩ ∧ n = 0 ∧ c.merge = [] ∧ pcCommon = false ∧
    prepare c.merge none = some (false,emptyDedup 16) ∧
    ∃ z : Output,
      bin_finish c.out c.rows c.out.secs.val.length none forceCommon c.merge pcCommon [] = some z ∧
      through ⟨out,rows,pcMerge⟩ none forceCommon pcCommon [] = some z ∧
      z = emptyResult out rows 3 ∧ z.outsecs = c.out ∧ z.placements = c.rows ∧
      z.merge.1 = c.merge ∧ Exact z.outsecs z.placements := by
  obtain ⟨rfl,rfl,_,count⟩ := atCut r arrived
  have call : bin_finish out rows out.secs.val.length none forceCommon pcMerge pcCommon [] =
      some (emptyResult out rows 3) := by
    rw [count,pc_inputs.1,pc_inputs.2]
    exact combine out rows 3 none forceCommon
  have ok : through ⟨out,rows,pcMerge⟩ none forceCommon pcCommon [] =
      some (emptyResult out rows 3) := by
    unfold through
    rw [show (⟨out,rows,pcMerge⟩ : Cut).out = out from rfl,arrived]
    simp only [Bind.bind,Option.bind]
    exact call
  obtain ⟨empty,noCommon,_,scan,eq,e⟩ := returned r ok
  exact ⟨rfl,rfl,empty,noCommon,scan,_,call,ok,eq,rfl,rfl,empty.symm,e⟩

/-- Direct entry for the Run field of ResultFields. Keep the dispatch
witness as the input to the joined computation for either force flag. -/
theorem dispatched (r : DriverPcHosts.Run PC.program out rows) (forceCommon : Bool) :
    through ⟨out,rows,pcMerge⟩ none forceCommon pcCommon [] = some (emptyResult out rows 3) ∧
    Exact out rows ∧
    (DriverPcHosts.vector out).val =
      (DriverPcWritable.hosts PC.program).map DriverPcHosts.primary := by
  obtain ⟨_,_,_,_,_,z,_,ok,eq,_,_,_,e⟩ := resume r forceCommon (handoff r pcMerge).1
  subst z
  exact ⟨ok,e,(DriverPcHosts.projected r).1⟩

/-- A caller can supply its own merge vector, resolution bit and plans.
These are exactly the compatible arguments for a no-prescan success.
In particular this characterizes the result without equating the graph
prefix to a prescan flag or assuming the returned Stage. -/
theorem serial_iff (r : DriverPcHosts.Run PC.program out rows)
    (inputs : List InputId) (hasCommon : Bool) (plans : List Unit) :
    through ⟨out,rows,inputs⟩ (prescanned none) force hasCommon plans = some result ↔
      inputs = pcMerge ∧ hasCommon = pcCommon ∧ plans = [] ∧ result = emptyResult out rows 3 := by
  constructor
  · intro ok
    obtain ⟨e,h,p,_,z,_⟩ := returned r ok
    exact ⟨e.trans pc_inputs.1.symm,h.trans pc_inputs.2.symm,p,z⟩
  · intro h
    rw [h.1,h.2.1,h.2.2.1,h.2.2.2]
    exact (dispatched r force).1

theorem witness :
    options = gnu ∧ PC.program.options.script = none ∧ PC.program.options.gc = false ∧
    PC.program.options.kind = .exec ∧
    ∃ out rows, DriverPcHosts.Run PC.program out rows ∧
      ∀ forceCommon, through ⟨out,rows,pcMerge⟩ none forceCommon pcCommon [] =
        some (emptyResult out rows 3) ∧ Exact out rows := by
  obtain ⟨o,rs,r,_⟩ := DriverPcHosts.serial
  refine ⟨DriverPcHandoff.Hosts.selected,by kernel_rfl,by kernel_rfl,by kernel_rfl,o,rs,r,?_⟩
  intro f
  exact ⟨(dispatched r f).1,(dispatched r f).2.1⟩

/-- Both files use shndx 1 for text. Exchange the actual rows and
observe the wrong offset on the first lookup. -/
theorem rejectSwap (r : DriverPcHosts.Run PC.program out rows) (forceCommon : Bool) :
    place rows.reverse 0 1 = some (0,8) ∧
    through ⟨out,rows,pcMerge⟩ none forceCommon pcCommon [] ≠
      some (emptyResult out rows.reverse 3) := by
  have bad : place rows.reverse 0 1 = some (0,8) := by
    have b := (exactRows r).bText
    obtain ⟨_,_,_,u,v,_,_,_,_,_,rfl⟩ := r
    exact b
  refine ⟨bad,fun ok => ?_⟩
  have wrong : place rows.reverse 0 1 = some (0,0) := (returned r ok).2.2.2.2.2.aText
  rw [bad] at wrong
  contradiction

/-- The upstream projection really passes the extra merge input.
Only the next projection excludes it. -/
theorem rejectMerge (r : DriverPcHosts.Run PC.program out rows) (forceCommon : Bool)
    (x : InputId) (xs : List InputId) :
    beforeMerge options (names out) ⟨out,rows,x :: xs⟩ = some (⟨out,rows,x :: xs⟩,0) ∧
    through ⟨out,rows,x :: xs⟩ none forceCommon pcCommon [] = none := by
  refine ⟨(handoff r _).1,?_⟩
  cases ok : through ⟨out,rows,x :: xs⟩ none forceCommon pcCommon [] with
  | none => rfl
  | some z => exact False.elim (List.cons_ne_nil _ _ (returned r ok).1)

#print axioms atCut
#print axioms returned
#print axioms resume
#print axioms dispatched
#print axioms serial_iff
#print axioms witness
#print axioms rejectSwap
#print axioms rejectMerge
end DriverPcCombinedHandoff
