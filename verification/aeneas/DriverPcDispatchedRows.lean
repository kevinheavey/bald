import DriverPcDispatchClassifier
import DriverPcHandoffHosts
import DriverPcDispatchedMir

/-! Side fields at serial bin_impl bb89. Feeds distinguishes a silent
skip from every other sink exit. In particular the Merge arm (the sole
push to the merge vector) is excluded, even at the skipped headers.
Use the actual header spelling, including its terminating zero, to
justify the short-name path in DriverPcDispatchedMir. As with Dispatch,
the reader must expose the selected bytes and the usual valid slices. -/
open Aeneas Aeneas.Std
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcDispatch
namespace DriverPcDispatched

abbrev Batch := List (Nat × StoreInput.Item)

def batch (row : Mir.Classifier) (file count : Nat) (links : Nat → Nat → Bool) : Batch :=
  emitted (Mir.projected row file) (Mir.indices false (links file) count)

/-- Each Place operand agrees with its original header, not just a
position in the dense sequence of calls. -/
def Raw (b : ByteArray) (xs : Batch) : Prop :=
  ∀ j x, (j,x) ∈ xs → ∃ n : Std.Usize, n.val = j ∧ DriverPcHosts.Geometry.Reads b n x

private theorem raw {b es} (h : DriverPcHosts.Geometry.ReadsAll b es) : Raw b (requests es) := by
  intro j x m
  obtain ⟨⟨n,o⟩,mem,eq⟩ := List.mem_filterMap.mp m
  have read := h _ mem
  cases o with
  | none => cases eq
  | some z =>
    change some (n.val,z.1) = some (j,x) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨n,rfl,read⟩

def noPush (xs : Batch) : Bool :=
  xs.all fun e => Side.production.quiet (OutputNames.bytes e.2.called) e.2.flags.val

/-- The IDs for assign's link_order_inputs.push, preserving file and
original section index. -/
def linked (file : Nat) (xs : Batch) :=
  xs.filterMap fun e =>
    if e.2.flags.val &&& Side.production.link != 0 then some (file,e.1) else none

/-- assign bb3, specialized to the short-name edge of text_group.
The checked Ge threshold is a precondition of this specialization
(see groupsPriorityLink). The accumulator starts at zero on the
scriptless assignment_layout edge. -/
def groupMask (xs : Batch) :=
  xs.foldl (fun acc e =>
    let p := Side.production
    let bit := if OutputNames.bytes e.2.called == [46,116,101,120,116] &&
      decide (p.ordinary < p.special) then 1 <<< p.ordinary else 0
    acc ||| bit) (0 : Nat)

/-- Even enabling uses_default_init_priority at every Place gives
no candidates. A disabled test also leaves the bit false. -/
def priorityCandidates (file : Nat) (xs : Batch) :=
  xs.filterMap fun e =>
    if DriverPcHandoff.Mir.priority DriverPcHandoff.gnu [OutputNames.bytes e.2.called]
    then none else some (file,e.1)

structure SideFields (row : Mir.Classifier) (links : Nat → Nat → Bool) : Prop where
  exits : ∀ file obj, (original.map source)[file]? = some obj →
    ∀ j ∈ Mir.indices false (links file) obj.count, (row file j).ordinary j
  first : Raw PC.first (batch row 0 8 links)
  second : Raw LinkShared.second (batch row 1 6 links)
  groupsPriorityLink : noPush (batch row 0 8 links ++ batch row 1 6 links) = true
  groups : groupMask (batch row 0 8 links ++ batch row 1 6 links) = 0
  priority : priorityCandidates 0 (batch row 0 8 links) ++
    priorityCandidates 1 (batch row 1 6 links) = []
  linkInputs : linked 0 (batch row 0 8 links) ++ linked 1 (batch row 1 6 links) = []
  originalIndices : (batch row 0 8 links).map Prod.fst = DriverPcHosts.Geometry.allocIndices PC.first ∧
    (batch row 1 6 links).map Prod.fst = DriverPcHosts.Geometry.allocIndices LinkShared.second

theorem sides {row : Mir.Classifier} (h : Feeds row) (links : Nat → Nat → Bool) :
    SideFields row links := by
  have a : batch row 0 8 links = requests DriverPcHosts.left := by
    rw [batch,finalOrder,h.inputs.calls.1]
  have b : batch row 1 6 links = requests DriverPcHosts.right := by
    rw [batch,finalOrder,h.inputs.calls.2]
  refine ⟨h.every links,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [a]; exact raw DriverPcHosts.Geometry.headers.1
  · rw [b]; exact raw DriverPcHosts.Geometry.headers.2
  · rw [a,b]; rfl
  · rw [a,b]; rfl
  · rw [a,b]; rfl
  · rw [a,b]; rfl
  · rw [a,b,DriverPcHosts.Geometry.allocated.1,DriverPcHosts.Geometry.allocated.2.1]
    exact ⟨rfl,rfl⟩

/-- Use the dispatch mode, script, actual machine fields and the
link-order push operands at the finish boundary. The remaining finish
options are the GNU interface of DriverPcHandoff. -/
noncomputable def finishInputs (row : Mir.Classifier) (links : Nat → Nat → Bool) : DriverPcHandoff.Inputs :=
  { DriverPcHandoff.Hosts.options with
    reloc := Mir.relocatable gnu.mode
    lld := Mir.lld gnu.mode
    script := gnu.script
    machines := (original.map source).map fun f => f.machine.val
    groups := groupMask (batch row 0 8 links ++ batch row 1 6 links)
    priority := (priorityCandidates 0 (batch row 0 8 links) ++
      priorityCandidates 1 (batch row 1 6 links)).length
    links := (linked 0 (batch row 0 8 links) ++ linked 1 (batch row 1 6 links)).length }

theorem SideFields.finish {row links} (s : SideFields row links) :
    finishInputs row links = DriverPcHandoff.Hosts.options := by
  unfold finishInputs
  rw [s.groups,s.priority,s.linkInputs,files,DriverPcHandoff.Hosts.selected]
  rfl

theorem rejectGap {row : Mir.Classifier} (h : Feeds row) :
    row 0 2 = .skip ∧ row 0 4 ≠ .skip ∧ row 1 3 ≠ .skip := by
  rw [h.1 2 (by decide),h.1 4 (by decide),h.2 3 (by decide)]
  exact ⟨rfl,nofun,nofun⟩

#print axioms sides
#print axioms SideFields.finish
#print axioms rejectGap
end DriverPcDispatched
