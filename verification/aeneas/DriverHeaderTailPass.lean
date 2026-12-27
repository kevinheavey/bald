import DriverHeaderTail
import DriverHeaderTailRetained
import DriverHeaderRows
import DriverPcRetentionHost

/-! The ordinary PC pass supplies the section correspondence and order,
including the case where the empty BSS was removed by drop_empty. -/
namespace DriverHeaderTail
open Aeneas Aeneas.Std Result LoadStage DriverProductionExtent
open HeaderHandover (Layout)
open DriverAddressPass DriverAddressPass.Route
open DriverPcWritable (Pass placedAt stackPair)
open LinkReference.Equivalence.DriverPositiveExample
open DriverRoutePages (Copies)
open bald_layout_assign_addresses (AddressInputs)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

variable {δ μ : Type} [bald_output_header_layout.Foreign δ] [bald_output_apply_types.Foreign μ]
    {l : Layout (σ := δ)} {g : GlobalsOf δ} {strip : Bool}
    {x : BaldStage.Program μ} {s : BaldStage.Sections}
    {xs ys : Slice Step.Section} {scan : Scans}
    {a : bald_layout_default_addresses.Addresses} {protect : Bool}
    {last : Slice FinishPages.Segment} {n : Std.Usize}
    {i : AddressInputs (σ := Unit)} {v : alloc.vec.Vec Seg.Segment}
    {after : Slice LoadBody.Id} {o : bald_layout_default_addresses.Options}

theorem names {p ss} (pass : Pass p i xs ys ss after v n o a scan last) :
    ys.val.map (·.name) = xs.val.map (·.name) := by
  have len : ys.val.length = xs.val.length := by simpa using congrArg List.length pass.flags
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : k < xs.val.length
  swap
  · rw [List.getElem?_eq_none (by omega : ys.val.length ≤ k),
        List.getElem?_eq_none (by omega : xs.val.length ≤ k)]
  have get := List.getElem?_eq_getElem lt
  obtain ⟨id,mem,rfl⟩ := List.mem_map.mp (pass.batch.whole _ _ get)
  obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
  have source : j < ss.length := by
    rw [← pass.batch.row.length]
    exact (List.getElem?_eq_some_iff.mp slot).1
  have src := List.getElem?_eq_getElem source
  obtain ⟨t,found,eq⟩ := DriverPcRetentionHost.nameAt pass slot src
  have same := congrArg (·[j]?) pass.batch.row.row
  simp only [List.getElem?_map,slot,src,Option.map_some,Option.some.injEq] at same
  rw [found,same,Option.map_some,Option.map_some,eq]

theorem inputs (pass : Pass PC.program i xs ys DriverPcHosts.Actual.ordered after v n o a scan last)
    (store : Stores l xs ys none stackPair scan a.relro protect)
    (order : l.sections.order.val = after.val)
    (cut : after.val = i.order.val.take 2 ∨ after.val = i.order.val)
    (data : a.file.val ≤ l.image.file_data_end.val) (source : Source strip x s l g)
    (outputs : s.outputs = xs.val.map staged)
    {seed : BaldStage.Addresses} {finish : Nat} (le : finish ≤ a.file.val)
    (sites : LayoutStage.Sited (xs.val.map staged) (placedAt seed o ys a finish)) :
    Inputs strip x s (placedAt seed o ys a finish) l g := by
  have sz : i.order.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) =
      [some 9#u64,some 2#u64,some 0#u64] := DriverPcHosts.sizes pass
  refine ⟨source,store.gnu,store.info,store.interp,store.script,outputs.symm ▸ sites,?_,
    ⟨xs,i.order,_,pass.input.row,?_,outputs,?_,?_⟩,le.trans data⟩
  · rw [store.sections,List.map_map]
    rfl
  · rw [DriverHeaderShape.pcSizes]
    rfl
  · change (ys.val.map staged).map _ = _
    rw [List.map_map]
    exact names pass
  · rw [order]
    exact retain sz cut pass.input.filter_

theorem noNotes {z : Sized} {p : Payload δ} {size : Nat} {cfg : BaldStage.Settings}
    (h : Joined cfg s (work l g strip z p) size) :
    DriverHeaderRows.NoNotes (work l g strip z p) :=
  ⟨h.ordinary.arch,noteVector p,h.id,h.ordinary.property,h.ordinary.attributes,
    h.ordinary.package,h.ordinary.memtag⟩

#print axioms names
#print axioms inputs
#print axioms noNotes
end DriverHeaderTail
