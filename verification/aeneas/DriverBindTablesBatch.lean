import DriverBindTablesViews
import DriverReadJoinGNU
import DriverRawGroupsParser
import DriverDomainOpen

/-! Use the object_file run stored at each occurrence. Neither successful
parsing nor a list of empty tables is an extra hypothesis of the GNU join. -/
open Aeneas Aeneas.Std bald_input_parse LinkBytes
namespace LinkReference.Equivalence.DriverBindTables
open DriverProductionRoot (Raw Inputs)
open DriverGnuDomain (regular Domain argv)
open DriverProductionCarry (Kept)
variable {σ τ : Type} [Foreign σ] [Calls σ] [bald_output_apply_types.Foreign τ]
  {r : DriverReadJoin.Reader σ τ}

theorem delivered (laws : DriverReadJoin.Contracts r) {n p b f u}
    (reg : regular b = true) (h : DriverReadJoin.Delivered r n p b f u) :
    DriverRawGroups.Guards u := by
  obtain ⟨_,_,d,a,eq,_,run,_,_,rfl,carried,_⟩ := h
  have fields := DriverRawGroups.parsed laws.layouts (eq.symm ▸ reg) rfl run
  obtain ⟨_,groups,order,offsets⟩ := DriverProductionCarry.metadata r.views a
  refine ⟨?_,groups.trans (by rw [fields.groups,List.map_nil]),
    (congrArg (fun a => a.val) order).trans fields.order,?_⟩
  · rw [carried.sections]
    intro x mem
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact fields.sections y hy
  · exact (congrArg (fun a => a.val) offsets).trans fields.offsets

theorem batch (laws : DriverReadJoin.Contracts r) {cmd i disk strip paths x us}
    (domain : Domain disk (argv strip paths))
    (read : DriverReadJoin.Batch r cmd i disk x paths us) :
    DriverRawGroups.Batch (us.map Raw.object) := by
  have len : us.length = paths.length := (DriverProductionRoot.expand_iff.mp read.run).1
  constructor
  · have bound := DriverGnuDomain.bounded domain
    rw [List.length_map,len,U32.max_eq]
    simp only [argv,List.length_append] at bound
    omega
  intro u mem
  obtain ⟨row,m,rfl⟩ := List.mem_map.mp mem
  obtain ⟨n,slot⟩ := List.mem_iff_getElem?.mp m
  have lt := (List.getElem?_eq_some_iff.mp slot).1
  rw [len] at lt
  obtain ⟨b,f,v,at_,_,here,run⟩ := read.each n lt
  obtain ⟨_,_,disk_,reg⟩ :=
    (DriverDomainOpen.directOfDomain domain _ (List.getElem_mem lt)).read
  cases Option.some.inj (disk_.symm.trans at_)
  cases Option.some.inj (here.symm.trans slot)
  exact delivered laws reg run

#print axioms delivered
#print axioms batch
end LinkReference.Equivalence.DriverBindTables
