import DriverNoUnwindHeaderWriter
import DriverFramesPair
import DynHeaders

/-! Connect the layout's header order to the unwinding owner. The driver
still owes the correspondence of its header emission to the Lean model.
No agreement on payload bytes or opened-file observations is required. -/
namespace DriverNoUnwindHeader
open LinkReference.Equivalence SystemLink SystemLink.Meaning SystemLink.Stages
open Relr.Dynamic.Headers

/-- Arbitrary mbind tags are excluded. They would allow a second source
of program types independent of the frame-header setting. -/
private theorem ordinary {f : Features} (off : f.eh_frame = false) (plain : f.mbind = [])
    {n k : Nat} (mem : k ∈ ordered f n) :
    k < 256^4 ∧ k ≠ 0x6474e550 := by
  cases h : f.lld <;>
    simp [ordered,beforeTls,initial,afterTls,opt,h,off,plain,bit,List.mem_replicate] at mem <;>
    omega

/-- Correspondence before serialization. The number of loads, stack
permissions, addresses, optional notes and spare entries can vary. -/
structure Ordinary (x : Image) : Prop where
  arch : x.machine = .x86
  small : x.layout.segments.size < 65536
  layout : ∃ (f : Features) (n : Nat), f.mbind = [] ∧ f.eh_frame = false ∧
    x.layout.segments.toList.map (·.kind) = ordered f n

theorem noHeader {x : Image} {b : ByteArray} (plan : Ordinary x)
    (output : Emitted x b) : DriverFramesPair.NoHeader b := by
  obtain ⟨f,n,plain,off,order⟩ := plan.layout
  have fit : ∀ s ∈ x.layout.segments.toList, s.kind < 256^4 := by
    intro s mem
    exact (ordinary off plain (n := n) (k := s.kind)
      (by rw [← order]; exact List.mem_map_of_mem mem)).1
  have tags := (kinds plan.arch plan.small fit output).trans order
  apply List.find?_eq_none.mpr
  intro s mem
  have inside : s.kind ∈ ordered f n := by rw [← tags]; exact List.mem_map_of_mem mem
  simpa using (ordinary off plain inside).2

/-- Pick the layout at Ready, before seeing the writer result. Only the
ELF prefix of successful writes must match that layout. -/
theorem owes {i : Between} {c : LinkRoutes.Calls i.types}
    {m : Meanings (LinkRoutes.Program i.types) i.Slots (i.Sections × i.Addresses)}
    (gnu : m.invocation = DriverGnuDomain.inv)
    (staticWrite : DriverStaticOpenFinish.StaticWrite c m)
    (inputs : ∀ disk args p, Linked m disk args p → DriverFramesPair.RegularInputs p)
    (writer : ∀ disk args p extra kept x t l,
      Ready (driven c) m disk args p extra kept x t l →
      ∃ img, Ordinary img ∧ ∀ b, (driven c).write x t l = some b → Emitted img b) :
    Owes (driven c) m .unwinding := by
  apply DriverFramesPair.owes gnu staticWrite inputs
  intro disk args p extra kept x t l b ready wrote
  obtain ⟨img,plan,output⟩ := writer _ _ _ _ _ _ _ _ ready
  exact noHeader plan (output b wrote)

#print axioms noHeader
#print axioms owes
end DriverNoUnwindHeader
