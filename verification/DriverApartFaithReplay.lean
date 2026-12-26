import DriverApartFaith
import DriverCopyPairExamples
import DriverFramesPairExample

/-! Check the stage premises, then use separation to commute headers and
the directory into reference order. No particular interleaving is assumed. -/
namespace LinkReference.Equivalence.DriverApartFaith
open LinkRoutes DriverWriters SparseFile
open DriverPositiveExample.PC
open DriverRouteReady.Controls (input selected)
open DriverRouteEvidence.Witness (args)
open DriverLastHint.Examples (base)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000

private theorem last : Stage.last calls input = (1 : Nat) := by
  apply last_eq
  refine ⟨.first,?_⟩
  intro a ha
  have eq : some (base + 8) = some a := ha
  cases Option.some.inj eq
  kernel_rfl

theorem stages : Stage.inputs calls files args = some input ∧
    input.files = [first,LinkShared.second] ∧
    Stage.arrange calls input = some (8 : Nat) ∧
    Stage.assign calls input = some (base+8) :=
  ⟨selected,rfl,by rw [Stage.arrange,last]; rfl,by rw [Stage.assign,last]; rfl⟩

/-- Apply the actual field of Faithful, including all five successful
calls. The grouped queue has two empty jobs and three nonempty jobs. -/
theorem queue : LinkRoutes.Apart [(content .empty).inputs ++ (content .empty).notes,
    [],[],directory .empty,front] :=
  together (faithful.apart input (8 : Nat) (base+8) (content .empty) [] []
    (directory .empty) front stages.1 stages.2.2.1 stages.2.2.2 rfl rfl rfl rfl rfl)

/-- The patched store is at the file position of the only resolved field.
The incoming bytes at that position in a.o encode zero. -/
theorem field :
    image.fields.toList.map (fun f => (f.atom,f.reloc.code,f.reloc.offset,f.rule,f.value)) =
      [(0,2,3,DriverCopyGaps.pc32,1)] ∧
    case.near 0x401003 4 = some 4099 ∧ Relr.Elf.number first 67 4 = 0 ∧
    copies.getLast? = some (4099,⟨#[1,0,0,0]⟩) :=
  ⟨DriverCopyPair.Examples.layout.2,LoadPair.displacement.1,by decide +kernel,
    by rw [copies_eq]; rfl⟩

private noncomputable def pieces := copies ++ [(0,lead),(8194,tail)]

private theorem emitted :
    CoreLink.Patch.puts (zeros 8544) pieces = .ok (paint 8544 pieces.reverse) := by
  rw [show zeros 8544 = paint 8544 [] from blank _]
  unfold pieces
  rw [copies_eq]
  cbv

/-- This order matches the sparse image, including the overwritten NOPs. -/
private theorem bytes : paint 8544 pieces.reverse = own := by
  unfold pieces
  rw [copies_eq]
  kernel_rfl

theorem written :
    write (write (write (zeros file.size) (content .empty).inputs) (directory .empty)) front = own := by
  have run := (puts emitted).1.trans bytes
  have split : stores pieces = (content .empty).inputs ++ front ++ directory .empty := by
    change stores (copies ++ [(0,lead),(8194,tail)]) =
      (stores copies ++ []) ++ stores [(0,lead)] ++ stores [(8194,tail)]
    simp [stores]
  rw [split,write_append,write_append] at run
  have free : LinkRoutes.Apart [(content .empty).inputs ++ (content .empty).notes,
      [],[],directory .empty,front] := queue
  simp only [LinkRoutes.Apart,List.pairwise_cons] at free
  rw [file_size,write_comm (xs := front) (ys := directory .empty)
    (fun _ m _ n eq => free.2.2.2.1 _ List.mem_cons_self _ n _ m eq.symm)]
  exact run

private theorem linked {α β γ : Type} (s : Pipeline α β γ) {x t l b}
    (select : s.select files args = some x) (scan : s.scan x = some t)
    (place : s.place x t = some l) (write : s.write x t l = some b)
    (finish : s.finish x l b = some own) : s.link files args = some own := by
  simp only [Pipeline.link,select,Option.bind_eq_bind,Option.bind_some,scan,place,write,finish]

theorem replay :
    AsksSystemFor (.driver "ld.bfd") files args program ∧ ¬ Excused program ∧
    referenceFor (.driver "ld.bfd") files args = some own ∧
    Stage.link calls files args = some own ∧ DriverCopyPair.Examples.AllBytes own ∧
    Relr.Elf.number own 4099 4 = 1 ∧ opened.view.writes own = [] ∧
    opened.view.unwind opened.bytes = none := by
  have h := DriverFramesPair.Example.pair
  refine ⟨bfd.1,bfd.2.2,bfd.2.1,?_,DriverCopyPair.Examples.returned.2.2.2,
    h.2.2.1,DriverCopyPair.Examples.returned.2.2.1,h.2.2.2.2.1⟩
  rw [← driven_link calls]
  refine linked (driven calls) (t := (1 : Nat)) (l := (8,base+8)) (b := own) stages.1 ?_ ?_ ?_ rfl
  · simp only [driven,last]; rfl
  · simp only [driven,stages.2.2.1,stages.2.2.2]; rfl
  · rw [← written]; kernel_rfl

/-- Even a zero store by the dynamic job conflicts with a patched byte. -/
theorem collision : ¬ LinkRoutes.Apart [(content .empty).inputs,[(4099,0)],[],[],directory .empty,front] := by
  intro ok
  have hit : (4099,1) ∈ (content .empty).inputs := by decide +kernel
  exact (List.pairwise_cons.mp ok).1 _ List.mem_cons_self _ hit _ List.mem_cons_self rfl

/-- One extra unloaded byte is legal with the adjusted split. Keeping
the original directory offset instead would alias its first byte. -/
theorem staleSplit :
    let u : ByteArray := ⟨#[7]⟩
    LinkRoutes.Apart [(content u).inputs,[],[],[],directory u,front] ∧
    ¬ LinkRoutes.Apart [(content u).inputs,[],[],[],directory .empty,front] := by
  intro u
  refine ⟨(facts u).apart,?_⟩
  intro h
  have firstByte : (8194,0) ∈ directory .empty := by decide +kernel
  have hit : (8194,7) ∈ (content u).inputs := List.mem_append_right _ List.mem_cons_self
  exact (List.pairwise_cons.mp h).1 (directory .empty) (by simp) _ hit _ firstByte rfl

#print axioms staleSplit
#print axioms queue
#print axioms field
#print axioms written
#print axioms replay
#print axioms collision
end
end LinkReference.Equivalence.DriverApartFaith
