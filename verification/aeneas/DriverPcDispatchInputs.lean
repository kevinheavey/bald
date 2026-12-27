import DriverPcDispatchBorrow

/-! The input to the control slice. Check the reference program and the
full section tables, independently of how many sections produce Place.
The relation to the object reader concerns only fields used here. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Equivalence LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate
open DriverPositiveExample DriverRouteEvidence.Witness
open DriverPcHosts
namespace DriverPcDispatch
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def aFile : Mir.File := ⟨8,false,62#u16⟩
def bFile : Mir.File := ⟨6,false,62#u16⟩
def gnu : Mir.Options := ⟨0,false,false,false,false,false⟩

def common (f : SystemLink.ObjectFile) := f.symbols.toList.any (·.location == .common)

def source (f : SystemLink.ObjectFile) : Mir.File :=
  ⟨(Geometry.raw f.bytes).length,common f,⟨BitVec.ofNat 16 (number f.bytes 18 2)⟩⟩

noncomputable def original := PC.program.link.source.files.toList

theorem selected : original = [PC.a,SystemExample.b] := by kernel_rfl

theorem files : original.map source = [aFile,bFile] := by
  rw [selected,PC.a,SystemExample.b,PC.one_is,LinkShared.Run.two_is]
  kernel_rfl

theorem command :
    (Command.interpret args : Snapshot _).run PC.files = .ok stateOf ∧
    stateOf.job = j1 ∧ go (System.program j1) PC.files = .ok PC.program ∧
    PC.program.options.kind = .exec ∧ PC.program.options.lazy = false ∧
    PC.program.options.script = none ∧ PC.program.options.orphans = .place ∧
    original.map (fun f => (f.path,f.bytes)) = [("a.o",PC.first),("b.o",LinkShared.second)] ∧
    original.map common = [false,false] ∧ original.map source = [aFile,bFile] := by
  exact ⟨DriverPcWritable.request.1,DriverPcWritable.request.2.1,PC.programs,
    DriverPcWritable.request.2.2.2.2.2.2.1,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by rw [selected,PC.a,SystemExample.b,PC.one_is,LinkShared.Run.two_is]; rfl,by kernel_rfl,files⟩

theorem clear :
    ((Geometry.raw PC.first ++ Geometry.raw LinkShared.second).all fun h =>
      h.sh_flags.val &&& 16777216 == 0 && h.sh_flags.val &&& 128 == 0) = true := by
  decide +kernel

section
open bald_layout_bin_order
variable {σ : Type} [Foreign σ]

def project (obj : bald_input_types.ObjectFile (σ := σ)) : Mir.File :=
  ⟨obj.sections.val.length,obj.common_storage.isSome,obj.e_machine⟩

def Reads (obj : bald_input_types.ObjectFile (σ := σ)) (b : ByteArray) :=
  obj.sections.val = Geometry.raw b ∧ obj.common_storage = none ∧ obj.e_machine = 62#u16

theorem projectPair {a b : bald_input_types.ObjectFile (σ := σ)}
    (left : Reads a PC.first) (right : Reads b LinkShared.second) :
    [project a,project b] = original.map source := by
  rw [files]
  unfold project
  rw [left.1,right.1,left.2.1,right.2.1,left.2.2,right.2.2]
  simp only [Geometry.raw,List.length_map,List.length_range,counts.1,counts.2.1]
  rfl
end

open scoped DriverPcHosts.Geometry in
theorem readsExist :
    ∃ a b : bald_layout_bin_order.bald_input_types.ObjectFile (σ := Unit),
      Reads a PC.first ∧ Reads b LinkShared.second := by
  have small (b : ByteArray) (e : number b 60 2 ≤ 8) : (Geometry.raw b).length ≤ Std.Usize.max := by
    rw [Geometry.raw,List.length_map,List.length_range]
    exact e.trans (by scalar_tac)
  let a := small PC.first counts.1.le
  let b := small LinkShared.second (counts.2.1.le.trans (by decide))
  exact ⟨Geometry.view _ a,Geometry.view _ b,⟨Slice.from_val _ _,rfl,rfl⟩,Slice.from_val _ _,rfl,rfl⟩

theorem cutoffs (threads : Nat) :
    (original.map source).map Mir.File.count = [8,6] ∧
    ((original.map source).map Mir.File.count).sum = 14 ∧
    Mir.parallelBin 14 = false ∧ Mir.classified 14 threads = false ∧
    Mir.bin_core gnu (original.map source) = .serial false false ∧
    Mir.relocatable gnu.mode = false ∧ Mir.lld gnu.mode = false ∧
    Mir.preservesGroups gnu.mode = false := by
  rw [files]
  exact ⟨rfl,rfl,rfl,by simp [Mir.classified],rfl,rfl,rfl,rfl⟩

#print axioms command
#print axioms files
#print axioms clear
#print axioms projectPair
#print axioms readsExist
#print axioms cutoffs
end DriverPcDispatch
