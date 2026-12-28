import DriverLoadPair
import DriverPositiveExampleView

/-! The two fixed GNU outputs, before the reference meaning check.
Neither image has an interpreter or a separate PT_PHDR. -/
namespace LinkReference.Equivalence.DriverPositiveExample
open SystemLink.Meaning SystemLink.Stages DriverLoadPair Relr.Elf
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

-- Keep the identical named-file lookup in the input and the pieces intact.
attribute [local cbv_opaque] Std.HashSet.contains

both_examples
namespace LoadPair

evaluated rows : List LinkReference.Program := LinkReference.loads file

/-- In particular, the bounds and pairwise file and memory separation
checks use all decoded LOADs, including the zero-fill tail. -/
theorem reader : DriverOpenStatic.Headers file := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · decide_cbv
  · decide_cbv
  · decide_cbv
  · unfold DriverOpenStatic.SectionsFit; decide_cbv
  · rw [rows_is]; decide
  · rw [rows_is,file_size]; decide
  · rw [rows_is]; decide
  · decide_cbv

evaluated input : LayoutInput := LayoutInput.of case.program keepAll false [] []
evaluated result : LayoutResult := project case.program image.layout rows

theorem laid : Laid case keepAll input result [] := by
  refine ⟨?_,?_,?_,by simp,?_,?_⟩
  · -- Check the room and image conditions separately, keeping the named lookup intact.
    refine List.all_eq_true.mp (show (result.conditions input).all Prod.snd = true from ?_)
    simp only [LayoutResult.conditions,List.all_cons,List.all_append,Bool.and_eq_true]
    refine ⟨⟨⟨?_,?_⟩,?_,?_,?_⟩,?_⟩
    · exact beq_iff_eq.mpr (by kernel_rfl)
    · kernel_rfl
    · kernel_rfl
    · kernel_rfl
    · kernel_rfl
    · have separate : result.image.separate result.rooms = true := by decide_cbv
      have files : result.image.files result.rooms = true := by decide_cbv
      simp only [LayoutImage.parts,List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
      rw [separate,files]
      repeat' apply And.intro
      all_goals kernel_rfl
  · exact congrArg LayoutInput.parts input_is.symm
  · kernel_rfl
  · kernel_rfl
  · decide +kernel

theorem ranges : DriverLayoutBundle.Ranges case keepAll result [] := by
  have all : placed case.program keepAll = List.range case.program.atoms.size := by kernel_rfl
  have ordered : ∀ i ∈ List.range case.program.atoms.size,
      ∀ j ∈ List.range case.program.atoms.size,
      case.program.atoms[i]!.file = case.program.atoms[j]!.file →
      (i < j ↔ case.program.atoms[i]!.data.index < case.program.atoms[j]!.data.index) := by
    decide +kernel
  have empty : result.names = [] := rfl
  refine ⟨by simp [empty],?_,by simp [empty],?_⟩
  · exact fun i j hi hj => ordered i (List.mem_range.mpr hi) j (List.mem_range.mpr hj)
  · exact fun _ _ => .inl fun i hi _ => all.symm ▸ List.mem_range.mpr hi

theorem shown : Shown case input.setting result.image := by
  refine ⟨?_,?_,?_,?_,?_,?_,.inl ?_⟩
  · have access := (DriverLoadAlign.opened opensFile).1
    rw [DriverMappedHeaders.access reader,rows_is] at access
    rw [← result_is]
    exact access
  · rfl
  · change number file 32 8 = 64 ∧ number file 56 2 = result.image.headers.length
    rw [show result.image.headers.length = 4 from rfl]; decide_cbv
  · change result.image.finish ≤ file.size
    rw [file_size]; decide
  · rfl
  · rw [← input_is]; rfl
  · rfl

theorem mapped {s : Piece} (mem : s ∈ result.pieces) (init : s.zero = false)
    {i n : Nat} (inside : i < s.size) (fit : i+n ≤ s.size) :
    ∃ p, result.image.places[s.room]? = some p ∧
      case.near (result.address s+i) n = some (p.offset+s.offset+i) :=
  field laid shown mem init inside fit

theorem layout : DriverOwesJoin.Layout case := by
  refine ⟨addresses laid,overlaps laid,keeps laid ?_ (by intros; rfl),?_,
    section_ranges laid ranges.unique ranges.order ranges.asked,
    startup_tables laid ranges.legacy,headers shown laid.image ?_,
    DriverLoadAlign.stepped laid.serves shown.heads ?_ ?_,pages shown laid.image⟩
  · have same : case.program.atoms.all (fun a =>
        SystemLink.Stages.whole (Slots.source case.program a) == SystemLink.Stages.whole a.data) = true := by kernel_rfl
    exact fun a m => beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp same a m)
  · decide_cbv
  · simp [show result.lead input = [] from rfl]
  · have h := (DriverLoadAlign.opened opensFile).2
    exact h.trans (by decide_cbv)
  · have none : ∀ h ∈ result.image.headers, h.1.kind ≠ 7 := by decide
    exact fun h m k => absurd k (none h m)

/-- The same written and reopened file supplies three LOADs, the
writer's atom coordinates, and every condition of the layout stage. -/
theorem delivered :
    image.write = .ok file ∧ File.open file places.startup = .ok opened ∧
    project case.program image.layout (LinkReference.loads file) = result ∧
    result.image.loads.length = 3 ∧ Delivers .layout case := by
  refine ⟨by rw [file_is]; exact writes,?_,by rw [rows_is]; exact result_is,rfl,layout.delivers⟩
  rw [show places.startup = image.startup by cbv]
  exact opensFile

#print axioms mapped
#print axioms delivered
end LoadPair
end_examples

namespace PC.LoadPair

/-- The LEA displacement is inside the first contribution. Extending the
read through the second RET and one byte past the RX load fails, even
though the file has padding at that offset. -/
theorem displacement :
    case.near 0x401003 4 = some 4099 ∧ number file 4099 4 = 1 ∧
    4099 + 7 ≤ file.size ∧ case.near 0x401003 7 = none := by
  let s := result.pieces[0]!
  have mem : s ∈ result.pieces := by
    have lt : 0 < result.pieces.length := by decide
    unfold s
    rw [getElem!_pos result.pieces 0 lt]
    exact List.getElem_mem lt
  obtain ⟨p,seat,near⟩ := mapped (s := s) (i := 3) (n := 4) mem
    (by unfold s; decide) (by unfold s; decide) (by unfold s; decide)
  have at_ : result.image.places[s.room]? = some ⟨0x401000,4096,8⟩ := rfl
  cases Option.some.inj (seat.symm.trans at_)
  refine ⟨near,by decide_cbv,by rw [file_size]; decide,?_⟩
  unfold Case.near SystemLink.View.offset
  rw [show case.bytes.size = length from file_size]
  kernel_rfl

#print axioms displacement
end PC.LoadPair
end LinkReference.Equivalence.DriverPositiveExample
