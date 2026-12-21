import LinkReferenceRiscV
import LinkReferenceArchOutput

/-! The producer and auditor can only select gp-relative forms when
every selected file permits the ABI register to be used as gp. -/
namespace LinkReference.RiscV.Attributes
open LinkObjects Arch Relr.Elf

private theorem same_mem {ns x y} (ok : same ns) (a : x ∈ ns) (b : y ∈ ns) : x = y := by
  have one := List.all_eq_true.mp ok
  exact Option.some.inj ((eq_of_beq (one x a)).symm.trans (eq_of_beq (one y b)))

theorem agreement {files a b} (ok : validate files = .ok ())
    (ma : a ∈ files) (mb : b ∈ files) :
    a.stack = b.stack ∧ (a.atomics = 1 → b.atomics ≠ 3) ∧
      (a.x3 = b.x3 ∨ (a.x3 ≤ 1 ∧ b.x3 ≤ 1) ∨
        ((a.x3 = 0 ∨ a.x3 = 2) ∧ (b.x3 = 0 ∨ b.x3 = 2))) := by
  obtain ⟨_,stack,next⟩ := bind_read ok
  obtain ⟨_,atomics,next⟩ := bind_read next
  have usage := next
  refine ⟨same_mem (checked stack) (List.mem_map_of_mem ma) (List.mem_map_of_mem mb),?_,?_⟩
  · intro first last
    have compat := checked atomics
    have x : files.any (·.atomics == 1) := List.any_eq_true.mpr ⟨a,ma,by simp [first]⟩
    have y : files.any (·.atomics == 3) := List.any_eq_true.mpr ⟨b,mb,by simp [last]⟩
    simp only [x,y] at compat
    contradiction
  have choices := checked usage
  simp only [Bool.or_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at choices
  rcases choices with (one | gp) | shadow
  · exact .inl (same_mem one (List.mem_map_of_mem ma) (List.mem_map_of_mem mb))
  · exact .inr (.inl ⟨gp a ma,gp b mb⟩)
  exact .inr (.inr ⟨shadow a ma,shadow b mb⟩)

theorem permitted {objects relax gp arch}
    (ok : choose objects relax gp = .ok arch) :
    ∃ files, objects.mapM read = .ok files ∧ validate files = .ok () ∧
      (arch.mayUseGP = true ↔ gp = true ∧
        ∀ b ∈ objects, ∃ info, read b = .ok info ∧ info.x3 ≤ 1) := by
  obtain ⟨files,parsed,next⟩ := bind_read ok
  obtain ⟨res,valid,next⟩ := bind_read next
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨_,_,done⟩ := bind_read next
  cases done
  cases res
  refine ⟨files,parsed,valid,?_⟩
  change (gp && allowsGP files) = true ↔ _
  rw [Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [allowsGP,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro allow b mem
    obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨info,atRow,readOk⟩ := (read_slots parsed).2 i b h
    exact ⟨info,readOk,allow info (List.mem_of_getElem? atRow)⟩
  intro allow info mem
  obtain ⟨i,h⟩ := List.mem_iff_getElem?.mp mem
  have len := (read_slots parsed).1
  have bound : i < objects.length := by
    have := (List.getElem?_eq_some_iff.mp h).choose
    omega
  obtain ⟨_,atRow,got⟩ := (read_slots parsed).2 i objects[i] (List.getElem?_eq_getElem bound)
  obtain ⟨_,parsed',fits⟩ := allow _ (List.getElem_mem bound)
  rw [h] at atRow
  cases atRow
  rw [got] at parsed'
  cases parsed'
  exact fits

end LinkReference.RiscV.Attributes
