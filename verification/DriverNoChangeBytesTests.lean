import DriverNoChangeBytes

namespace DriverNoChangeBytes.Tests
open SystemLink SystemLink.Meaning

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- One R load. A dormant IRELATIVE record precedes two identical
-- eight-byte constants. Its target is the first one, at offset 144.
private def image : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0, 0,0,0,0,0,0,0,0,
  2,0,62,0,1,0,0,0, 0,0,1,0,0,0,0,0,
  64,0,0,0,0,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,0,0,64,0,56,0, 1,0,64,0,0,0,0,0,
  1,0,0,0,4,0,0,0, 0,0,0,0,0,0,0,0,
  0,0,1,0,0,0,0,0, 0,0,1,0,0,0,0,0,
  160,0,0,0,0,0,0,0, 160,0,0,0,0,0,0,0,
  0,16,0,0,0,0,0,0,
  144,0,1,0,0,0,0,0, 37,0,0,0,0,0,0,0, 0,0,1,0,0,0,0,0,
  11,22,33,44,55,66,77,88, 11,22,33,44,55,66,77,88]⟩

private def load : Short.Header := ⟨1,4,0,65536,160,160,4096⟩
private def input : Contribution :=
  ⟨1,".rodata",1,2,8,8,0,0,⟨#[11,22,33,44,55,66,77,88]⟩,#[]⟩

private def placed (f : File) (a : Nat) (range : Nat × Nat) : Case :=
  ⟨{options := {fixed := true}, link := default, atoms := #[⟨0,input⟩]},
    {base := ({} : Std.HashMap Section Nat).insert (0,1) a, startup := some range},f⟩

private theorem loads : Short.loads image = [load] := by rfl

private theorem mapped : Short.Mappable false image := by
  constructor
  · decide +kernel
  · rw [loads]
    simp only [List.mem_singleton,forall_eq]
    decide +kernel
  · rw [loads]
    exact .cons (by simp) .nil

/-- The last byte is exactly the end of the stored range. -/
theorem positive : ∃ f, File.open image (some (0,0)) = .ok f ∧
    (placed f 65688 (0,0)).holds 0 65688 = true ∧ (placed f 65688 (0,0)).sections = true := by
  have ok : (match File.open image (some (0,0)) with
    | .ok _ => true | .error _ => false) = true := by decide +kernel
  split at ok
  · rename_i f opened
    let c := placed f 65688 (0,0)
    have data : c.data 0 = input := by simp [Case.data,c,placed,input,Contribution.code]
    have present : c.present = [(0,65688)] := by simp [Case.present,c,placed,input]
    have kept : Kept c 0 65688 := by
      constructor
      · simp [present]
      all_goals rw [data]
      all_goals decide +kernel
    have stored : Stored image load 65688 (c.data 0) := by
      rw [data]
      exact ⟨by simp [loads],rfl,rfl,by decide,by decide⟩
    have patch : CoreLink.Patch.puts (image.set! 159 89) [(152,input.data)] = .ok image := by
      rfl
    have yes := holds_of_puts (c := c) opened mapped kept stored (by rw [data]; rfl)
      patch (.cons (by simp) .nil) (by rw [data]; exact List.mem_cons_self)
    refine ⟨f,opened,yes,?_⟩
    change c.sections = true
    simp [Case.sections,present,yes]
  · contradiction

private def check (b : ByteArray) (a := 65688) (range := (0,0)) : Option Bool :=
  match File.open b (some range) with
  | .error _ => none
  | .ok f => some ((placed f a range).holds 0 a)

-- Distinguish a failed contents check from a rejected file.
#guard check image == some true
#guard check (image.set! 159 89) == some false
#guard check (image.set! 68 0) == some false
#guard check (image.set! 68 6) == some false
#guard check (image.set! 96 159) == some false
#guard check image 65680 == some true
#guard check image 65680 (65656,65680) == some false
#guard check image 65688 (65656,65680) == some true

#print axioms positive
end DriverNoChangeBytes.Tests
