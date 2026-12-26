import DriverLoadAlign

/-! All three projections in the x86-64 view come from the same ordered
program header table, including non-LOAD rows. -/
namespace DriverReadPages
open Relr SystemLink SystemLink.Meaning

def parsed (b : ByteArray) : List Relr.Elf.Format.Program :=
  let f := Machine.x86.format
  let (start,count) := f.programs b
  (List.range count).map fun i => f.readProgram b (start+f.program*i)

def seg (h : Relr.Elf.Format.Program) : Mapping.Segment :=
  ⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩

private theorem nextStep {x : Except String α} {k : α → Except String β} {v : β}
    (ok : x >>= k = .ok v) : ∃ a, k a = .ok v := by
  obtain ⟨a,_,h⟩ := CoreLink.bind_ok.mp ok
  exact ⟨a,h⟩

-- Follow the parser as in DriverLoadAlign.opened, retaining the
-- physical addresses that the access projection drops.
private theorem projections {b startup f} (ok : File.open b startup = .ok f) :
    f.view.segments = f.view.access.map (·.1) ∧
    f.view.physical = (parsed b).map (fun h => (seg h,h.load)) := by
  unfold File.open at ok
  split at ok
  · rename_i v read
    cases ok
    unfold View.read at read
    obtain ⟨w,raw,done⟩ := CoreLink.bind_ok.mp read
    split at done
    · cases done
      change w.segments = w.access.map (·.1) ∧
        w.physical = (parsed b).map (fun h => (seg h,h.load))
      -- Skip each successful action up to the packed relocation decoder.
      obtain ⟨_,h⟩ := nextStep raw
      obtain ⟨_,h⟩ := nextStep h
      obtain ⟨_,h⟩ := nextStep h
      -- Both the dynamic and startup paths resume at this continuation.
      extract_lets at h
      rename_i k
      have reaches : ∃ z, k z = .ok w := by
        split at h
        · obtain ⟨_,h⟩ := nextStep h
          obtain ⟨_,h⟩ := nextStep h
          exact nextStep h
        · obtain ⟨_,h⟩ := nextStep h
          split at h
          · exact nextStep h
          · split at h <;> exact nextStep h
        · exact nextStep h
      obtain ⟨⟨ts,direct⟩,hk⟩ := reaches
      obtain ⟨_,hk⟩ := nextStep hk
      split at hk
      · obtain ⟨_,hk⟩ := nextStep hk
        obtain ⟨_,hk⟩ := nextStep hk
        -- All PLT table choices feed the same final view constructor.
        extract_lets finish at hk
        have ends : ∃ j, finish j = .ok w := by
          split at hk
          · exact nextStep hk
          · exact nextStep hk
          · obtain ⟨_,hk⟩ := nextStep hk
            split at hk <;> exact nextStep hk
          · exact nextStep hk
        obtain ⟨_,last⟩ := ends
        obtain ⟨⟨_,_,_⟩,last⟩ := nextStep last
        obtain ⟨_,last⟩ := nextStep last
        cases last
        exact ⟨rfl,rfl⟩
      · cases hk
    · cases done
  · cases ok

theorem opened {b startup f} (ok : File.open b startup = .ok f) :
    f.view.segments = (parsed b).map seg ∧
    f.view.access = (parsed b).map (fun h => (seg h,h.flags,h.align)) ∧
    f.view.physical = (parsed b).map (fun h => (seg h,h.load)) := by
  obtain ⟨segments,physical⟩ := projections ok
  have access : f.view.access = (parsed b).map (fun h => (seg h,h.flags,h.align)) :=
    (DriverLoadAlign.opened ok).1
  refine ⟨?_,access,physical⟩
  rw [segments,access,List.map_map]
  rfl

#print axioms opened
end DriverReadPages
