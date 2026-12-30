import GotEntries
import ThreadFile
open Aeneas Aeneas.Std Result bald_got_types
open SystemLink SystemLink.Meaning SystemLink.Stages GotWords
/-! The words that Bald decides on for the library of `ThreadFile` are those of the file, so each holds what it is for. `x` comes from another file, and `y` is the library's own. -/
namespace GotEntriesExample
open GotEntries ThreadFile

/-- The library, whose number the loader writes. -/
def module_ : words.Module := ⟨true,true,0x12e8#u64,0x12f0#u64,0#u64⟩

theorem of {f : File} (r : Reads (case f)) : Of (case f) module_ where
  machine := r.machine
  shared := rfl
  numbered := nofun
  start := by rw [r.block]; rfl
  thread := by rw [r.block]; rfl
  bias := rfl

theorem names_x {f : File} (r : Reads (case f)) : Names (case f) 0 1 .Bound := ⟨by decide,finds r⟩
theorem names_y {f : File} (r : Reads (case f)) : Names (case f) 2 0 (.Own 0x12e8#u64) := ⟨rfl,owns r⟩

private theorem same {T : Type} {x y : T} {r : Aeneas.Std.Result T} (a : r = ok x) (b : r = ok y) : x = y := by have := a.symm.trans b; simpa using this
private theorem pair {a b x y : words.Word} (h : Array.make 2#usize [a,b] = Array.make 2#usize [x,y]) : a = x ∧ b = y := by
  have := congrArg (fun v : Std.Array words.Word 2#usize => v.val) h
  simpa [Array.make] using this

/-- There is a file with these words. Its two words for the general access to `x` hold what they are for. -/
theorem found : ∃ f, File.open bytes none = .ok f ∧ ∃ x y, module_.index .Bound = ok (Array.make 2#usize [x,y]) ∧ Has (case f) 0x1298 1 x ∧ Has (case f) 0x12a0 1 y ∧
    Spots.holds (case f) .general 0 0x1298 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  have r := reads own all
  obtain ⟨x,y,run,holds⟩ := index (a := 0x1298) (of r) (names_x r)
  obtain ⟨rfl,rfl⟩ := pair (same (show module_.index .Bound = ok (Array.make 2#usize [.Loaded .Module 0#u64,.Loaded .Block 0#u64]) from rfl) run)
  have one : Has (case f) 0x1298 1 (.Loaded .Module 0#u64) := listed r (e := ⟨0x1298,16,1,0⟩) (by decide)
  have two : Has (case f) 0x12a0 1 (.Loaded .Block 0#u64) := listed r (e := ⟨0x12a0,17,1,0⟩) (by decide)
  exact ⟨f,opened,_,_,run,one,two,holds one two⟩

/-- So do those for `y`, whose second word is a number. The same two words serve the module itself. -/
theorem held : ∃ f, File.open bytes none = .ok f ∧
    (∃ x y, module_.index (.Own 0x12e8#u64) = ok (Array.make 2#usize [x,y]) ∧ Has (case f) 0x12c0 0 x ∧ Has (case f) 0x12c8 0 y ∧ Spots.holds (case f) .general 2 0x12c0 = true) ∧
    ∃ w, module_.number = ok w ∧ Has (case f) 0x12c0 0 w ∧ Spots.holds (case f) .module 0 0x12c0 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  have r := reads own all
  have one : Has (case f) 0x12c0 0 (.Loaded .Module 0#u64) := listed r (e := ⟨0x12c0,16,0,0⟩) (by decide)
  have two : Has (case f) 0x12c8 0 (.Stored 0#u64) := zero own r
  refine ⟨f,opened,?_,?_⟩
  · obtain ⟨x,y,run,holds⟩ := index (a := 0x12c0) (of r) (names_y r)
    obtain ⟨rfl,rfl⟩ := pair (same (show module_.index (.Own 0x12e8#u64) = ok (Array.make 2#usize [.Loaded .Module 0#u64,.Stored 0#u64]) by
      simp only [words.Module.index,words.Module.number,module_,lift,bind_ok,ite_true]; congr) run)
    exact ⟨_,_,run,one,two,holds one two⟩
  · obtain ⟨w,run,holds⟩ := own_index (a := 0x12c0) (k := 0) (of r)
    obtain rfl := same (show module_.number = ok (.Loaded .Module 0#u64) from rfl) run
    exact ⟨_,run,one,holds one (zero own r)⟩

/-- So do the distances of both from the thread pointer, and the descriptor of `x`. -/
theorem distant : ∃ f, File.open bytes none = .ok f ∧
    (∃ w, module_.thread_offset .Bound = ok w ∧ Has (case f) 0x12a8 1 w ∧ Spots.holds (case f) .threadOffset 0 0x12a8 = true) ∧
    (∃ w, module_.thread_offset (.Own 0x12e8#u64) = ok w ∧ Has (case f) 0x12d0 0 w ∧ Spots.holds (case f) .threadOffset 2 0x12d0 = true) ∧
    ∃ n, module_.descriptor .Bound = ok n ∧ By (case f) 0x12b0 36 1 n.val ∧ Spots.holds (case f) .descriptor 0 0x12b0 = true := by
  obtain ⟨f,opened,own,all⟩ := opens
  have r := reads own all
  refine ⟨f,opened,?_,?_,?_⟩
  · obtain ⟨w,run,holds⟩ := thread_offset (a := 0x12a8) (of r) (names_x r)
    obtain rfl := same (show module_.thread_offset .Bound = ok (.Loaded .Thread 0#u64) from rfl) run
    have one : Has (case f) 0x12a8 1 (.Loaded .Thread 0#u64) := listed r (e := ⟨0x12a8,18,1,0⟩) (by decide)
    exact ⟨_,run,one,holds one⟩
  · obtain ⟨w,run,holds⟩ := thread_offset (a := 0x12d0) (of r) (names_y r)
    obtain rfl := same (show module_.thread_offset (.Own 0x12e8#u64) = ok (.Loaded .Thread 0#u64) by
      simp only [words.Module.thread_offset,module_,lift,bind_ok,ite_true]; congr) run
    have one : Has (case f) 0x12d0 0 (.Loaded .Thread 0#u64) := listed r (e := ⟨0x12d0,18,0,0⟩) (by decide)
    exact ⟨_,run,one,holds one⟩
  · obtain ⟨n,run,holds⟩ := descriptor (a := 0x12b0) (of r) (names_x r)
    obtain rfl := same (show module_.descriptor .Bound = ok 0#u64 from rfl) run
    have one : By (case f) 0x12b0 36 1 (0#u64 : Std.U64).val := listed r (e := ⟨0x12b0,36,1,0⟩) (by decide)
    exact ⟨_,run,one,holds one⟩

#print axioms found
#print axioms held
#print axioms distant
end GotEntriesExample
