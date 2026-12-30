import PlainObject
import WasmReachRecords

/-! What the walk has to know of its objects, from what the proofs about Bald's parser say of them. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open WasmLink.Plain (Says)
open WasmLink.Meaning (Link)
namespace WasmReachSaid
open WasmReach (Object Chunk)
set_option linter.unusedSimpArgs false

variable {σ : Type} [Foreign σ]

plain_object WasmReach.relocsOf

/-- The relocations of an object that says what its file says name the same symbols. -/
theorem targets_said {o : Object} {c : Chunk} {fs : List WasmLink.Fixup}
    (same : (plainChunk o c).fixups = fs) {fx : WasmLink.Fixup} (mem : fx ∈ fs) (place : fx.kind ≠ 9) {j : Nat} (target : fx.target = .symbol j) :
    ∃ k ∈ WasmReach.named (WasmReach.relocsOf o c), k.val = j := by
  have mem : fx ∈ (WasmReach.relocsOf o c).map fixup := by
    have : (WasmReach.relocsOf o c).map fixup = fs := same
    rw [this]; exact mem
  obtain ⟨r, there, rfl⟩ := List.mem_map.mp mem
  by_cases six : r.kind = 6#u8
  · simp [fixup, six] at target
  refine ⟨UScalar.cast .Usize r.index, List.mem_filterMap.mpr ⟨r, there, ite_eq_right ?_⟩, ?_⟩
  · rintro (e | e)
    · exact place e
    · exact six (UScalar.eq_of_val_eq e)
  · have big : r.index.val < 2 ^ UScalarTy.Usize.numBits := by
      have := r.index.hBounds
      have := Std.Usize.bounds_eq
      scalar_tac
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt big]
    simpa [fixup, six] using target

/-- The chunk at a place, if the list says what the file has in each. -/
theorem chunk_at {α : Type} {o : Object} {l : List Chunk} {items : List α} {all : List (_root_.Array WasmLink.Fixup)} {say : α → _root_.Array WasmLink.Fixup → WasmLink.Plain.Chunk}
    (same : l.map (plainChunk o) = (items.zip all).map fun x => say x.1 x.2) (count : items.length = all.length) {n : Nat} {fs : _root_.Array WasmLink.Fixup}
    (at_ : all[n]? = some fs) : ∃ c, l[n]? = some c ∧ plainChunk o c = say (items[n]'(count ▸ (List.getElem?_eq_some_iff.mp at_).1)) fs := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp at_
  have one := congrArg (·[n]?) same
  simp only [List.getElem?_map] at one
  rw [List.getElem?_eq_getElem (l := items.zip all) (by simp; omega)] at one
  obtain ⟨c, here, e⟩ := Option.map_eq_some_iff.mp one
  exact ⟨c, here, by simpa [List.getElem_zip] using e⟩

/-- **What the walk needs to know of the objects.** Bald's list `objs` has the file `f` of the link at `object f`. No function or segment has the offset of a
section, which only debug information has. -/
theorem reads_said {objs : List Object} {l : Link} {object : Nat → Nat}
    (files : ∀ (f : Nat) file, l.files[f]? = some file → WasmLink.WellFormed file ∧ ∃ o numbers, objs[object f]? = some o ∧ Says file (said o) numbers)
    (places : ∀ file ∈ l.files, ∀ fs ∈ file.code.toList ++ file.data.toList, ∀ fx ∈ fs, fx.kind ≠ 9) : WasmReach.Reads objs l object where
  code := by
    intro f i file n fixups at_ own fields
    obtain ⟨good, o, numbers, there, held⟩ := files f file at_
    simp only [WasmLink.Meaning.Link.fields?, at_, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff] at fields
    obtain ⟨fs, found, e⟩ := fields
    cases e
    unfold WasmLink.Meaning.defined? at found
    have own : (if i < (WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size then none
      else some (i - (WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size)) = some n := own
    by_cases up : i < (WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size
    · rw [ite_eq_left up] at own; cases own
    rw [ite_eq_right up] at own found
    cases own
    obtain ⟨c, here, same⟩ := chunk_at (say := fun (x : WasmLink.Function) fs => WasmLink.Plain.chunk x.body fs) held.code (by simpa using good.code.symm) (by simpa using found)
    exact ⟨o, c, there, here, fun fx mem j target => targets_said (congrArg (·.fixups) same) mem
      (places file (_root_.Array.mem_of_getElem? at_) fs (List.mem_append_left _ (by simpa using _root_.Array.mem_of_getElem? found)) fx (by simpa using mem)) target⟩
  data := by
    intro f s p fixups fields
    simp only [WasmLink.Meaning.Link.fields?, WasmLink.Meaning.Link.segment?, Option.bind_eq_bind, Option.bind_eq_some_iff] at fields
    obtain ⟨x, ⟨file, at_, x_⟩, e⟩ := fields
    split at x_
    swap
    · cases x_
    simp only [Option.bind_eq_some_iff] at x_
    obtain ⟨w, segment, d, data, fs, found, x_⟩ := x_
    cases x_
    cases e
    obtain ⟨good, o, numbers, there, held⟩ := files f file at_
    have sizes : (file.module.data.toList.zip file.segments.toList).length = file.data.toList.length := by
      have := good.segments
      have := good.data
      simp; omega
    obtain ⟨c, here, same⟩ := chunk_at (say := fun (x : WasmLink.Data × WasmLink.Segment) fs => WasmLink.Plain.segment x.1 x.2 fs) held.data sizes (by simpa using found)
    exact ⟨o, c, there, here, fun fx mem j target => targets_said (congrArg (·.fixups) same) mem
      (places file (_root_.Array.mem_of_getElem? at_) fs (List.mem_append_right _ (by simpa using _root_.Array.mem_of_getElem? found)) fx (by simpa using mem)) target⟩

#print axioms reads_said
end WasmReachSaid
