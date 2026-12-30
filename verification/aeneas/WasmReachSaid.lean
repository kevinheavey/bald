import PlainObject
import WasmReachFlagged

/-! What the walk has to know of its objects, from what the proofs about Bald's parser say of them. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open WasmLink.Plain (Says SaysSymbol chunk_at)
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

/-- Bald's list `objs` has the file `f` of the link at `object f`, and that object says what the file says. Selection may have marked its parts. -/
def Saying (objs : List Object) (l : Link) (object : Nat → Nat) : Prop :=
  ∀ (f : Nat) file, l.files[f]? = some file → WasmLink.WellFormed file ∧ ∃ o numbers, objs[object f]? = some o ∧ Says file (said o).unmarked numbers

/-- **The relocations that the walk reads** are those of the files. -/
theorem reads_said {objs : List Object} {l : Link} {object : Nat → Nat} (files : Saying objs l object) : WasmReach.Reads objs l object where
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
    have found : file.code.toList[i-(WasmLink.Meaning.importsOf file.module WasmLink.Meaning.isFunc).size]? = some fs := by simpa using found
    have lt := (List.getElem?_eq_some_iff.mp found).1
    obtain ⟨c, here, same⟩ := chunk_at (say := fun (x : WasmLink.Function) fs => WasmLink.Plain.chunk x.body fs) ((List.map_map ..).symm.trans held.code)
      (List.getElem?_eq_getElem (l := file.module.functions.toList) (by have := good.code; simp at lt ⊢; omega)) found
    exact ⟨o, c, there, here, fun fx mem kind j target => targets_said (congrArg (·.fixups) same) mem kind target⟩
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
    obtain ⟨c, here, same⟩ := chunk_at (say := fun (x : WasmLink.Data × WasmLink.Segment) fs => WasmLink.Plain.segment x.1 x.2 fs) (item := (d, w))
      ((List.map_map ..).symm.trans held.data) (List.getElem?_zip_eq_some.mpr ⟨by simpa using data, by simpa using segment⟩) (by simpa using found)
    exact ⟨o, c, there, here, fun fx mem kind j target => targets_said (congrArg (·.fixups) same) mem kind target⟩

/-- **What an object defines has numbers after its imports.** -/
theorem numbered_said {o : Object} {file : WasmLink.ObjectFile} {numbers} (good : WasmLink.WellFormed file) (held : Says file (said o).unmarked numbers) : WasmReach.Numbered o := by
  intro s mem own
  have mem : plainSymbol s ∈ (said o).unmarked.symbols := List.mem_map_of_mem mem
  have own : (plainSymbol s).flags.testBit 4 = false := by
    have : s.flags.val &&& 2^4 = 0 := by simpa [WasmReach.Undefined] using own
    rw [Nat.and_two_pow] at this
    cases b : s.flags.val.testBit 4 with
    | false => exact b
    | true => rw [b] at this; cases this
  have lens := And.intro (congrArg List.length held.functionImports) (And.intro (congrArg List.length held.globalImports) (congrArg List.length held.tagImports))
  simp only [WasmLink.Plain.Object.unmarked, said, List.length_map] at lens
  refine ⟨fun is => ?_, fun _ => ⟨fun is => ?_, fun is => ?_⟩⟩
  · rw [lens.2.2]; exact held.numbered good mem own (kind := .tag) (by simp only [plainSymbol, kindOf, is]) (by simp) rfl
  · rw [lens.1]; exact held.numbered good mem own (kind := .func) (by simp only [plainSymbol, kindOf, is]) (by simp) rfl
  · rw [lens.2.1]; exact held.numbered good mem own (kind := .global) (by simp only [plainSymbol, kindOf, is]) (by simp) rfl

/-- **Bald's symbols are those of the files.** That a definition which its file keeps is active and not dropped is for selection to prove. -/
theorem mirrors_said {objs : List Object} {active : List Bool} {l : Link} {object : Nat → Nat} (files : Saying objs l object)
    (kept : ∀ r s, l.symbol? r = some s → l.defines r = true → s.kind ≠ .section_ → active[object r.1]? = some true ∧
      ∀ o t, objs[object r.1]? = some o → o.symbols.val[r.2]? = some t → ¬WasmReach.Dropped o t) : WasmReach.Mirrors objs active l object where
  defined r s h defines kind := by
    obtain ⟨on, stays⟩ := kept r s h defines kind
    obtain ⟨file, hf, hs⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨good, o, numbers, there, held⟩ := files r.1 file hf
    obtain ⟨p, hp, same⟩ := held.symbol_at hs
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp ((List.getElem?_map ..).symm.trans hp)
    refine ⟨on, o, t, there, ht, fun three => ?_, fun un => ?_, stays o t there ht, same.flags⟩
    · have := same.kind
      simp only [plainSymbol, kindOf, three, Option.some.injEq] at this
      exact kind this.symm
    · unfold Link.defines at defines
      rw [h] at defines
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at defines
      refine defines.1 (same.undefined.mp ?_)
      have un : ¬ t.flags.val &&& 2^4 = 0 := un
      rw [Nat.and_two_pow] at un
      cases b : t.flags.val.testBit 4 with
      | true => exact b
      | false => rw [b] at un; exact absurd (by simp) un

#print axioms reads_said
#print axioms numbered_said
#print axioms mirrors_said
end WasmReachSaid
