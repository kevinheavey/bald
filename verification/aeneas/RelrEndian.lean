import Flip
import RelrLoad
import RelrReopen

/-! X76 and X77. A big-endian output pass calls the Rust byte swap on each
field after the little-endian writer. Padding words undergo the same swap. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open History

theorem flipWord (n : Std.Usize) (s : Slice Std.U8) (len : n.val ≤ s.val.length) :
    flip.flip n s ⦃ out => out.val = (s.val.take n.val).reverse ++ s.val.drop n.val ⦄ := by
  simp only [flip.flip, lift, bind_ok, Array.to_slice_mut]
  step*
  · cases r <;> simp_all
  · subst r
    simp_all [core.slice.Slice.reverse, Array.to_slice, Array.from_slice, List.setSlice!, List.slice]

private abbrev Field (n : Std.Usize) := Std.Array Std.U8 n

private def reversed {n : Std.Usize} (a : Field n) : Result (Field n) := do
  let (s, back) ← lift (Array.to_slice_mut a)
  let r ← flip.flip n s
  ok (back r)

private theorem reverseField {n : Std.Usize} (a : Field n) :
    reversed a ⦃ r => r.val = a.val.reverse ⦄ := by
  simp only [reversed, Array.to_slice_mut, lift, bind_ok]
  apply WP.spec_bind (flipWord n (Array.to_slice a) (by simp))
  intro r post
  simp [WP.spec_ok, Array.from_slice, post]

private theorem swapLoop {n : Std.Usize} (fields : Slice (Field n)) :
    flip.words_loop ⟨fields, 0⟩ (fun it => it) ⦃ out =>
      out.slice.val.map (·.val) = fields.val.map (fun a => a.val.reverse) ⦄ := by
  unfold flip.words_loop
  apply WP.spec_mono (core.slice.iter.IterMut.loop_updateBody.spec
    reversed (fun _ a r => r.val = a.val.reverse) flip.words_loop.body ⟨fields, 0⟩
    rfl (fun _ _ => reverseField _) (by
      intro it back
      unfold flip.words_loop.body core.slice.iter.IterMut.updateBody
      fcongr 1
      funext ⟨option, _, _⟩
      cases option <;> simp [reversed, uncurry, lift, Array.to_slice_mut, Std.bind_assoc]))
  intro out spec
  obtain ⟨len, each⟩ := spec
  change out.slice.val.length = fields.val.length at len
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  simp only [List.length_map] at hi hj
  simpa only [List.getElem_map, getElem!_pos out.slice.val i hi, getElem!_pos fields.val i hj] using each i hj

private theorem reversedBytes (n : Std.Usize) (positive : 0 < n.val)
    (fields : List (Field n)) (ws : List Nat)
    (eq : (fields.flatMap (·.val)).map UScalar.val = serialize n.val false ws) :
    (fields.flatMap (fun a => a.val.reverse)).map UScalar.val = serialize n.val true ws := by
  induction fields generalizing ws with
  | nil =>
    have h := congrArg List.length eq
    simp only [List.flatMap_nil, List.map_nil, List.length_nil, byteSize] at h
    have nil := List.length_eq_zero_iff.mp ((Nat.mul_eq_zero.mp h.symm).resolve_left (Nat.ne_of_gt positive))
    simp [nil, serialize]
  | cons a rest ih =>
    rw [List.flatMap_cons, List.map_append] at eq
    cases ws with
    | nil =>
      have h := congrArg List.length eq
      simp [serialize] at h
      omega
    | cons x xs =>
      have len : (octets n.val x).length = n.val := by
        simpa [serialize, order] using byteSize n.val false [x]
      simp only [serialize, order, Bool.false_eq_true, ↓reduceIte] at eq
      obtain ⟨head, tail⟩ := List.append_inj eq (by simp [len])
      simp [List.flatMap_cons, head, ih xs tail, serialize, order]

/-- The extracted `words` loop reverses all fields, including padding.
Only the outer partition into parallel batches is outside this proof. -/
theorem swapTable (n : Std.Usize) (positive : 0 < n.val) (ws : List Nat) (data : Slice Std.U8)
    (eq : data.val.map UScalar.val = serialize n.val false ws) :
    flip.words n data ⦃ out => out.val.map UScalar.val = serialize n.val true ws ⦄ := by
  unfold flip.words
  apply WP.spec_bind (core.slice.Slice.as_chunks_mut.spec n data positive)
  rintro ⟨⟨fields, tail⟩, back⟩ ⟨_, rem, _, _, input, write⟩
  have empty : tail.val = [] := by
    have len := congrArg List.length eq
    simp only [List.length_map, byteSize] at len
    apply List.length_eq_zero_iff.mp
    rw [rem, len]
    simp
  simp only [empty, List.append_nil] at input
  simp only [MutASlice.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    core.slice.Slice.iter_mut, bind_ok]
  apply WP.spec_bind (swapLoop fields)
  intro out each
  have len := congrArg List.length each
  simp only [List.length_map] at len
  rw [WP.spec_ok, write out.slice tail len rfl, empty, List.append_nil, List.flatMap_def, each,
    ← List.flatMap_def]
  exact reversedBytes n positive fields.val ws (by rwa [input])

def outputFields (n : Std.Usize) (big : Bool) (bytes : Slice Std.U8) :=
  if big then flip.words n bytes else ok bytes

private theorem fieldOrder (n : Std.Usize) (positive : 0 < n.val) (big : Bool)
    (ws : List Nat) (data : Slice Std.U8)
    (eq : data.val.map UScalar.val = serialize n.val false ws) :
    outputFields n big data ⦃ out => out.val.map UScalar.val = serialize n.val big ws ⦄ := by
  cases big with
  | false => exact (WP.spec_ok _).mpr eq
  | true => exact swapTable _ positive _ _ eq

def fieldBytes : WordSize → Std.Usize
  | .Four => 4#usize
  | .Eight => 8#usize

/-- For either word size and byte order, the independent loader on the
published table visits each distinct input once, misses every other query
and agrees with fresh relocation at every bias. -/
theorem stream (size : WordSize) (big : Bool) (hint : Std.U64) (file : Slice Std.U8)
    (p : Placement) (valid : Valid size p)
    (fit : ∀ x ∈ p.sites.val, x.val < 256 ^ (wordBytes size).val) :
    attempt size hint file p ⦃ r => r.1 = .published →
      outputFields (fieldBytes size) big (sectionData r.2.1 p) ⦃ out =>
        let bytes := out.val.map UScalar.val
        bytes = serialize (wordBytes size).val big (paddedWords size p) ∧
        (paddedWords size p).length = p.bytes.val / (wordBytes size).val ∧
        LoadedTable size p big bytes ⦄ ⦄ := by
  let n := fieldBytes size
  have width : n.val = (wordBytes size).val := by cases size <;> rfl
  apply WP.spec_mono (onePass size hint file p valid)
  intro r eq done
  rw [done] at eq
  obtain ⟨raw, count⟩ := publishedBytes size file p _ eq
  have input : (sectionData r.2.1 p).val.map UScalar.val =
      serialize n.val false (paddedWords size p) := by
    simpa only [sectionData, Slice.from_val, List.map_take, List.map_drop, width] using raw
  apply WP.spec_mono (fieldOrder n (by cases size <;> decide) big _ _ input)
  intro out converted
  rw [width] at converted
  rw [converted]
  exact ⟨rfl, count, loadTable size p (fun x hx => ⟨valid.1 x hx, fit x hx⟩) big _
    (readPadding size p big valid fit)⟩

#print axioms flipWord
#print axioms swapTable
#print axioms stream
end Relr.Extracted
