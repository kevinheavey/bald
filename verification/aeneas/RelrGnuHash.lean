import RelrSelection

/-! The four-byte and tail loops compute the byte-wise GNU symbol hash. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Changes.Names
open decode Reader InPlace Edit

abbrev Block := Std.Array Std.U8 4#usize

def mix (h : Std.U32) (b : Std.U8) :=
  (h.wrapping_mul 33#u32).wrapping_add (UScalar.cast .U32 b)

def hash (xs : List Std.U8) := xs.foldl mix 5381#u32

-- The unchecked build also needs to reduce a wrapped right operand.
set_option linter.unusedSimpArgs false in
private theorem one (s : Slice Block) (i : Nat) (x : Block) (xs : List Block)
    (tail : s.val.drop i = x :: xs) (h : Std.U32) :
    gnu_hash_loop0.body ⟨s,i⟩ h ⦃ r => r = cont (⟨s,i+1⟩, x.val.foldl mix h) ⦄ := by
  simp only [gnu_hash_loop0.body, nextItem s i x xs tail, bind_ok, lift]
  step*
  have data : x.val = [a1,b,c,d] := by
    subst_vars
    apply List.ext_getElem
    · simp
    intro j hj _
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simp at hj; omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl
  rw [data]
  congr 2
  apply UScalar.eq_of_val_eq
  clear data a1_post b_post c_post d_post
  simp [mix, UScalar.size_def, Nat.mod_add_mod, Nat.add_mod_mod, *]
  omega

private theorem blocks (s : Slice Block) (i : Nat) (xs : List Block)
    (tail : s.val.drop i = xs) (h : Std.U32) :
    gnu_hash_loop0 ⟨s,i⟩ h = ok ((xs.flatMap fun x => x.val).foldl mix h) := by
  induction xs generalizing i h with
  | nil =>
    unfold gnu_hash_loop0
    rw [loop.eq_1]
    simp [gnu_hash_loop0.body, doneSlice s i tail]
  | cons x xs ih =>
    obtain ⟨_, step, rfl⟩ := returned (one s i x xs tail h)
    have rest := ih (i+1) (by rw [← List.drop_drop, tail]; rfl) (x.val.foldl mix h)
    unfold gnu_hash_loop0 at rest ⊢
    rw [loop.eq_1]
    simp [step]
    exact rest

private theorem leftover (s : Slice Std.U8) (i : Nat) (xs : List Std.U8)
    (tail : s.val.drop i = xs) (h : Std.U32) :
    gnu_hash_loop1 ⟨s,i⟩ h = ok (xs.foldl mix h) := by
  induction xs generalizing i h with
  | nil =>
    unfold gnu_hash_loop1
    rw [loop.eq_1]
    simp [gnu_hash_loop1.body, doneSlice s i tail]
  | cons x xs ih =>
    have rest := ih (i+1) (by rw [← List.drop_drop, tail]; rfl) (mix h x)
    unfold gnu_hash_loop1 at rest ⊢
    rw [loop.eq_1]
    simp [gnu_hash_loop1.body, nextItem s i x xs tail, lift] at rest ⊢
    exact rest

private theorem join (n : Nat) (xs : List Std.U8) :
    (List.ofFn fun i : Fin n => (xs.drop (i.val * 4)).take 4).flatten ++ xs.drop (n*4) = xs := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ]
    have rest := ih (xs.drop 4)
    simp only [List.drop_drop] at rest
    simp only [List.flatten_cons, List.append_assoc, Fin.val_zero, Nat.zero_mul, List.drop_zero,
      Fin.val_succ, Nat.succ_mul]
    simp only [Nat.add_comm 4] at rest
    rw [rest, List.take_append_drop]

private theorem chunks (s : Slice Std.U8) :
    ∃ (ws : Slice Block) (rest : Slice Std.U8),
      core.slice.Slice.as_chunks 4#usize s = ok (ws, rest) ∧
      (ws.val.flatMap fun x => x.val) ++ rest.val = s.val := by
  rw [core.slice.Slice.as_chunks, ite_eq_right (by decide)]
  dsimp only
  refine ⟨_, _, rfl, ?_⟩
  simp [List.flatMap_def, List.map_ofFn, Function.comp_def, join]

theorem hashEq (s : Slice Std.U8) : gnu_hash s = ok (hash s.val) := by
  obtain ⟨ws,rest,run,eq⟩ := chunks s
  simp [gnu_hash, run, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    blocks ws 0 ws.val rfl, leftover rest 0 rest.val rfl, hash]
  rw [← List.foldl_append, eq]

#print axioms hashEq
end Relr.Extracted.Changes.Names
