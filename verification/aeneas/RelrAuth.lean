import RelrAuthWindow

/-! The authenticated encoder checks each cursor advance for overflow.
Beyond the last u64 address the mathematical window must be empty, so
returning to the literal loop preserves the codec's exact word stream. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr
namespace Relr.Extracted.Auth
open History Encoder

private abbrev Words := alloc.vec.Vec Std.U64
private abbrev vals (xs : List Std.U64) := xs.map UScalar.val

private def resume (s : Slice Std.U64) (i : Std.Usize) (out : Words) :
    Option Std.U64 → Result Words
  | none => encode_auth_loop0 i s out
  | some c => do
    let (v, j) ← encode_auth_loop0_loop1 s out i c
    encode_auth_loop0 j s v

private theorem atEnd (s : Slice Std.U64) (i : Std.Usize) (v : Words)
    (stop : s.val.drop i.val = []) : resume s i v none = ok v := by
  simp only [resume, encode_auth_loop0]
  rw [loop.eq_1]
  simp [encode_auth_loop0.body, peek, stop]

private theorem literal (s : Slice Std.U64) (i : Std.Usize) (out v : Words)
    (x : Std.U64) (xs : List Std.U64)
    (h : s.val.drop i.val = x :: xs) (even : x.val % 2 = 0)
    (store : out.push x = ok v) :
    ∃ j : Std.Usize, resume s i out none = resume s j v (Std.U64.checked_add x 8#u64) ∧
      vals (s.val.drop j.val) = skip x.val (vals xs) ∧
      i.val < j.val ∧ j.val ≤ s.val.length := by
  have lt : i.val < s.val.length := by
    have := congrArg List.length h
    simp at this
    omega
  have parity := evenMask x even
  have e := incVal s i lt
  have size : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
  have checked := checkedInc i (by omega)
  have tail : s.val.drop (inc i).val = xs := by
    rw [e, ← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
  obtain ⟨j, run, spec, lo, high⟩ := skipBase s x (inc i) (by omega) xs tail
  refine ⟨j, ?_, spec, by omega, high⟩
  unfold inc at run
  simp only [resume, encode_auth_loop0]
  rw [loop.eq_1]
  cases cursor : Std.U64.checked_add x 8#u64 <;>
    simp [*, encode_auth_loop0.body, peek, lift]
  congr 1
  funext ⟨_, _⟩
  simp

private theorem emptyWindow (s : Slice Std.U64) (i j : Std.Usize) (out : Words)
    (c m : Std.U64)
    (run : encode_auth_loop0_loop1_loop0 i s c 0#u64 = ok (j, m))
    (zero : m.val = 0) :
    resume s i out (some c) = resume s j out none := by
  have eq : m = 0#u64 := UScalar.eq_of_val_eq zero
  simp only [resume, encode_auth_loop0_loop1]
  rw [loop.eq_1]
  simp [encode_auth_loop0_loop1.body, run, eq]

private theorem bitmapStep (s : Slice Std.U64) (i j : Std.Usize) (out v : Words)
    (c m : Std.U64)
    (run : encode_auth_loop0_loop1_loop0 i s c 0#u64 = ok (j, m))
    (nz : m.val ≠ 0) (store : out.push (Std.U64.wrapping_shl m 1#u32 ||| 1#u64) = ok v) :
    resume s i out (some c) = resume s j v (Std.U64.checked_add c 504#u64) := by
  have ne : m ≠ 0#u64 := fun h => nz (by rw [h]; rfl)
  have shift : (m <<< 1#i32 : Result Std.U64) = ok (Std.U64.wrapping_shl m 1#u32) := rfl
  have cast : IScalar.hcast .U32 1#i32 = 1#u32 := rfl
  have span : (63#u64 * 8#u64 : Result Std.U64) = ok 504#u64 := rfl
  have span' : Std.U64.wrapping_mul 63#u64 8#u64 = 504#u64 := rfl
  simp only [resume, encode_auth_loop0_loop1]
  rw [loop.eq_1]
  cases cursor : Std.U64.checked_add c 504#u64 <;>
    simp [*, encode_auth_loop0_loop1.body, lift]

theorem advance (c d : Std.U64) (fuel : Nat) (xs : List Std.U64) (acc : List Nat) :
    scanPack 8 id (mark 8 63) fuel ((Std.U64.checked_add c d).map UScalar.val) (vals xs) acc =
    scanPack 8 id (mark 8 63) fuel (some (c.val + d.val)) (vals xs) acc := by
  have bounds := Std.U64.checked_add_bv_spec c d
  cases h : Std.U64.checked_add c d with
  | some next =>
    rw [h] at bounds
    rw [Option.map_some, bounds.2.1]
  | none =>
    rw [h] at bounds
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        have small : x.val < c.val + d.val := by
          have past : Std.U64.max < c.val + d.val := bounds
          have hx : x.val ≤ Std.U64.max := by scalar_tac
          omega
        have miss : mark 8 63 (c.val + d.val) x.val = none := by
          simp [mark, Nat.not_le.mpr small]
        cases xs <;> simp [vals, scanPack, pairScan, miss]

private theorem simulation (s : Slice Std.U64)
    (even : ∀ x ∈ s.val, x.val % 2 = 0)
    (fuel : Nat) (i : Std.Usize) (cur : Option Std.U64) (out : Words)
    (room : out.val.length ≤ i.val) (hi : i.val ≤ s.val.length)
    (enough : (s.val.drop i.val).length ≤ fuel) :
    ∃ v, resume s i out cur = ok v ∧
      vals v.val = scanPack 8 id (mark 8 63) fuel
        (cur.map UScalar.val) (vals (s.val.drop i.val)) (vals out.val).reverse := by
  have empty (endOf : s.val.drop i.val = []) : resume s i out cur = ok out := by
    cases cur with
    | none => exact atEnd s i out endOf
    | some c =>
      obtain ⟨m, j, run, eq, _, le⟩ := fill s c i 0#u64 hi _ rfl
      rw [endOf, List.map_nil, pairScan, Prod.mk.injEq] at eq
      rw [emptyWindow s i j out c m run eq.1.symm]
      exact atEnd s j out (by simpa using eq.2.symm)
  cases fuel with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    exact ⟨out, empty e, by simp [scanPack]⟩
  | succ fuel =>
    cases e : s.val.drop i.val with
    | nil => exact ⟨out, empty e, by simp [vals, scanPack]⟩
    | cons x xs =>
      have lt : i.val < s.val.length := by
        have := congrArg List.length e
        simp at this
        omega
      have capacity := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt room lt) s.property
      have more (j : Std.Usize) (hj : i.val < j.val) : (s.val.drop j.val).length ≤ fuel := by
        simp only [List.length_drop] at enough ⊢
        omega
      obtain ⟨a, store, appended⟩ := pushWord out x capacity
      obtain ⟨j, lit, ds, gt, jle⟩ := literal s i out a x xs e
        (even x (List.mem_of_mem_drop (i := i.val) (by rw [e]; simp))) store
      obtain ⟨v, cont, model⟩ := simulation s even fuel j (Std.U64.checked_add x 8#u64) a
        (by rw [appended, List.length_append, List.length_singleton]; omega) jle (more j gt)
      have direct := lit.trans cont
      rw [advance, ds, appended] at model
      simp only [vals, List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, show (8#u64).val = 8 from rfl] at model
      cases cur with
      | none => exact ⟨v, direct, by simpa only [vals, List.map_cons, Option.map_none, scanPack] using! model⟩
      | some c =>
        obtain ⟨m, k, run, eq, low, high⟩ := fill s c i 0#u64 hi _ rfl
        rw [e, List.map_cons, show (0#u64).val = 0 from rfl] at eq
        obtain ⟨cap, _, zero, same⟩ := progress (bits c.val) 0 (x.val :: vals xs) (by decide)
        unfold vals at cap zero same
        rw [eq] at zero same
        simp only [vals, List.map_cons, Option.map_some, scanPack, eq]
        by_cases nz : m.val = 0
        · have suffix := (zero nz).2
          have lengths := congrArg List.length e
          have lengths' := congrArg List.length suffix
          simp only [List.length_map, List.length_drop, List.length_cons] at lengths lengths'
          have ki : k = i := UScalar.eq_of_val_eq (by omega)
          subst k
          exact ⟨v, (emptyWindow s i i out c m run nz).trans direct, by rw [ite_eq_left nz]; exact model⟩
        · have step : i.val < k.val := by
            by_contra h
            have ki : k = i := UScalar.eq_of_val_eq (by omega)
            subst k
            exact nz (same (by simp [e]))
          rw [eq] at cap
          let entry := Std.U64.wrapping_shl m 1#u32 ||| 1#u64
          have val : entry.val = 2*m.val+1 := bitmapValue m cap
          obtain ⟨b, put, added⟩ := pushWord out entry capacity
          obtain ⟨u, rest, spec⟩ := simulation s even fuel k (Std.U64.checked_add c 504#u64) b
            (by rw [added, List.length_append, List.length_singleton]; omega) high (more k step)
          refine ⟨u, (bitmapStep s i k out b c m run nz put).trans rest, ?_⟩
          rw [ite_eq_right nz]
          rw [advance] at spec
          simpa only [vals, added, List.map_append, List.map_singleton, List.reverse_append,
            List.reverse_singleton, List.singleton_append, val] using! spec
termination_by fuel
decreasing_by all_goals simp_all only [Nat.lt_add_one]

/-- On any even addresses, sorting and the checked-cursor loop produce the
canonical 64-bit RELR encoding, including repeats and mixed residues. -/
theorem encodeSites (s : Slice Std.U64) (even : ∀ x ∈ s.val, x.val % 2 = 0) :
    encode_auth s ⦃ words sorted =>
      sorted.val.Perm s.val ∧ sorted.val.Pairwise (fun x y => x.val ≤ y.val) ∧
      words.val.map UScalar.val = Relr.encode 8 (canonical (s.val.map UScalar.val)) ⦄ := by
  unfold encode_auth
  apply WP.spec_bind (core.slice.Slice.sort_unstable_u64.spec s)
  rintro sorted ⟨perm, order⟩
  have ev : ∀ x ∈ sorted.val, x.val % 2 = 0 := fun x h => even x (perm.mem_iff.mp h)
  obtain ⟨v, run, model⟩ := simulation sorted ev sorted.val.length 0#usize none
    (alloc.vec.Vec.new Std.U64) (by simp) (by simp) (by simp)
  simp only [resume] at run
  rw [run, bind_ok, WP.spec_ok]
  refine ⟨perm, order, ?_⟩
  have canon := canonical_ext (xs := sorted.val.map UScalar.val) (ys := s.val.map UScalar.val)
    (fun _ => (perm.map UScalar.val).mem_iff)
  rw [← canon, ← scanEncode_eq 8 (.inr rfl) _ (List.pairwise_map.mpr order)]
  simpa only [vals, List.length_map, List.drop_zero, scanEncode, Option.map_none,
    show (0#usize).val = 0 by simp] using! model

#print axioms advance
#print axioms encodeSites
end Relr.Extracted.Auth
