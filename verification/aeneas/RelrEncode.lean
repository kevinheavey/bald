import RelrWindow

open Aeneas Aeneas.Std Result ControlFlow bald_elf_relr

namespace Relr.Extracted
open History

private abbrev input := sites.SortedSites.Insts.Bald_elf_relrWindowInput
private abbrev scan := sites.SortedSites.Insts.Bald_elf_relrWindowScan
private abbrev inc (i : Std.Usize) := Std.Usize.wrapping_add i 1#usize

private theorem incVal (s : Slice Std.U64) (i : Std.Usize) (h : i.val < s.val.length) :
    (inc i).val = i.val + 1 := by
  have bound : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
  rw [inc, Std.Usize.wrapping_add_val_eq, show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt (by omega)]

private theorem checkedInc (i : Std.Usize) (hi : i.val + 1 < UScalar.size .Usize) :
    (i + 1#usize : Result Std.Usize) = ok (Std.Usize.wrapping_add i 1#usize) := by
  change UScalar.tryMk .Usize (i.val + (1#usize).val) = _
  have good : UScalar.check_bounds .Usize (i.val + (1#usize).val) := by
    apply (UScalar.check_bounds_eq_inBounds _ _).mpr
    rw [show (1#usize).val = 1 by simp]
    rw [UScalar.size_def] at hi
    exact hi
  unfold UScalar.tryMk UScalar.tryMkOpt
  rw [dite_eq_left good]
  change ok _ = _
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq, Std.Usize.wrapping_add_val_eq,
    show (1#usize).val = 1 by simp, Nat.mod_eq_of_lt hi]

private theorem duplicate (x y : Std.U64) (i : Std.Usize) (hi : i.val + 1 < UScalar.size .Usize) :
    window.after_duplicate x (some y) i =
      ok (if x.val = y.val then some (inc i) else none) := by
  have checked := checkedInc i hi
  simp [*, window.after_duplicate,
    core.cmp.impls.PartialEqU64.eq, core.bool.Bool.then, liftFun2,
    window.after_duplicate.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once, inc]
  split <;> split <;> first | rfl | scalar_tac

private theorem duplicates (s : Slice Std.U64) (x : Std.U64) (i : Std.Usize)
    (hi : i.val ≤ s.val.length) (xs : List Std.U64) (eq : s.val.drop i.val = xs) :
    ∃ j : Std.Usize, window.Window.after_literal_loop scan x s i = ok j ∧
      (s.val.drop j.val).map UScalar.val = skip x.val (xs.map UScalar.val) ∧
      i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  have read : sites.SortedSites.Insts.Bald_elf_relrWindowScan.read s i = ok (xs.head?, s) := by
    rw [← eq, List.head?_drop]
    simp [sites.SortedSites.Insts.Bald_elf_relrWindowScan.read,
      sites.SortedSites.addresses, core.slice.Slice.get]
  unfold window.Window.after_literal_loop
  rw [loop.eq_1]
  cases xs with
  | nil =>
    refine ⟨i, ?_, by simp [eq, skip], le_rfl, hi⟩
    simp [window.Window.after_literal_loop.body, window.EvenAddress.get, read,
      window.after_duplicate, core.bool.Bool.then]
  | cons y ys =>
    have lt : i.val < s.val.length := by
        have := congrArg List.length eq
        simp at this
        omega
    have size : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
    have step : window.Window.after_literal_loop.body scan x s i =
        ok (if x.val = y.val then cont (s, inc i) else done i) := by
      simp only [List.head?_cons] at read
      simp [window.Window.after_literal_loop.body, window.EvenAddress.get, read,
        duplicate x y i (by omega)]
      by_cases h : x.val = y.val <;> simp [h]
    simp only [step, bind_ok]
    simp only [List.map_cons, skip]
    by_cases he : x.val = y.val <;> simp only [he, ↓reduceIte]
    · have e := incVal s i lt
      have tail : s.val.drop (inc i).val = ys := by
        rw [e, ← List.drop_drop, eq, List.drop_succ_cons, List.drop_zero]
      obtain ⟨j, run, spec, lo, high⟩ := duplicates s x (inc i) (by omega) ys tail
      exact ⟨j, run, by rw [← he]; exact spec, by omega, high⟩
    · exact ⟨i, rfl, by simp [eq], le_rfl, hi⟩
termination_by xs.length
decreasing_by simp_all only [List.length_cons]; omega

private theorem literal (w : Std.U64) (s : Slice Std.U64) (i : Std.Usize)
    (x : Std.U64) (xs : List Std.U64) (hw : w = 4#u64 ∨ w = 8#u64)
    (h : s.val.drop i.val = x :: xs) (even : x.val % 2 = 0) :
    ∃ j : Std.Usize, window.Cursor.literal w input ⟨s, i⟩ =
      ok (some (x, ⟨Std.U64.wrapping_add x w, 0#u64⟩), ⟨s, j⟩) ∧
      (s.val.drop j.val).map UScalar.val = skip x.val (xs.map UScalar.val) ∧
      i.val < j.val ∧ j.val ≤ s.val.length := by
  have lt : i.val < s.val.length := by
    have := congrArg List.length h
    simp at this
    omega
  have idx : s.index_usize i = ok x := by
    have hget : s.val[i.val]? = some x := by rw [← List.head?_drop, h]; rfl
    simp [Slice.index_usize, hget]
  have parity : x &&& 1#u64 = 0#u64 := by
    apply UScalar.eq_of_val_eq
    change (x.bv &&& (1#64)).toNat = 0
    rw [BitVec.toNat_and]
    change x.val &&& 1 = 0
    simpa using (Nat.and_two_pow_sub_one_eq_mod x.val 1).trans even
  have advance : window.EvenAddress.advance w x 1#u64 = ok (Std.U64.wrapping_add x w) := by
    have mul : (1#u64 * w : Result Std.U64) = ok w := by rcases hw with rfl | rfl <;> rfl
    have wrap : lift (Std.U64.wrapping_mul 1#u64 w) = ok w := by rcases hw with rfl | rfl <;> rfl
    rcases hw with rfl | rfl <;> simp [*, window.EvenAddress.advance, massert, lift] <;> rfl
  have e := incVal s i lt
  have size : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
  have checked := checkedInc i (by omega)
  have tail : s.val.drop (inc i).val = xs := by
    rw [e, ← List.drop_drop, h, List.drop_succ_cons, List.drop_zero]
  obtain ⟨j, run, spec, lo, high⟩ := duplicates s x (inc i) (by omega) xs tail
  refine ⟨j, ?_, spec, by omega, high⟩
  have test : ¬ i ≥ s.len := by scalar_tac
  unfold inc at run
  simp [*, window.Cursor.literal, sites.SortedSites.Insts.Bald_elf_relrWindowInput.len,
    sites.SortedSites.addresses, window.Window.literal, window.EvenAddress.literal,
    sites.SortedSites.Insts.CoreOpsIndexIndexUsizeU64.index, window.Window.after_literal,
    window.Window.new, lift]

set_option maxRecDepth 4096 in
private theorem flush (w c m : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64)
    (nz : m.val ≠ 0) (small : m.val < 2^63) :
    ∃ (entry next : Std.U64),
      window.Window.flush (WORD := w) ⟨c, m⟩ = ok (some entry, ⟨next, 0#u64⟩) ∧
      entry.val = 2*m.val+1 ∧ next.val = (c.val + slots w.val * w.val) % 2^64 := by
  let entry := Std.U64.wrapping_shl m 1#u32 ||| 1#u64
  have value : entry.val = 2*m.val+1 := by
    change ((Std.U64.wrapping_shl m 1#u32).bv ||| (1#64)).toNat = _
    rw [BitVec.toNat_or, Std.U64.wrapping_shl_bv_eq]
    change (m.val <<< 1) % 2^64 ||| 1 = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (show 2^1*m.val < 2^64 by omega)]
    exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) m).symm
  simp only [window.Window.flush, pending, dite_eq_right nz, bind_ok, core.option.Try.branch]
  have word : window.Pending.word (WORD := w) ⟨⟨m, nz⟩⟩ = ok entry := by
    have shift : (m <<< 1#i32 : Result Std.U64) = ok (Std.U64.wrapping_shl m 1#u32) := by rfl
    have pureShift : lift (Std.U64.wrapping_shl m (IScalar.hcast .U32 1#i32)) = ok (Std.U64.wrapping_shl m 1#u32) := rfl
    simp [*, window.Pending.word, core.num.nonzero.NonZero.get]
    rfl
  rw [word, bind_ok]
  have size : window.Bitmap.SLOTS w = ok ⟨BitVec.ofNat 64 (slots w.val)⟩ := by
    rcases hw with rfl | rfl <;> unfold window.Bitmap.SLOTS
    · rw [show 4#u64 * 8#u64 = ok 32#u64 by rfl, bind_ok]; rfl
    · rw [show 8#u64 * 8#u64 = ok 64#u64 by rfl, bind_ok]; rfl
  rw [size, bind_ok]
  let count : Std.U64 := ⟨BitVec.ofNat 64 (slots w.val)⟩
  let delta := Std.U64.wrapping_mul count w
  have mul : (count * w : Result Std.U64) = ok delta := by
    rcases hw with rfl | rfl <;> rfl
  have d : delta.val = slots w.val * w.val := by rcases hw with rfl | rfl <;> decide
  refine ⟨entry, Std.U64.wrapping_add c delta, ?_, value, ?_⟩
  · unfold count at mul
    have check : massert ((w = 4#u64) || (w = 8#u64)) = ok () := by
      rcases hw with rfl | rfl <;> rfl
    simp [*, window.EvenAddress.advance, window.Window.new, lift]
    rfl
  · rw [Std.U64.wrapping_add_val_eq, d, UScalar.size_def]
    rfl

private theorem fillRaw (w c : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64)
    (s : Slice Std.U64) (i : Std.Usize) (hi : i.val ≤ s.val.length) :
    ∃ (m : Std.U64) (j : Std.Usize),
      window.Cursor.fill (WORD := w) input ⟨s, i⟩ ⟨c, 0#u64⟩ = ok (⟨s, j⟩, ⟨c, m⟩) ∧
      pairScan (rotateMark w.val c.val) 0 ((s.val.drop i.val).map UScalar.val) =
        (m.val, (s.val.drop j.val).map UScalar.val) ∧ i.val ≤ j.val ∧ j.val ≤ s.val.length := by
  have size : s.val.length < UScalar.size .Usize := by simpa using UScalar.hSize (Slice.len s)
  have room : i.val + (s.val.drop i.val).length = s.val.length := by
    rw [List.length_drop, Nat.add_sub_of_le hi]
  obtain ⟨out, j, run, spec, lo, high⟩ :=
    fillPairs scan w c hw _ s 0#u64 i (readsSuffix s i.val _ rfl) (by omega)
  rw [← List.map_drop, List.drop_drop, Nat.add_sub_of_le lo] at spec
  refine ⟨out, j, ?_, spec, lo, by omega⟩
  unfold window.Cursor.fill
  change (do let (win, next) ← window.Window.fill_from (WORD := w) scan ⟨c, 0#u64⟩ i s
             ok (window.Cursor.mk s next, win)) = _
  simp [run]

private theorem marked {w c x bit : Nat} (hw : w = 4 ∨ w = 8)
    (h : rotateMark w c x = some bit) (m : Nat) (hm : m < 2^63) :
    m ||| bit < 2^63 ∧ m ||| bit ≠ 0 := by
  unfold rotateMark at h
  dsimp only at h
  generalize (BitVec.rotateRight _ _).toNat = k at h
  split at h
  · rename_i ok
    have cap : slots w ≤ 63 := by rcases hw with rfl | rfl <;> decide
    have lt := Nat.lt_of_lt_of_le ok cap
    cases h
    refine ⟨Nat.or_lt_two_pow hm (Nat.pow_lt_pow_of_lt (by decide) lt), ?_⟩
    intro eq
    have := congrArg (fun n : Nat => n.testBit k) eq
    simp only [Nat.testBit_or, Nat.testBit_two_pow] at this
    simp at this
  · contradiction

private theorem progress (w c m : Nat) (hw : w = 4 ∨ w = 8) (xs : List Nat)
    (hm : m < 2^63) :
    let r := pairScan (rotateMark w c) m xs
    r.1 < 2^63 ∧ r.2.length ≤ xs.length ∧
      (r.1 = 0 → m = 0 ∧ r.2 = xs) ∧ (r.2.length = xs.length → r.1 = m) := by
  match xs with
  | [] => simp [pairScan]; exact hm
  | [x] =>
    cases hx : rotateMark w c x with
    | none => simp [pairScan, hx]; exact hm
    | some a =>
      obtain ⟨cap, nz⟩ := marked hw hx m hm
      simp [pairScan, hx, nz]; exact cap
  | x :: y :: ys =>
    cases hx : rotateMark w c x with
    | none => simp [pairScan, hx]; exact hm
    | some a =>
      obtain ⟨cap, nz⟩ := marked hw hx m hm
      cases hy : rotateMark w c y with
      | none => simp [pairScan, hx, hy, nz]; exact cap
      | some b =>
        obtain ⟨small, ne⟩ := marked hw hy _ cap
        obtain ⟨bound, le, zero, _⟩ := progress w c _ hw ys small
        simp only [pairScan, hx, hy, List.length_cons]
        exact ⟨bound, by omega, fun h => absurd (zero h).1 ne, by omega⟩
termination_by xs.length

private abbrev Words := alloc.vec.Vec Std.U64
private theorem push (out : Words) (x : Std.U64) (room : out.val.length < Std.Usize.max) :
    ∃ v, out.push x = ok v ∧ v.val = out.val ++ [x] := by
  have h : out.val.length + 1 ≤ Std.Usize.max := room
  simp [alloc.vec.Vec.push, h]

-- Flatten the two loop heads for induction over consumed sites.
private def resumeAt (w : Std.U64) (s : Slice Std.U64) (i : Std.Usize) (out : Words) :
    Option Std.U64 → Result Words
  | none => encode_words_loop0 w s i out
  | some c => do
    let (s', j, v) ← encode_words_loop0_loop0 (WORD := w) ⟨s, i⟩ out ⟨c, 0#u64⟩
    encode_words_loop0 w s' j v

private theorem atEnd (w : Std.U64) (s : Slice Std.U64) (i : Std.Usize) (v : Words)
    (stop : s.val.drop i.val = []) : resumeAt w s i v none = ok v := by
  have h : s.val.length ≤ i.val := by
    have := congrArg List.length stop
    simp at this
    scalar_tac
  simp only [resumeAt, encode_words_loop0]
  rw [loop.eq_1]
  simp [encode_words_loop0.body, window.Cursor.literal,
    sites.SortedSites.Insts.Bald_elf_relrWindowInput.len, sites.SortedSites.addresses, h]

private theorem outerStep (w : Std.U64) (s : Slice Std.U64) (i j : Std.Usize)
    (out v : Words) (x : Std.U64)
    (lit : window.Cursor.literal w input ⟨s, i⟩ =
      ok (some (x, ⟨Std.U64.wrapping_add x w, 0#u64⟩), ⟨s, j⟩))
    (store : out.push x = ok v) :
    resumeAt w s i out none = resumeAt w s j v (some (Std.U64.wrapping_add x w)) := by
  simp only [resumeAt, encode_words_loop0]
  rw [loop.eq_1]
  simp [encode_words_loop0.body, lit, window.EvenAddress.get, store]
  congr 1
  funext ⟨_, _, _⟩
  simp

private theorem innerStep (w c : Std.U64) (s : Slice Std.U64) (i j : Std.Usize)
    (out : Words) (m : Std.U64)
    (run : window.Cursor.fill (WORD := w) input ⟨s, i⟩ ⟨c, 0#u64⟩ =
      ok (⟨s, j⟩, ⟨c, m⟩))
    (h : m.val = 0) :
    resumeAt w s i out (some c) = resumeAt w s j out none := by
  simp only [resumeAt, encode_words_loop0_loop0]
  rw [loop.eq_1]
  simp [encode_words_loop0_loop0.body, run, window.Window.flush, pending, h]

private theorem bitmapStep (w c : Std.U64) (s : Slice Std.U64) (i j : Std.Usize)
    (out v : Words) (m entry next : Std.U64)
    (run : window.Cursor.fill (WORD := w) input ⟨s, i⟩ ⟨c, 0#u64⟩ =
      ok (⟨s, j⟩, ⟨c, m⟩))
    (fl : window.Window.flush (WORD := w) ⟨c, m⟩ = ok (some entry, ⟨next, 0#u64⟩))
    (store : out.push entry = ok v) :
    resumeAt w s i out (some c) = resumeAt w s j v (some next) := by
  simp only [resumeAt, encode_words_loop0_loop0]
  rw [loop.eq_1]
  simp [encode_words_loop0_loop0.body, run, fl, store]

private abbrev vals (xs : List Std.U64) := xs.map UScalar.val

private theorem simulation (w : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64) (s : Slice Std.U64)
    (even : ∀ x ∈ s.val, x.val % 2 = 0)
    (fuel : Nat) (i : Std.Usize) (cur : Option Std.U64) (out : Words)
    (room : out.val.length ≤ i.val) (hi : i.val ≤ s.val.length)
    (enough : (s.val.drop i.val).length ≤ fuel) :
    ∃ v, resumeAt w s i out cur = ok v ∧
      vals v.val = scanPack w.val (· % 2^64) (rotateMark w.val) fuel
        (cur.map UScalar.val) (vals (s.val.drop i.val)) (vals out.val).reverse := by
  have empty (endOf : s.val.drop i.val = []) : resumeAt w s i out cur = ok out := by
    cases cur with
    | none => exact atEnd w s i out endOf
    | some c =>
      obtain ⟨m, j, run, eq, _, le⟩ := fillRaw w c hw s i hi
      rw [endOf, List.map_nil, pairScan, Prod.mk.injEq] at eq
      rw [innerStep w c s i j out m run eq.1.symm]
      exact atEnd w s j out (by simpa using eq.2.symm)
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
      obtain ⟨j, lit, ds, gt, jle⟩ := literal w s i x xs hw e
        (even x (List.mem_of_mem_drop (i := i.val) (by rw [e]; simp)))
      obtain ⟨a, store, appended⟩ := push out x capacity
      obtain ⟨v, cont, model⟩ := simulation w hw s even fuel j (some (Std.U64.wrapping_add x w)) a
        (by rw [appended, List.length_append, List.length_singleton]; omega) jle (more j gt)
      have direct := (outerStep w s i j out a x lit store).trans cont
      simp only [vals, Option.map_some, ds, appended, List.map_append, List.map_singleton,
        List.reverse_append, List.reverse_singleton, List.singleton_append,
        Std.U64.wrapping_add_val_eq, UScalar.size_def] at model
      cases cur with
      | none => exact ⟨v, direct, by simpa only [vals, List.map_cons, Option.map_none, scanPack] using! model⟩
      | some c =>
        obtain ⟨m, k, run, eq, low, high⟩ := fillRaw w c hw s i hi
        rw [e, List.map_cons] at eq
        obtain ⟨cap, _, zero, same⟩ := progress w.val c.val 0
          (by rcases hw with rfl | rfl <;> decide) (x.val :: vals xs) (by decide)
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
          exact ⟨v, (innerStep w c s i i out m run nz).trans direct, by rw [ite_eq_left nz]; exact model⟩
        · have step : i.val < k.val := by
            by_contra h
            have ki : k = i := UScalar.eq_of_val_eq (by omega)
            subst k
            exact nz (same (by simp [e]))
          rw [eq] at cap
          obtain ⟨entry, next, fl, val, addr⟩ := flush w c m hw nz cap
          obtain ⟨b, put, added⟩ := push out entry capacity
          obtain ⟨u, rest, spec⟩ := simulation w hw s even fuel k (some next) b
            (by rw [added, List.length_append, List.length_singleton]; omega) high (more k step)
          refine ⟨u, (bitmapStep w c s i k out b m entry next run fl put).trans rest, ?_⟩
          rw [ite_eq_right nz]
          simpa only [vals, Option.map_some, addr, added, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append, val] using spec
termination_by fuel
decreasing_by all_goals simp_all only [Nat.lt_add_one]

def wordBytes : WordSize → Std.U64
  | .Four => 4#u64
  | .Eight => 8#u64

private theorem sortedWords (w : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64) (s : Slice Std.U64)
    (even : ∀ x ∈ s.val, x.val % 2 = 0)
    (sorted : s.val.Pairwise (fun a b => a.val ≤ b.val)) :
    ∃ v, encode_words w s = ok v ∧
      v.val.map UScalar.val = Relr.encode w.val (canonical (s.val.map UScalar.val)) := by
  obtain ⟨v, run, model⟩ := simulation w hw s even s.val.length 0#usize none
    (alloc.vec.Vec.new Std.U64) (by simp) (by simp) (by simp)
  have eq := machineEncode_eq w.val (by rcases hw with rfl | rfl <;> decide)
    (s.val.map UScalar.val) (List.pairwise_map.mpr sorted) (by
      intro x hx
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      exact UScalar.hmax a)
  refine ⟨v, ?_, ?_⟩
  · simpa [encode_words, window.Cursor.new, resumeAt] using run
  · rw [← eq]
    simpa only [vals, List.length_map, List.drop_zero, machineEncode, Option.map_none,
      show (0#usize).val = 0 by simp] using! model

/-- The public Rust encoder sorts the caller's slice, skips duplicates and
returns the canonical RELR stream for every input of even addresses. -/
theorem encodeSites (size : WordSize) (s : Slice Std.U64)
    (even : ∀ x ∈ s.val, x.val % 2 = 0) :
    bald_elf_relr.encode s size ⦃ words sorted =>
      sorted.val.Perm s.val ∧ sorted.val.Pairwise (fun x y => x.val ≤ y.val) ∧
      words.val.map UScalar.val =
        Relr.encode (wordBytes size).val (canonical (s.val.map UScalar.val)) ⦄ := by
  cases size <;> unfold bald_elf_relr.encode <;> apply WP.spec_bind (sort s)
  all_goals
    rintro ⟨ss, sorted⟩ ⟨eq, perm, order⟩
    change ss = sorted at eq
    subst ss
    have canon := canonical_ext (xs := sorted.val.map UScalar.val) (ys := s.val.map UScalar.val)
      (fun _ => (perm.map UScalar.val).mem_iff)
    have ev : ∀ x ∈ sorted.val, x.val % 2 = 0 := fun x h => even x (perm.mem_iff.mp h)
    have aux (w : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64) :=
      sortedWords w hw sorted ev order
    first
    | change WP.spec (do let v ← encode_words 4#u64 sorted; ok (v, sorted)) _
      obtain ⟨v, run, model⟩ := aux 4#u64 (.inl rfl)
      rw [run, bind_ok, WP.spec_ok]
    | change WP.spec (do let v ← encode_words 8#u64 sorted; ok (v, sorted)) _
      obtain ⟨v, run, model⟩ := aux 8#u64 (.inr rfl)
      rw [run, bind_ok, WP.spec_ok]
    exact ⟨perm, order, model.trans (by rw [canon]; rfl)⟩

private theorem badLiteral (w : Std.U64) (s : Slice Std.U64) (i : Std.Usize)
    (x : Std.U64) (xs : List Std.U64) (out : Words)
    (h : s.val.drop i.val = x :: xs) (odd : x.val % 2 ≠ 0) :
    resumeAt w s i out none = fail .panic := by
  have lt : i.val < s.val.length := by
    have := congrArg List.length h
    simp at this
    omega
  have idx : s.index_usize i = ok x := by
    have hget : s.val[i.val]? = some x := by rw [← List.head?_drop, h]; rfl
    simp [Slice.index_usize, hget]
  have parity : x &&& 1#u64 ≠ 0#u64 := by
    intro eq
    have v := congrArg UScalar.val eq
    change (x.bv &&& (1#64)).toNat = 0 at v
    rw [BitVec.toNat_and] at v
    change x.val &&& 1 = 0 at v
    apply odd
    simpa using (Nat.and_two_pow_sub_one_eq_mod x.val 1).symm.trans v
  have bad : window.EvenAddress.literal x = fail .panic := by
    simp [window.EvenAddress.literal, lift, parity]
    simp only [core.fmt.rt.Argument.new_lower_hex, core.fmt.Arguments.new]
    change (do
      let _ ← (ok () : Result Unit)
      let _ ← (ok () : Result Unit)
      fail .panic : Result Std.U64) = _
    simp
  simp only [resumeAt, encode_words_loop0]
  rw [loop.eq_1]
  simp [encode_words_loop0.body, Nat.not_le_of_lt lt, window.Cursor.literal,
    sites.SortedSites.Insts.Bald_elf_relrWindowInput.len, sites.SortedSites.addresses,
    window.Window.literal, sites.SortedSites.Insts.CoreOpsIndexIndexUsizeU64.index, idx, bad]

private theorem reject (w : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64) (s : Slice Std.U64)
    (fuel : Nat) (i : Std.Usize) (cur : Option Std.U64) (out : Words)
    (room : out.val.length ≤ i.val) (hi : i.val ≤ s.val.length)
    (enough : (s.val.drop i.val).length ≤ fuel)
    (even : ∀ c ∈ cur, c.val % 2 = 0)
    (odd : ¬ EvenSites (vals (s.val.drop i.val))) :
    resumeAt w s i out cur = fail .panic := by
  cases e : s.val.drop i.val with
  | nil => simp [e, EvenSites, vals] at odd
  | cons x xs =>
    have lt : i.val < s.val.length := by
      have := congrArg List.length e
      simp at this
      omega
    have cap := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt room lt) s.property
    have more (j : Std.Usize) (hj : i.val < j.val) : (s.val.drop j.val).length ≤ fuel - 1 := by
      simp only [List.length_drop] at enough ⊢
      omega
    have nonzero : 0 < fuel := by rw [e] at enough; simp at enough; omega
    have direct : resumeAt w s i out none = fail .panic := by
      by_cases ok : x.val % 2 = 0
      · obtain ⟨j, lit, ds, gt, jle⟩ := literal w s i x xs hw e ok
        obtain ⟨a, store, appended⟩ := push out x cap
        rw [outerStep w s i j out a x lit store]
        apply reject w hw s (fuel - 1) j _ a
          (by rw [appended, List.length_append, List.length_singleton]; omega) jle (more j gt)
        · intro y hy
          have ey := Option.mem_some_iff.mp hy
          subst y
          rw [Std.U64.wrapping_add_val_eq, UScalar.size_def]
          rcases hw with rfl | rfl <;> simp <;> omega
        · unfold vals
          rw [ds]
          intro good
          apply odd
          rw [e]
          exact (evenCons _ _).mpr ⟨ok, evenSkip ok _ good⟩
      · exact badLiteral w s i x xs out e ok
    cases cur with
    | none => exact direct
    | some c =>
      obtain ⟨m, k, run, eq, low, high⟩ := fillRaw w c hw s i hi
      have width : w.val = 4 ∨ w.val = 8 := by rcases hw with rfl | rfl <;> decide
      obtain ⟨small, _, zero, same⟩ := progress w.val c.val 0 width (vals (s.val.drop i.val)) (by decide)
      unfold vals at small zero same
      rw [eq] at zero same small
      by_cases nz : m.val = 0
      · have lengths := congrArg List.length (zero nz).2
        simp only [List.length_map, List.length_drop] at lengths
        have ki : k = i := UScalar.eq_of_val_eq (by omega)
        subst k
        exact (innerStep w c s i i out m run nz).trans direct
      · have gt : i.val < k.val := by
          by_contra h
          have ki : k = i := UScalar.eq_of_val_eq (by omega)
          subst k
          exact nz (same rfl)
        obtain ⟨entry, next, fl, _, addr⟩ := flush w c m hw nz small
        obtain ⟨b, put, added⟩ := push out entry cap
        rw [bitmapStep w c s i k out b m entry next run fl put]
        have ce := even c (by simp)
        apply reject w hw s (fuel - 1) k _ b
          (by rw [added, List.length_append, List.length_singleton]; omega) high (more k gt)
        · intro y hy
          have ey := Option.mem_some_iff.mp hy
          subst y
          rw [addr]
          rcases width with h | h <;> simp [h, slots] <;> omega
        · intro good
          apply odd
          apply evenPair w.val width c.val 0 _ ce
          · intro y hy
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
            exact UScalar.hmax a
          · unfold vals; rw [eq]; exact good
termination_by fuel
decreasing_by all_goals omega

/-- An odd input cannot disappear into a bitmap or a duplicate run. -/
theorem rejectOdd (size : WordSize) (s : Slice Std.U64)
    (odd : ¬ ∀ x ∈ s.val, x.val % 2 = 0) : bald_elf_relr.encode s size = fail .panic := by
  obtain ⟨⟨_, sorted⟩, _, perm, order⟩ := WP.spec_exists (sort s)
  have sortedRun := core.slice.Slice.sort_unstable_u64.unique s sorted perm order
  have bad : ¬ EvenSites (vals sorted.val) := by
    intro ok
    exact odd fun x hx => ok x.val (List.mem_map.mpr ⟨x, perm.mem_iff.mpr hx, rfl⟩)
  have run (w : Std.U64) (hw : w = 4#u64 ∨ w = 8#u64) : encode_words w sorted = fail .panic := by
    have h := reject w hw sorted sorted.val.length 0#usize none (alloc.vec.Vec.new Std.U64)
      (by simp) (by simp) (by simp) (by simp) (by simpa using bad)
    simpa [encode_words, window.Cursor.new, resumeAt] using h
  cases size <;> simp [bald_elf_relr.encode, sites.SortedSites.sort, sortedRun,
    run 4#u64 (.inl rfl), run 8#u64 (.inr rfl)]

#print axioms encodeSites
#print axioms rejectOdd
end Relr.Extracted
