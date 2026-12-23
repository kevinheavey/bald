import LoaderRecord

/-! The directory of loader sites: which bytes are one, and what a lookup finds. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_incr_loader
set_option linter.unusedSimpArgs false

namespace Loader

/-- The order of the rows: by section, then by the relocation's place in it. -/
def pair (s : Site) : Std.U32 × Std.U32 := (s.section, s.ordinal)
def rank (p : Std.U32 × Std.U32) : Nat := p.1.val * 2 ^ 32 + p.2.val

/-- The eight bytes at the address, and the 24 of the relocation, end below 2^64. -/
def Sound (s : Site) : Prop := s.address.val + 8 < 2 ^ 64 ∧ ∀ o ∈ s.row, o.val + 24 < 2 ^ 64

instance (s : Site) : Decidable (Sound s) := by unfold Sound; infer_instance

theorem Sound.plain {s : Site} (h : Sound s) : Plain s := by
  intro e
  have := h.2 _ e
  have top : (core.num.U64.MAX : Std.U64).val = 2 ^ 64 - 1 := by decide +kernel
  omega

theorem rank_inj {p q : Std.U32 × Std.U32} (h : rank p = rank q) : p = q := by
  have a := p.2.hBounds
  have b := q.2.hBounds
  simp only [rank] at h
  exact Prod.ext (UScalar.eq_of_val_eq (by scalar_tac)) (UScalar.eq_of_val_eq (by scalar_tac))

private theorem above (a k : Std.U64) (n : Nat) (is : k.val = n) :
    ∃ o, Std.U64.checked_add a k = o ∧ (o = none ↔ ¬ a.val + n < 2 ^ 64) := by
  refine ⟨_, rfl, ?_⟩
  have h := U64.checked_add_bv_spec a k
  cases e : Std.U64.checked_add a k with
  | none => rw [e] at h; simp only [true_iff]; scalar_tac
  | some z => rw [e] at h; simp only [reduceCtorEq, false_iff]; scalar_tac

theorem checked_exact (s : Site) : LoaderSiteU64.checked s = ok (if Sound s then some ⟨s.address, s.row⟩ else none) := by
  obtain ⟨o, run, no⟩ := above s.address 8#u64 8 rfl
  unfold LoaderSiteU64.checked
  simp only [lift, bind_ok, bind_tc_ok, run]
  cases o with
  | none =>
    have : ¬ Sound s := fun h => no.mp rfl h.1
    simp [core.option.Try.branch, core.option.FromResidual.from_residual, this]
  | some z =>
    have low : s.address.val + 8 < 2 ^ 64 := by
      by_contra c; exact absurd (no.mpr c) (by simp)
    cases r : s.row with
    | none =>
      have : Sound s := ⟨low, by simp [r]⟩
      simp [core.option.Try.branch, this]
    | some k =>
      obtain ⟨o', run', no'⟩ := above k 24#u64 24 rfl
      simp only [core.option.Try.branch, bind_ok, bind_tc_ok, run']
      cases o' with
      | none =>
        have : ¬ Sound s := fun h => no'.mp rfl (h.2 k r)
        simp [core.option.FromResidual.from_residual, this]
      | some z' =>
        have : Sound s := ⟨low, fun q m => by rw [r] at m; cases m; by_contra c; exact absurd (no'.mpr c) (by simp)⟩
        simp [this]

private theorem part (x y : Std.U32) : core.cmp.impls.PartialOrdU32.partial_cmp x y = some (compare x.val y.val) := rfl

theorem rank_lt (p q : Std.U32 × Std.U32) :
    rank p < rank q ↔ p.1.val < q.1.val ∨ p.1.val = q.1.val ∧ p.2.val < q.2.val := by
  have a := p.2.hBounds
  have b := q.2.hBounds
  simp only [rank]
  scalar_tac

theorem at_least (p q : Std.U32 × Std.U32) :
    core.tuple.PartialOrdPair.ge core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 p q = ok (decide (rank q ≤ rank p)) := by
  have low : rank q ≤ rank p ↔ ¬ (p.1.val < q.1.val ∨ p.1.val = q.1.val ∧ p.2.val < q.2.val) := by
    rw [← rank_lt]; omega
  simp only [low, core.tuple.PartialOrdPair.ge, liftFun2, lift, part, bind_ok, bind_tc_ok, core.cmp.impls.PartialOrdU32.ge]
  rcases Nat.lt_trichotomy p.1.val q.1.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h, h]
  · simp [Nat.compare_eq_eq.mpr h, h]
  · simp [Nat.compare_eq_gt.mpr h, show ¬ p.1.val < q.1.val by omega, show ¬ p.1.val = q.1.val by omega]

theorem follow_exact (prev : Option (Std.U32 × Std.U32)) (r : Row) (s : Site) (plain : Plain s) (h : r.val = layout s) :
    View.follow prev r = ok (if Sound s ∧ ∀ p ∈ prev, rank p < rank (pair s) then some (pair s) else none) := by
  obtain ⟨q, is, test⟩ : ∃ q : Bool, (q = true ↔ ∀ p ∈ prev, rank p < rank (pair s)) ∧
      core.option.Option.is_some_and View.follow.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32Bool prev
        (s.section, s.ordinal) = ok (!q) := by
    cases prev with
    | none => exact ⟨true, by simp, by simp [core.option.Option.is_some_and]⟩
    | some p =>
      refine ⟨decide (rank p < rank (pair s)), by simp, ?_⟩
      simp [core.option.Option.is_some_and,
        View.follow.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32Bool.call_once, at_least, pair]
      by_cases c : rank p < rank (s.section, s.ordinal)
      · simp [c, Nat.not_le.mpr c]
      · simp [c, Nat.not_lt.mp c]
  unfold View.follow
  simp only [site_exact r s plain h, bind_ok, bind_tc_ok, test, checked_exact, ← is]
  by_cases b : Sound s <;> cases q <;>
    simp [b, core.option.Try.branch, core.option.FromResidual.from_residual, pair]

/-- Every row is sound and above the ones before it. -/
def Good (sites : List Site) : Prop := (∀ s ∈ sites, Sound s) ∧ sites.Pairwise fun a b => rank (pair a) < rank (pair b)

def chain : Option (Std.U32 × Std.U32) → List Site → Prop
  | _, [] => True
  | prev, s :: ss => (Sound s ∧ ∀ p ∈ prev, rank p < rank (pair s)) ∧ chain (some (pair s)) ss

theorem chain_good (prev : Option (Std.U32 × Std.U32)) (sites : List Site) :
    chain prev sites ↔ Good sites ∧ ∀ p ∈ prev, ∀ s ∈ sites, rank p < rank (pair s) := by
  induction sites generalizing prev with
  | nil => simp [chain, Good]
  | cons s ss ih =>
    simp only [chain, ih, Good, List.pairwise_cons, List.mem_cons, forall_eq_or_imp, Option.mem_some_iff, forall_eq']
    constructor
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩, e⟩
      exact ⟨⟨⟨a, c⟩, e, d⟩, fun p m => ⟨b p m, fun t n => Nat.lt_trans (b p m) (e t n)⟩⟩
    · rintro ⟨⟨⟨a, c⟩, e, d⟩, f⟩
      exact ⟨⟨a, fun p m => (f p m).1⟩, ⟨c, d⟩, e⟩

theorem ordered_run (rows : Slice Row) (i : Nat) (prev : Option (Std.U32 × Std.U32)) (sites : List Site)
    (plain : ∀ s ∈ sites, Plain s) (h : (rows.val.drop i).map (·.val) = sites.map layout) :
    ∃ b, View.ordered_loop ⟨rows, i⟩ prev = ok b ∧ (b = true ↔ chain prev sites) := by
  induction sites generalizing i prev with
  | nil =>
    have over : ¬ i < rows.len := by
      have := congrArg List.length h
      simp at this ⊢; omega
    refine ⟨true, ?_, by simp [chain]⟩
    have body : View.ordered_loop.body ⟨rows, i⟩ prev = ok (.done true) := by
      simp only [View.ordered_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, bind_tc_ok]
      rw [dite_eq_right over]
      simp only [bind_ok, bind_tc_ok, uncurry]
    rw [View.ordered_loop, loop.eq_1]
    simp only [body, bind_ok, bind_tc_ok]
  | cons s ss ih =>
    have inside : i < rows.val.length := by
      have := congrArg List.length h
      simp at this; omega
    have over : i < rows.len := by simpa using inside
    rw [List.drop_eq_getElem_cons inside, List.map_cons, List.map_cons, List.cons.injEq] at h
    have step := follow_exact prev rows.val[i] s (plain s (by simp)) h.1
    have body : View.ordered_loop.body ⟨rows, i⟩ prev = ok (if Sound s ∧ ∀ p ∈ prev, rank p < rank (pair s)
        then .cont (⟨rows, i + 1⟩, some (pair s)) else .done false) := by
      simp only [View.ordered_loop.body, core.slice.iter.IteratorSliceIter.next, bind_ok, bind_tc_ok]
      rw [dite_eq_left over]
      simp only [bind_ok, bind_tc_ok, uncurry]
      refine (congrArg (fun m => m >>= _) step).trans ?_
      by_cases c : Sound s ∧ ∀ p ∈ prev, rank p < rank (pair s)
      · rw [ite_eq_left c, ite_eq_left c]; simp [core.option.Option.is_none]
      · rw [ite_eq_right c, ite_eq_right c]; simp [core.option.Option.is_none]
    by_cases c : Sound s ∧ ∀ p ∈ prev, rank p < rank (pair s)
    · obtain ⟨b, run, is⟩ := ih (i + 1) (some (pair s)) (fun t m => plain t (by simp [m])) h.2
      refine ⟨b, ?_, is.trans (by rw [chain, and_iff_right c])⟩
      rw [← run, View.ordered_loop, loop.eq_1]
      simp only [body, ite_eq_left c, bind_ok, bind_tc_ok]
      rfl
    · refine ⟨false, ?_, by simp only [chain, c, false_and, Bool.false_eq_true]⟩
      rw [View.ordered_loop, loop.eq_1]
      simp only [body, ite_eq_right c, bind_ok, bind_tc_ok]

theorem ordered_exact (rows : Slice Row) (sites : List Site) (plain : ∀ s ∈ sites, Plain s)
    (h : rows.val.map (·.val) = sites.map layout) : ∃ b, View.ordered rows = ok b ∧ (b = true ↔ Good sites) := by
  obtain ⟨b, run, is⟩ := ordered_run rows 0 none sites plain h
  refine ⟨b, ?_, is.trans ((chain_good none sites).trans (by simp))⟩
  rw [← run]
  simp only [View.ordered, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, core.slice.Slice.iter,
    lift, bind_ok, bind_tc_ok]

/-- The bytes of a directory: a magic number, the number of rows, and the rows. -/
def Image (bytes : Bytes) (sites : List Site) : Prop :=
  ∃ n : Std.U64, n.val = sites.length ∧ bytes = MAGIC.val ++ (b64 n ++ sites.flatMap layout)

theorem layout_inj {s t : Site} (a : Plain s) (b : Plain t) (h : layout s = layout t) : s = t := by
  let r : Row := .from (layout s) (by simp [layout_length])
  have x := site_exact r s a (by simp [r])
  have y := site_exact r t b (by simp [r, h])
  simpa using x.symm.trans y

theorem rows_length (sites : List Site) : (sites.flatMap layout).length = 24 * sites.length := by
  induction sites with
  | nil => rfl
  | cons s ss ih => simp [layout_length, ih]; omega

theorem rows_inj {xs ys : List Site} (a : ∀ s ∈ xs, Plain s) (b : ∀ s ∈ ys, Plain s) (h : xs.flatMap layout = ys.flatMap layout) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    have := congrArg List.length h
    rw [rows_length, rows_length] at this
    simp at this
    simpa using this
  | cons x xs ih =>
    cases ys with
    | nil =>
      have := congrArg List.length h
      rw [rows_length, rows_length] at this
      simp at this
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      obtain ⟨head, rest⟩ := List.append_inj h (by rw [layout_length, layout_length])
      rw [layout_inj (a x (by simp)) (b y (by simp)) head,
        ih (fun s m => a s (by simp [m])) (fun s m => b s (by simp [m])) rest]

/-- Any whole number of rows is the rows of some sites. -/
theorem rows_sites (n : Nat) (l : Bytes) (h : l.length = 24 * n) :
    ∃ sites : List Site, sites.length = n ∧ (∀ s ∈ sites, Plain s) ∧ l = sites.flatMap layout := by
  induction n generalizing l with
  | zero => exact ⟨[], rfl, by simp, by simpa using h⟩
  | succ n ih =>
    obtain ⟨s, plain, is⟩ := row_site (l.take 24) (by rw [List.length_take]; omega)
    obtain ⟨ss, len, all, rest⟩ := ih (l.drop 24) (by rw [List.length_drop]; omega)
    refine ⟨s :: ss, by simp [len], by simpa [plain] using all, ?_⟩
    rw [List.flatMap_cons, is, ← rest, List.take_append_drop]

theorem chunks (s : Slice Std.U8) (sites : List Site) (h : s.val = sites.flatMap layout) :
    ∃ rows : Slice Row, core.slice.Slice.as_chunks 24#usize s = ok (rows, .from [] (by simp)) ∧
      rows.val.map (·.val) = sites.map layout := by
  let l : List Row := sites.map fun s => .from (layout s) (by simp [layout_length])
  have maps : l.map (·.val) = sites.map layout := by simp [l, Function.comp_def]
  have small : l.length ≤ Std.Usize.max := by
    have := s.property
    rw [h, rows_length] at this
    simp only [l, List.length_map]; omega
  refine ⟨.from l small, core.slice.Slice.as_chunks.exact _ _ _ (by decide) ?_, by simpa using maps⟩
  rw [Slice.from_val, h, List.flatMap_def, List.flatMap_def, maps]

/-- What a prefix and a suffix of a slice are, when they are asked for. -/
theorem front (s : Slice Std.U8) (k : Std.Usize) : ∃ o : Option (Slice Std.U8),
    core.slice.index.SliceIndexRangeToUsizeSlice.get {«end» := k} s = ok o ∧
      (o = none → s.val.length < k.val) ∧ ∀ t ∈ o, k.val ≤ s.val.length ∧ t.val = s.val.take k.val := by
  simp only [core.slice.index.SliceIndexRangeToUsizeSlice.get]
  by_cases h : k.val ≤ s.length
  · rw [ite_eq_left h]
    exact ⟨_, rfl, by simp, fun t m => by cases m; exact ⟨h, by simp [List.slice]⟩⟩
  · rw [ite_eq_right h]
    exact ⟨_, rfl, fun _ => Nat.lt_of_not_le h, by simp⟩

theorem back (s : Slice Std.U8) (k : Std.Usize) : ∃ o : Option (Slice Std.U8),
    core.slice.index.SliceIndexRangeFromUsizeSlice.get {start := k} s = ok o ∧
      (o = none → s.val.length < k.val) ∧ ∀ t ∈ o, k.val ≤ s.val.length ∧ t.val = s.val.drop k.val := by
  simp only [core.slice.index.SliceIndexRangeFromUsizeSlice.get]
  by_cases h : k.val ≤ s.length
  · rw [ite_eq_left h]
    exact ⟨_, rfl, by simp, fun t m => by cases m; exact ⟨h, by simp [Slice.drop]⟩⟩
  · rw [ite_eq_right h]
    exact ⟨_, rfl, fun _ => Nat.lt_of_not_le h, by simp⟩

theorem middle (s : Slice Std.U8) (j k : Std.Usize) (order : j.val ≤ k.val) : ∃ o : Option (Slice Std.U8),
    core.slice.index.SliceIndexRangeUsizeSlice.get {start := j, «end» := k} s = ok o ∧
      (o = none → s.val.length < k.val) ∧ ∀ t ∈ o, k.val ≤ s.val.length ∧ t.val = (s.val.drop j.val).take (k.val - j.val) := by
  by_cases h : k.val ≤ s.val.length
  · obtain ⟨t, -, run, is⟩ := cut s j k order h
    exact ⟨_, run, by simp, fun u m => by cases m; exact ⟨h, is⟩⟩
  · refine ⟨none, ?_, fun _ => Nat.lt_of_not_le h, by simp⟩
    have : ¬ (j ≤ k ∧ k.val ≤ s.length) := fun c => h c.2
    simp only [core.slice.index.SliceIndexRangeUsizeSlice.get, this, ite_false]

private theorem same_bytes {a b : List Std.U8} : a.map UScalar.val = b.map UScalar.val ↔ a = b :=
  (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

theorem magic_ne (s : Slice Std.U8) (h : s.val.length = 8) :
    core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s MAGIC = ok (decide (s.val ≠ MAGIC.val)) := by
  have len : s.val.length = MAGIC.val.length := by rw [h]; exact MAGIC.property.symm
  have eq := core.slice.cmp.PartialEqSlice.eq_u8 s MAGIC.to_slice
  rw [core.slice.cmp.PartialEqSlice.eq, ite_eq_left (by simpa [Slice.length] using len)] at eq
  have eq : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s MAGIC = ok (decide (s.val = MAGIC.val)) := by
    rw [core.array.equality.SliceArray.eq, ite_eq_left len]
    rw [Array.val_to_slice, beq_eq_decide, decide_eq_decide.mpr same_bytes] at eq
    refine Eq.trans ?_ eq
    congr 1
    funext x
    simp [liftFun2, core.cmp.impls.PartialEqU8.ne, core.cmp.impls.PartialEqU8.eq, bne]
    exact UScalar.eq_equiv _ _
  simp only [core.array.equality.SliceArray.ne, eq, bind_ok, bind_tc_ok, decide_not]

/-- The parts of a directory. -/
theorem Image.parts {l : Bytes} {sites : List Site} (h : Image l sites) : ∃ n : Std.U64, n.val = sites.length ∧
    l.length = 16 + 24 * sites.length ∧ l.take 8 = MAGIC.val ∧ (l.drop 8).take 8 = b64 n ∧ l.drop 16 = sites.flatMap layout := by
  obtain ⟨n, is, rfl⟩ := h
  have eight : MAGIC.val.length = 8 := MAGIC.property
  refine ⟨n, is, by simp only [List.length_append, eight, l64, rows_length]; omega, List.take_left' eight, ?_, ?_⟩
  · rw [List.drop_left' eight]; exact List.take_left' (l64 n)
  · rw [← List.append_assoc]; exact List.drop_left' (by rw [List.length_append, eight, l64])

/-- The parser takes exactly the directories of sound sites in order, and keeps their rows. -/
theorem parse_exact (s : Slice Std.U8) : ∃ o, View.parse s = ok o ∧
    (o = none → ∀ sites, Good sites → ¬ Image s.val sites) ∧
    ∀ v ∈ o, ∃ sites, Good sites ∧ Image s.val sites ∧ v.bytes.val = sites.flatMap layout := by
  have cap := s.property
  unfold View.parse
  simp only [core.slice.Slice.get, core.cmp.impls.PartialEqShared.ne]
  obtain ⟨o1, r1, n1, y1⟩ := front s 8#usize
  cases o1 with
  | none =>
    refine ⟨none, by simp only [r1, bind_ok, bind_tc_ok, core.option.Try.branch, core.option.FromResidual.from_residual], ?_, by simp⟩
    intro _ sites _ im
    obtain ⟨_, _, len, _⟩ := im.parts
    have := n1 rfl; change _ < 8 at this; omega
  | some t1 =>
  obtain ⟨room1, is1⟩ := y1 t1 rfl
  change 8 ≤ _ at room1
  change t1.val = s.val.take 8 at is1
  have m := magic_ne t1 (by rw [is1, List.length_take]; omega)
  simp only [r1, bind_ok, bind_tc_ok, core.option.Try.branch, core.option.FromResidual.from_residual, m]
  by_cases mg : t1.val = MAGIC.val
  case neg =>
    refine ⟨none, by simp [mg], ?_, by simp⟩
    intro _ sites _ im
    obtain ⟨_, _, _, is, _⟩ := im.parts
    exact mg (is1.trans is)
  simp only [mg, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
  obtain ⟨o2, r2, n2, y2⟩ := middle s 8#usize 16#usize (by decide)
  cases o2 with
  | none =>
    refine ⟨none, by simp only [r2, bind_ok, bind_tc_ok], ?_, by simp⟩
    intro _ sites _ im
    obtain ⟨_, _, len, _⟩ := im.parts
    have := n2 rfl; change _ < 16 at this; omega
  | some t2 =>
  obtain ⟨room2, is2⟩ := y2 t2 rfl
  change 16 ≤ _ at room2
  change t2.val = (s.val.drop 8).take 8 at is2
  obtain ⟨n, isn⟩ := back64 t2.val (by rw [is2, List.length_take, List.length_drop]; omega)
  obtain ⟨o4, r4, n4, y4⟩ := back s 16#usize
  cases o4 with
  | none => have := n4 rfl; change _ < 16 at this; omega
  | some t3 =>
  obtain ⟨-, is3⟩ := y4 t3 rfl
  change t3.val = s.val.drop 16 at is3
  have len3 : t3.val.length = s.val.length - 16 := by rw [is3, List.length_drop]
  have known : ∀ sites, Image s.val sites → n.val = sites.length ∧ t3.val = sites.flatMap layout ∧
      s.val.length = 16 + 24 * sites.length := by
    intro sites im
    obtain ⟨k, isk, len, _, f, g⟩ := im.parts
    have : n = k := by
      apply UScalar.eq_of_val_eq
      have := congrArg Stub.unsigned (isn.trans (is2.trans f))
      rwa [b64, b64, LeFields.value64, LeFields.value64] at this
    exact ⟨this ▸ isk, is3.trans g, len⟩
  obtain ⟨q, rq, fits, big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  simp only [r2, r4, bind_ok, bind_tc_ok, number_exact t2 n isn.symm, rq]
  by_cases low : n.val ≤ Std.Usize.max
  case neg =>
    rw [big (by omega)]
    refine ⟨none, by simp only [core.result.Result.ok, bind_ok, bind_tc_ok], ?_, by simp⟩
    intro _ sites _ im
    obtain ⟨a, _, c⟩ := known sites im
    omega
  obtain ⟨c, rfl, isc⟩ := fits low
  simp only [core.result.Result.ok, bind_ok, bind_tc_ok, lift]
  have mul := Std.Usize.checked_mul_bv_spec c 24#usize
  cases rm : Std.Usize.checked_mul c 24#usize with
  | none =>
    rw [rm] at mul
    have mul : Std.Usize.max < c.val * 24 := mul
    refine ⟨none, by simp only [bind_ok, bind_tc_ok], ?_, by simp⟩
    intro _ sites _ im
    obtain ⟨a, _, d⟩ := known sites im
    omega
  | some z =>
  rw [rm] at mul
  have isz : z.val = c.val * 24 := mul.2.1
  have lz : (Slice.len t3).val = t3.val.length := by simp
  by_cases same : Slice.len t3 = z
  case neg =>
    have differ : (Slice.len t3 != z) = true := bne_iff_ne.mpr same
    refine ⟨none, by simp only [bind_ok, bind_tc_ok, differ, ite_true], ?_, by simp⟩
    intro _ sites _ im
    obtain ⟨a, _, d⟩ := known sites im
    exact same (UScalar.eq_of_val_eq (by rw [lz, len3, d, isz, isc, a]; omega))
  have whole : t3.val.length = 24 * n.val := by rw [← lz, same]; omega
  obtain ⟨sites, count, plain, rows⟩ := rows_sites n.val t3.val whole
  obtain ⟨rs, chunk, maps⟩ := chunks t3 sites rows
  obtain ⟨b, run, good⟩ := ordered_exact rs sites plain maps
  have image : Image s.val sites := by
    refine ⟨n, count.symm, ?_⟩
    rw [← rows, isn, is3, ← mg, is1, is2]
    have e := List.take_append_drop 8 (s.val.drop 8)
    rw [List.drop_drop] at e
    rw [e, List.take_append_drop]
  simp only [same, bne_self_eq_false, Bool.false_eq_true, ite_false, chunk, bind_ok, bind_tc_ok, uncurry, run,
    core.bool.Bool.then_some]
  cases b with
  | false =>
    refine ⟨none, by simp, ?_, by simp⟩
    intro _ sites' good' im
    have : sites = sites' := rows_inj plain (fun t m => (good'.1 t m).plain) (rows.symm.trans (known sites' im).2.1)
    exact absurd (good.mpr (this ▸ good')) (by simp)
  | true => exact ⟨some ⟨t3⟩, by simp, by simp, fun v m => by cases m; exact ⟨sites, good.mp rfl, image, rows⟩⟩

theorem images_agree {l : Bytes} {xs ys : List Site} (a : Good xs) (b : Good ys) (h : Image l xs) (g : Image l ys) : xs = ys := by
  obtain ⟨_, _, _, _, _, x⟩ := h.parts
  obtain ⟨_, _, _, _, _, y⟩ := g.parts
  exact rows_inj (fun t m => (a.1 t m).plain) (fun t m => (b.1 t m).plain) (x.symm.trans y)

theorem parse_image (s : Slice Std.U8) (sites : List Site) (good : Good sites) (h : Image s.val sites) :
    ∃ v, View.parse s = ok (some v) ∧ v.bytes.val = sites.flatMap layout := by
  obtain ⟨o, run, no, yes⟩ := parse_exact s
  cases o with
  | none => exact absurd h (no rfl sites good)
  | some v =>
    obtain ⟨t, a, b, c⟩ := yes v rfl
    exact ⟨v, run, by rw [c, images_agree a good b h]⟩

/-- How many of an ascending list are below a bound. -/
theorem below (l : List Nat) (up : l.Pairwise (· < ·)) (k : Nat) :
    ∃ n ≤ l.length, ∀ i (h : i < l.length), l[i] < k ↔ i < n := by
  induction l with
  | nil => exact ⟨0, by simp, by simp⟩
  | cons x xs ih =>
    rw [List.pairwise_cons] at up
    obtain ⟨n, le, is⟩ := ih up.2
    by_cases c : x < k
    · refine ⟨n + 1, by simpa using le, fun i h => ?_⟩
      cases i with
      | zero => simpa using c
      | succ i => simpa using is i (by simpa using h)
    · refine ⟨0, by simp, fun i h => ?_⟩
      cases i with
      | zero => simpa using c
      | succ i =>
        have := up.1 _ (List.getElem_mem (l := xs) (n := i) (by simpa using h))
        simp only [List.getElem_cons_succ, Nat.not_lt_zero, iff_false]
        omega

theorem pair_cmp (p q : Std.U32 × Std.U32) :
    core.tuple.OrdPair.cmp core.cmp.OrdU32 core.cmp.OrdU32 p q = ok (compare (rank p) (rank q)) := by
  have part (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
  have up := rank_lt p q
  have down := rank_lt q p
  simp only [core.tuple.OrdPair.cmp, liftFun2, part, bind_ok, bind_tc_ok]
  rcases Nat.lt_trichotomy p.1.val q.1.val with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, Nat.compare_eq_lt.mpr (up.mpr (.inl h))]
  · rw [Nat.compare_eq_eq.mpr h]
    rcases Nat.lt_trichotomy p.2.val q.2.val with k | k | k
    · rw [Nat.compare_eq_lt.mpr k, Nat.compare_eq_lt.mpr (up.mpr (.inr ⟨h, k⟩))]
    · rw [Nat.compare_eq_eq.mpr k, Nat.compare_eq_eq.mpr (by simp only [rank, h, k])]
    · rw [Nat.compare_eq_gt.mpr k, Nat.compare_eq_gt.mpr (down.mpr (.inr ⟨h.symm, k⟩))]
  · rw [Nat.compare_eq_gt.mpr h, Nat.compare_eq_gt.mpr (down.mpr (.inl h))]

/-- A lookup finds the site with that key, if there is one. -/
theorem get_exact (v : View) (sites : List Site) (good : Good sites) (h : v.bytes.val = sites.flatMap layout)
    (a b : Std.U32) : View.get v a b = ok (sites.find? fun s => decide (pair s = (a, b))) := by
  obtain ⟨rs, chunk, maps⟩ := chunks v.bytes sites h
  have count : rs.val.length = sites.length := by simpa using congrArg List.length maps
  have at_ : ∀ i (x : i < rs.val.length) (y : i < sites.length), View.site rs.val[i] = ok sites[i] := by
    intro i x y
    refine site_exact _ _ (good.1 _ (List.getElem_mem y)).plain ?_
    have := congrArg (fun l => l[i]?) maps
    simpa [x, y] using this
  have up : (sites.map fun s => rank (pair s)).Pairwise (· < ·) := List.pairwise_map.mpr good.2
  obtain ⟨n, le, is⟩ := below _ up (rank (a, b))
  rw [List.length_map] at le
  have is : ∀ i (y : i < sites.length), rank (pair sites[i]) < rank (a, b) ↔ i < n := fun i y => by
    have := is i (by simpa using y)
    rwa [List.getElem_map] at this
  let cmp := core.slice.Slice.binary_search_by_key.compare
    View.get.closure.Insts.CoreOpsFunctionFnMutTupleShared1ArrayU824PairU32U32
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) (a, b)
  have step : ∀ i (x : i < rs.val.length) (y : i < sites.length),
      cmp.call_mut () rs.val[i] = ok (compare (rank (pair sites[i])) (rank (a, b)), ()) := by
    intro i x y
    have := pair_cmp (sites[i].section, sites[i].ordinal) (a, b)
    simp only [cmp, View.get.closure.Insts.CoreOpsFunctionFnMutTupleShared1ArrayU824PairU32U32.call_mut, at_ i x y,
      bind_ok, bind_tc_ok, uncurry, this, pair]
  unfold View.get
  simp only [chunk, bind_ok, bind_tc_ok, uncurry, core.slice.Slice.binary_search_by_key]
  by_cases hit : ∃ y : n < sites.length, pair sites[n] = (a, b)
  · obtain ⟨y, eq⟩ := hit
    have order : core.slice.Slice.binary_search_by.ordered cmp rs () n (n + 1) := by
      intro i x
      rw [step i x (count ▸ x)]
      have := is i (count ▸ x)
      by_cases c : i < n
      · rw [Nat.compare_eq_lt.mpr (this.mpr c), ite_eq_left c]
      · rw [ite_eq_right c]
        by_cases d : i < n + 1
        · have : i = n := by omega
          subst this
          rw [Nat.compare_eq_eq.mpr (by rw [eq]), ite_eq_left d]
        · have : rank (pair sites[n]) < rank (pair sites[i]) :=
            List.pairwise_iff_getElem.mp good.2 n i y (count ▸ x) (by omega)
          rw [Nat.compare_eq_gt.mpr (by rwa [eq] at this), ite_eq_right d]
    have run := core.slice.Slice.binary_search_by.eq cmp rs () _ _ (Nat.le_succ n) (by omega) order
    have found : (sites.find? fun s => decide (pair s = (a, b))) = some sites[n] := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [eq], n, y, rfl, fun j lt => ?_⟩
      have := (is j (by omega)).mpr lt
      simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
      intro e; rw [e] at this; omega
    have item : Slice.index_usize rs (Std.Usize.ofNatCore n (by have := rs.property; scalar_tac)) = ok rs.val[n] := by
      simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem (count ▸ y)]
    rw [found]
    refine (Straight.pass run _).trans ?_
    simp only [core.slice.Slice.binary_search_by.answer, Nat.lt_succ_self, ite_true, core.result.Result.ok, bind_ok, bind_tc_ok,
      core.option.Try.branch]
    exact (Straight.pass item _).trans (by simp only [at_ n (count ▸ y) y, bind_ok, bind_tc_ok])
  · have order : core.slice.Slice.binary_search_by.ordered cmp rs () n n := by
      intro i x
      rw [step i x (count ▸ x)]
      have := is i (count ▸ x)
      by_cases c : i < n
      · rw [Nat.compare_eq_lt.mpr (this.mpr c), ite_eq_left c]
      · rw [ite_eq_right c, ite_eq_right c]
        refine congrArg (fun o => ok (o, ())) (Nat.compare_eq_gt.mpr ?_)
        have ge := mt this.mp c
        rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt ge) with lt | e
        · exact lt
        · exfalso
          have at_n : pair sites[i] = (a, b) := (rank_inj e).symm
          have z : i = n := by
            by_contra d
            have y : n < sites.length := by have := count ▸ x; omega
            have := List.pairwise_iff_getElem.mp good.2 n i y (count ▸ x) (by omega)
            exact absurd ((is n y).mp (by omega)) (by omega)
          subst z
          exact hit ⟨count ▸ x, at_n⟩
    have run := core.slice.Slice.binary_search_by.eq cmp rs () _ _ (Nat.le_refl n) (by omega) order
    have missing : (sites.find? fun s => decide (pair s = (a, b))) = none := by
      rw [List.find?_eq_none]
      intro s m e
      obtain ⟨i, y, rfl⟩ := List.mem_iff_getElem.mp m
      have o := order i (count.symm ▸ y)
      rw [step i (count.symm ▸ y) y, Nat.compare_eq_eq.mpr (by rw [of_decide_eq_true e])] at o
      by_cases c : i < n <;> simp [c] at o
    rw [missing]
    refine (Straight.pass run _).trans ?_
    simp only [core.slice.Slice.binary_search_by.answer, Nat.lt_irrefl, ite_false, core.result.Result.ok, bind_ok, bind_tc_ok,
      core.option.Try.branch, core.option.FromResidual.from_residual]

#print axioms parse_exact
#print axioms get_exact
end Loader
