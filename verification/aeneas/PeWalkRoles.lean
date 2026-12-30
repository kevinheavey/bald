import PeWalkRows
import PeBindRows
import PeLinkWalked
import SplitDollar

/-! How a section of an object gets its COMDAT role from the object alone (`bald_pe_comdat::roles`): from its definition, or, as GCC has it for
unwind information, from the suffix of its name. Which of several copies of a group stays is not decided here. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
open bald_pe_comdat
open PartialLoop (bound got got_mut next_element)
open PeWalkRows (parent?)
open PeBindRows (look compares)
namespace PeWalkRoles
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Bytes := List Std.U8
abbrev Role := Option Comdat
abbrev Definition := bald_coff_index.comdats.ComdatDefinition

/-! ## Names -/

def text : Bytes := [46#u8, 116#u8, 101#u8, 120#u8, 116#u8, 36#u8]
def pdata : Bytes := [46#u8, 112#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8]
def xdata : Bytes := [46#u8, 120#u8, 100#u8, 97#u8, 116#u8, 97#u8, 36#u8]

/-- The name of section `i`. -/
def Title (o : bald_coff.CoffObject (σ := σ)) (i : Nat) (l : Bytes) : Prop :=
  ∃ (si : Std.Usize) (t : Slice Std.U8), si.val = i ∧ bald_coff.CoffObject.section_name_at o si = ok t ∧ t.val = l

theorem Title.unique {o : bald_coff.CoffObject (σ := σ)} {i : Nat} {a b : Bytes} (h : Title o i a) (h' : Title o i b) : a = b := by
  obtain ⟨si, t, e, run, rfl⟩ := h
  obtain ⟨si', t', e', run', rfl⟩ := h'
  cases UScalar.eq_of_val_eq (e.trans e'.symm)
  cases ok_injective (run.symm.trans run')
  rfl

/-- Section `j` is the first of the `n` sections whose name is `.text$` and `f`. -/
def First (o : bald_coff.CoffObject (σ := σ)) (n : Nat) (f : Bytes) (j : Nat) : Prop :=
  j < n ∧ Title o j (text ++ f) ∧ ∀ k < j, ¬ Title o k (text ++ f)

theorem First.unique {o : bald_coff.CoffObject (σ := σ)} {n : Nat} {f : Bytes} {i j : Nat} (h : First o n f i) (h' : First o n f j) : i = j := by
  rcases Nat.lt_trichotomy i j with lt | e | lt
  · exact absurd h.2.1 (h'.2.2 i lt)
  · exact e
  · exact absurd h'.2.1 (h.2.2 j lt)

omit [Foreign σ] [Calls σ] in
theorem strips {n : Std.Usize} {n' : Slice Std.U8} {a : Std.Array Std.U8 n} {o : Option (Slice Std.U8)}
    (h : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 n) core.cmp.PartialEqU8 n' a = ok o) :
    match o with
    | some p => n'.val = a.val ++ p.val
    | none => ¬ a.val <+: n'.val := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ a.to_slice rfl] at h
  have same : a.to_slice.val = a.val := by simp
  have len : a.to_slice.length = a.val.length := by simp
  rw [same, len] at h
  have h := ok_injective h
  by_cases take : n'.val.take a.val.length = a.val
  · rw [ite_eq_left take] at h
    subst h
    show n'.val = _
    conv => rhs; arg 1; rw [← take]
    simp [Slice.cutAt]
  · rw [ite_eq_right take] at h
    subst h
    exact fun p => take (List.prefix_iff_eq_take.mp p).symm

/-- The function whose fragment a section with this name is, and whether the name is none of Windows' own. -/
def functionOf (l : Bytes) : Option (Bytes × Bool) :=
  if pdata <+: l ∨ xdata <+: l then some (l.drop 7, false)
  else if text <+: l then none
  else if l.findIdx (· == 36#u8) < l.length then some (l.drop (l.findIdx (· == 36#u8) + 1), true) else none

omit [Foreign σ] [Calls σ] in
theorem begins {x y : Slice Std.U8} : ((y.val.map UScalar.val).isPrefixOf (x.val.map UScalar.val)) = true ↔ y.val <+: x.val := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨a, r, e, one, _⟩ := List.map_eq_append_iff.mp h.symm
    exact ⟨r, by rw [e, List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) one]⟩
  · rintro ⟨p, h⟩
    exact ⟨p.map UScalar.val, by rw [← h, List.map_append]⟩

omit [Foreign σ] [Calls σ] in
/-- Where the first `$` is. -/
theorem dollar {n : Slice Std.U8} {o} (run : memchr_1.memchr.memchr 36#u8 n = ok o) :
    (∃ i, o = some i ∧ i.val = n.val.findIdx (· == 36#u8) ∧ i.val < n.val.length) ∨ o = none ∧ ¬ n.val.findIdx (· == 36#u8) < n.val.length := by
  unfold memchr_1.memchr.memchr at run
  have run := ok_injective run
  split at run
  · rename_i lt
    exact .inl ⟨_, run.symm, by simp, by simpa using lt⟩
  · rename_i ge
    exact .inr ⟨run.symm, ge⟩

omit [Foreign σ] [Calls σ] in
theorem function_exact {n : Slice Std.U8} {o} (run : bald_pe_comdat.function n = ok o) : o.map (fun p => (p.1.val, p.2)) = functionOf n.val := by
  unfold bald_pe_comdat.function at run
  obtain ⟨p, hp, run⟩ := bound run
  have hp := strips hp
  cases p with
  | some p =>
    cases ok_injective run
    have hp : n.val = pdata ++ p.val := hp
    rw [functionOf, ite_eq_left (.inl ⟨p.val, hp.symm⟩), hp]; rfl
  | none =>
    have hp : ¬ pdata <+: n.val := hp
    obtain ⟨x, hx, run⟩ := bound run
    have hx := strips hx
    cases x with
    | some x =>
      cases ok_injective run
      have hx : n.val = xdata ++ x.val := hx
      rw [functionOf, ite_eq_left (.inr ⟨x.val, hx.symm⟩), hx]; rfl
    | none =>
      have hx : ¬ xdata <+: n.val := hx
      rw [functionOf, ite_eq_right (by simp [hp, hx])]
      obtain ⟨s, hs, run⟩ := bound run
      cases ok_injective hs
      obtain ⟨b, hb, run⟩ := bound run
      rw [core.slice.Slice.starts_with_u8] at hb
      have is : b = true ↔ text <+: n.val := by
        rw [← ok_injective hb, begins]
        exact Iff.of_eq (congrArg (· <+: n.val) (by simp [text, Array.make]))
      by_cases ht : text <+: n.val
      · rw [ite_eq_left ht]
        rw [ite_eq_left (is.mpr ht)] at run
        cases ok_injective run; rfl
      · rw [ite_eq_right ht]
        rw [ite_eq_right fun h => ht (is.mp h)] at run
        obtain ⟨at_, hat, run⟩ := bound run
        rcases dollar hat with ⟨i, rfl, e, lt⟩ | ⟨rfl, no⟩
        · rw [ite_eq_left (e ▸ lt)]
          simp only [core.option.Try.branch, bind_ok] at run
          obtain ⟨m, h1, h2, mv⟩ := Straight.plusSize i 1#usize (by have := n.property; simp only [UScalar.ofNatCore_val_eq]; omega)
          simp only [h1, h2, lift, bind_ok] at run
          obtain ⟨r, hr, run⟩ := bound run
          cases ok_injective run
          simp only [UScalar.ofNatCore_val_eq] at mv
          have hr : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := m } n = ok r := hr
          unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at hr
          have inside : m.val ≤ n.val.length := by omega
          simp only [show m.val ≤ n.length from inside, ite_true] at hr
          have hr := ok_injective hr
          subst hr
          simp [mv, e, Slice.drop]
        · rw [ite_eq_right no]
          simp only [core.option.Try.branch, bind_ok, core.option.FromResidual.from_residual] at run
          cases ok_injective run; rfl

/-- Such a name has a `$`. -/
theorem functionOf.dollar {l : Bytes} {p} (h : functionOf l = some p) : l.findIdx (· == 36#u8) < l.length := by
  have there {a : Bytes} (mem : 36#u8 ∈ a) (pre : a <+: l) : l.findIdx (· == 36#u8) < l.length :=
    List.findIdx_lt_length_of_exists ⟨36#u8, pre.subset mem, by simp⟩
  unfold functionOf at h
  split at h
  · rename_i c; exact c.elim (there (by simp [pdata])) (there (by simp [xdata]))
  · split at h
    · cases h
    · split at h
      · assumption
      · cases h

omit [Foreign σ] [Calls σ] in
/-- A name that has a function has a `$`, and is not that of code. -/
theorem functionOf.has {l : Bytes} {p} (h : functionOf l = some p) : 36#u8 ∈ l ∧ ¬ text <+: l := by
  constructor
  · obtain ⟨x, mem, is⟩ := List.findIdx_lt_length.mp (functionOf.dollar h)
    have is : x = 36#u8 := by simpa using is
    exact is ▸ mem
  · rintro ⟨t, rfl⟩
    unfold functionOf at h
    split at h
    · rename_i other
      simp [text, pdata, xdata, List.cons_prefix_cons] at other
    · split at h
      · cases h
      · rename_i no; exact no ⟨t, rfl⟩

/-! ## The first section of each function -/

omit [Foreign σ] [Calls σ] in
/-- What a map has after `insert`. -/
theorem look_put {V H S : Type} {hash : core.hash.Hash (Slice Std.U8)} {hasher : core.hash.BuildHasher S H} {m m' : std.collections.hash.map.HashMap (Slice Std.U8) V}
    {k : Slice Std.U8} {v : V} {old}
    (run : std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) hash hasher m k v = ok (old, m')) (q : Slice Std.U8) :
    look m' q = if q = k then some v else look m q := by
  unfold std.collections.hash.map.HashMap.insert at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨es, folded, run⟩ := bound run
  cases ok_injective run
  have rest : ∀ (l : List (Slice Std.U8 × V)) es, l.foldrM (fun (e : Slice Std.U8 × V) (es : List (Slice Std.U8 × V)) => do
      let b ← (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)).partialEqInst.eq k e.1; ok (if b then es else e :: es)) [] = ok es →
      es = l.filter fun e => decide (k ≠ e.1) := by
    intro l
    induction l with
    | nil => intro es h; cases ok_injective h; rfl
    | cons a l ih =>
      intro es h
      rw [List.foldrM_cons] at h
      obtain ⟨es', h', h⟩ := bound h
      obtain ⟨b, hb, h⟩ := bound h
      cases ok_injective h
      cases ok_injective ((compares k a.1).symm.trans hb)
      cases ih _ h'
      by_cases e : k = a.1 <;> simp [e]
  cases rest _ _ folded
  unfold look
  by_cases e : q = k
  · simp [e]
  · rw [List.find?_cons, ite_eq_right e]
    simp only [e, decide_false]
    rw [List.find?_filter]
    congr 2
    funext p
    by_cases h : q = p.1
    · simp [h, show k ≠ p.1 from fun h' => e (h.trans h'.symm)]
    · simp [h]

/-- A map that has the first of the sections from `e` on for each function. -/
def Texts (o : bald_coff.CoffObject (σ := σ)) (n e : Nat) (m : std.collections.hash.map.HashMap (Slice Std.U8) Std.Usize) : Prop :=
  ∀ f : Slice Std.U8, match look m f with
    | some j => e ≤ j.val ∧ j.val < n ∧ Title o j.val (text ++ f.val) ∧ ∀ k, e ≤ k → k < j.val → ¬ Title o k (text ++ f.val)
    | none => ∀ k, e ≤ k → k < n → ¬ Title o k (text ++ f.val)

theorem Texts.first {o : bald_coff.CoffObject (σ := σ)} {n : Nat} {m} (h : Texts o n 0 m) {f : Slice Std.U8} {j : Nat} (is : First o n f.val j) :
    ∃ j' : Std.Usize, look m f = some j' ∧ j'.val = j := by
  have h := h f
  cases e : look m f with
  | none => rw [e] at h; exact absurd is.2.1 (h j (Nat.zero_le _) is.1)
  | some j' =>
    rw [e] at h
    exact ⟨j', rfl, First.unique ⟨h.2.1, h.2.2.1, fun k lt => h.2.2.2 k (Nat.zero_le _) lt⟩ is⟩

omit [Foreign σ] [Calls σ] in
theorem back {lo hi : Std.Usize} {o it} (run : core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) ⟨⟨lo, hi⟩⟩ = ok (o, it)) :
    (∃ j : Std.Usize, lo.val ≤ j.val ∧ j.val + 1 = hi.val ∧ o = some j ∧ it = ⟨⟨lo, j⟩⟩) ∨ hi.val ≤ lo.val ∧ o = none := by
  have run : (do let (o, it) ← core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back core.iter.range.StepUsize ⟨lo, hi⟩; ok (o, ⟨it⟩)) = ok (o, it) := run
  by_cases lt : lo.val < hi.val
  · have one : (1#usize).val ≤ hi.val := by simp only [UScalar.ofNatCore_val_eq]; omega
    simp [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt, lt, show 1 ≤ hi.val by omega] at run
    obtain ⟨rfl, rfl⟩ := run
    refine .inl ⟨_, ?_, ?_, rfl, rfl⟩ <;> simp <;> omega
  · simp [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
      core.cmp.impls.PartialOrdUsize.lt, lt] at run
    exact .inr ⟨by omega, run.1.symm⟩

/-- **The table of `.text$` sections has the first for each suffix.** -/
theorem texts_exact {o : bald_coff.CoffObject (σ := σ)} {n : Std.Usize} {m} (run : text_sections o n = ok m) : Texts o n.val 0 m := by
  unfold text_sections at run
  obtain ⟨m0, new, run⟩ := bound run
  obtain ⟨it, rev, run⟩ := bound run
  cases ok_injective new
  cases ok_injective rev
  unfold text_sections_loop at run
  let Inv (x : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize) × std.collections.hash.map.HashMap (Slice Std.U8) Std.Usize) : Prop :=
    x.1.iter.start = 0#usize ∧ x.1.iter.end.val ≤ n.val ∧ Texts o n.val x.1.iter.end.val x.2
  refine PartialLoop.returns Inv (Texts o n.val 0) ?_ ⟨rfl, Nat.le_refl _, ?_⟩ run
  · rintro ⟨⟨⟨lo, hi⟩⟩, m⟩ r ⟨zero, le, good⟩ step
    dsimp only at zero le good
    subst zero
    unfold text_sections_loop.body at step
    obtain ⟨⟨s, it⟩, next, step⟩ := bound step
    rcases back next with ⟨j, _, e, rfl, rfl⟩ | ⟨no, rfl⟩
    · obtain ⟨t, title, step⟩ := bound step
      obtain ⟨f, hf, step⟩ := bound step
      have hf := strips hf
      have here : Title o j.val t.val := ⟨j, t, rfl, title, rfl⟩
      cases f with
      | none =>
        cases ok_injective step
        have hf : ¬ text <+: t.val := hf
        refine ⟨rfl, by dsimp only; omega, fun q => ?_⟩
        have other : ¬ Title o j.val (text ++ q.val) := fun h => hf ⟨q.val, h.unique here⟩
        have good := good q
        cases h : look m q with
        | none =>
          rw [h] at good
          intro k lo' hi'
          rcases Nat.eq_or_lt_of_le lo' with rfl | lt
          · exact other
          · exact good k (by dsimp only at lt ⊢; omega) hi'
        | some i =>
          rw [h] at good
          refine ⟨by have := good.1; dsimp only; omega, good.2.1, good.2.2.1, fun k lo' hi' => ?_⟩
          rcases Nat.eq_or_lt_of_le lo' with rfl | lt
          · exact other
          · exact good.2.2.2 k (by dsimp only at lt ⊢; omega) hi'
      | some f =>
        have hf : t.val = text ++ f.val := hf
        obtain ⟨⟨old, m'⟩, put, step⟩ := bound step
        cases ok_injective step
        refine ⟨rfl, by dsimp only; omega, fun q => ?_⟩
        dsimp only
        rw [look_put put q]
        by_cases same : q = f
        · subst same
          rw [ite_eq_left rfl]
          exact ⟨Nat.le_refl _, by omega, hf ▸ here, fun k lo' hi' => by omega⟩
        · rw [ite_eq_right same]
          have other : ¬ Title o j.val (text ++ q.val) := fun h => same (by
            have := h.unique here
            rw [hf] at this
            exact (Slice.eq_iff _ _).mpr (List.append_cancel_left this))
          have good := good q
          cases h : look m q with
          | none =>
            rw [h] at good
            intro k lo' hi'
            rcases Nat.eq_or_lt_of_le lo' with rfl | lt
            · exact other
            · exact good k (by omega) hi'
          | some i =>
            rw [h] at good
            refine ⟨by have := good.1; omega, good.2.1, good.2.2.1, fun k lo' hi' => ?_⟩
            rcases Nat.eq_or_lt_of_le lo' with rfl | lt
            · exact other
            · exact good.2.2.2 k (by omega) hi'
    · cases ok_injective step
      have : hi.val = 0 := by simpa using no
      simpa [this] using good
  · intro f
    simp only [look, List.find?_nil, Option.map_none]
    intro _ a b; omega

/-! ## A section that follows its suffix -/

/-- What has been looked up so far is right. -/
def Known (o : bald_coff.CoffObject (σ := σ)) (n : Nat) (lazy : Suffixes) : Prop := ∀ m, lazy.text = some m → Texts o n 0 m

omit [Foreign σ] [Calls σ] in
theorem id_val {v : Std.Usize} {i} (run : bald_pe_write_types.InputSectionId.from_usize_unchecked v = ok i) (small : v.val < 2^32) : i.val = v.val := by
  have cast : (UScalar.cast .U32 v : Std.U32).val = v.val := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt small
  have top : v.val ≤ U32.rMax := by simp [U32.rMax]; omega
  simp [bald_pe_write_types.InputSectionId.from_usize_unchecked, lift, massert, top] at run
  rw [← run]; exact cast

theorem fragment_exact {o : bald_coff.CoffObject (σ := σ)} {si : Std.Usize} {n : Slice Std.U8} {role role' : Role} {lazy lazy' : Suffixes} {all : Nat}
    (counts : ∀ k, bald_pe_comdat.count o = ok k → k.val = all) (small : all ≤ 2^32) (known : Known o all lazy)
    (run : fragment o si n role lazy = ok (role', lazy')) :
    Known o all lazy' ∧ ∀ f gnu, functionOf n.val = some (f, gnu) → ∀ j, First o all f j → ∃ p, role' = some (.Associative p) ∧ p.val = j := by
  unfold fragment at run
  obtain ⟨f, hf, run⟩ := bound run
  have hf := function_exact hf
  cases f with
  | none =>
    simp only [core.option.Try.branch, bind_ok, core.option.FromResidual.from_residual] at run
    cases ok_injective run
    exact ⟨known, fun f gnu h => by rw [← hf] at h; cases h⟩
  | some f =>
    obtain ⟨f, gnu⟩ := f
    simp only [core.option.Try.branch, bind_ok] at run
    obtain ⟨⟨m, back⟩, hm, run⟩ := bound run
    have good : Texts o all 0 m ∧ back = some := by
      unfold core.option.Option.get_or_insert_with at hm
      cases h : lazy.text with
      | some x => rw [h] at hm; cases ok_injective hm; exact ⟨known _ h, rfl⟩
      | none =>
        rw [h] at hm
        obtain ⟨x, made, hm⟩ := bound hm
        cases ok_injective hm
        have made : (do let i ← bald_pe_comdat.count o; text_sections o i) = ok m := made
        obtain ⟨k, hk, made⟩ := bound made
        exact ⟨counts k hk ▸ texts_exact made, rfl⟩
    obtain ⟨good, rfl⟩ := good
    have after {t : Option _} : Known o all ⟨some m, t⟩ := fun x e => by cases e; exact good
    obtain ⟨found, get, run⟩ := bound run
    have get : found = look m f := by
      have := std.collections.hash.map.HashMap.get.spec (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m f id
        (fun _ _ => rfl) (compares f)
      exact (ok_injective (this.symm.trans get)).symm
    subst get
    have sole : ∀ f' gnu', functionOf n.val = some (f', gnu') → f' = f.val := fun f' gnu' h => by rw [← hf] at h; cases h; rfl
    cases h : look m f with
    | some p =>
      rw [h] at run
      obtain ⟨id, hid, run⟩ := bound run
      cases ok_injective run
      refine ⟨after, fun f' gnu' is j first => ?_⟩
      cases sole _ _ is
      obtain ⟨j', h', e⟩ := good.first first
      cases h.symm.trans h'
      exact ⟨id, rfl, (id_val hid (by have := first.1; omega)).trans e⟩
    | none =>
      rw [h] at run
      have none_ : ∀ f' gnu', functionOf n.val = some (f', gnu') → ∀ j, First o all f' j → ∃ p, role' = some (.Associative p) ∧ p.val = j := by
        intro f' gnu' is j first
        cases sole _ _ is
        obtain ⟨j', h', e⟩ := good.first first
        cases h.symm.trans h'
      refine ⟨?_, none_⟩
      dsimp only at run
      split at run
      · obtain ⟨x, _, run⟩ := bound run
        cases ok_injective run; exact after
      · obtain ⟨⟨b, t⟩, _, run⟩ := bound run
        obtain ⟨x, _, run⟩ := bound run
        cases ok_injective run; exact after

/-- What the last step makes of the role of section `i`. -/
structure Settled (o : bald_coff.CoffObject (σ := σ)) (all i : Nat) (role role' : Role) : Prop where
  /-- A section in no group stays so. -/
  plain : ∀ si : Std.Usize, si.val = i → is_comdat o si = ok false → role' = role
  /-- What a definition says about the parent counts. -/
  keeps : ∀ p, role = some (.Associative p) → role' = role
  /-- Otherwise a section goes with the first `.text$` section of its suffix, if its role leaves that open. -/
  joins : ∀ (si : Std.Usize) n f gnu j, si.val = i → is_comdat o si = ok true → bald_coff.CoffObject.section_name_at o si = ok n →
    follows_suffix o n role = ok true → functionOf n.val = some (f, gnu) → First o all f j → ∃ p, role' = some (.Associative p) ∧ p.val = j

theorem settle_exact {o : bald_coff.CoffObject (σ := σ)} {si : Std.Usize} {role role' : Role} {lazy lazy' : Suffixes} {b : Bool} {all : Nat}
    (counts : ∀ k, bald_pe_comdat.count o = ok k → k.val = all) (small : all ≤ 2^32) (known : Known o all lazy)
    (run : settle o si role lazy = ok (b, lazy', role')) : Known o all lazy' ∧ Settled o all si.val role role' := by
  unfold settle at run
  obtain ⟨c, hc, run⟩ := bound run
  cases c with
  | false =>
    cases ok_injective run
    refine ⟨known, fun _ _ _ => rfl, fun _ _ => rfl, fun s n f gnu j e yes => ?_⟩
    cases UScalar.eq_of_val_eq e
    exact absurd (hc.symm.trans yes) (by simp)
  | true =>
    have notPlain : ∀ s : Std.Usize, s.val = si.val → is_comdat o s = ok false → role' = role := fun s e no => by
      cases UScalar.eq_of_val_eq e
      exact absurd (hc.symm.trans no) (by simp)
    simp only [ite_true] at run
    obtain ⟨n, hn, run⟩ := bound run
    obtain ⟨d, hd, run⟩ := bound run
    unfold has_suffix at hd
    obtain ⟨at_, hat, hd⟩ := bound hd
    have hd := ok_injective hd
    have same {n'} {s : Std.Usize} (e : s.val = si.val) (h : bald_coff.CoffObject.section_name_at o s = ok n') : n' = n := by
      cases UScalar.eq_of_val_eq e
      exact ok_injective (h.symm.trans hn)
    cases d with
    | false =>
      cases ok_injective run
      refine ⟨known, fun _ _ _ => rfl, fun _ _ => rfl, fun s n' f gnu j e _ h _ is => ?_⟩
      cases same e h
      rcases dollar hat with ⟨i, rfl, _⟩ | ⟨_, no⟩
      · simp at hd
      · exact absurd (functionOf.dollar is) no
    | true =>
      simp only [ite_true] at run
      obtain ⟨x, hx, run⟩ := bound run
      cases x with
      | false =>
        cases ok_injective run
        refine ⟨known, fun _ _ _ => rfl, fun _ _ => rfl, fun s n' f gnu j e _ h follows => ?_⟩
        cases same e h
        exact absurd (hx.symm.trans follows) (by simp)
      | true =>
        simp only [ite_true] at run
        obtain ⟨⟨r, l⟩, hr, run⟩ := bound run
        obtain ⟨known', joins⟩ := fragment_exact counts small known hr
        have keeps : ∀ p, role = some (.Associative p) → role' = role := fun p e => by
          subst e
          exact absurd (show (ok false : Result Bool) = ok true from hx) (by simp)
        cases r with
        | none =>
          cases ok_injective run
          refine ⟨known', notPlain, keeps, fun s n' f gnu j e _ h _ is first => ?_⟩
          cases same e h
          obtain ⟨p, no, _⟩ := joins f gnu is j first
          cases no
        | some r =>
          cases ok_injective run
          refine ⟨known', notPlain, keeps, fun s n' f gnu j e _ h _ is first => ?_⟩
          cases same e h
          exact joins f gnu is j first

/-- What `add_fragments` does to all roles. -/
theorem fragments_exact {o : bald_coff.CoffObject (σ := σ)} {info out : Slice Role} {u}
    (counts : ∀ k, bald_pe_comdat.count o = ok k → k.val = info.val.length) (small : info.val.length ≤ 2^32)
    (run : add_fragments o info = ok (.Ok u, out)) :
    out.val.length = info.val.length ∧ ∀ i role, info.val[i]? = some role → ∃ role', out.val[i]? = some role' ∧ Settled o info.val.length i role role' := by
  unfold add_fragments at run
  obtain ⟨lazy, new, run⟩ := bound run
  have fresh : lazy.text = none := by
    obtain ⟨a, ha, new⟩ := bound (show (do let a ← ok none; let b ← ok none; ok { text := a, thunks := b }) = ok lazy from new)
    obtain ⟨b, _, new⟩ := bound new
    cases ok_injective ha
    cases ok_injective new; rfl
  dsimp only at run
  unfold add_fragments_loop at run
  let Done (i : Nat) (now : Slice Role) : Prop := now.val.length = info.val.length ∧ (∀ k, i ≤ k → now.val[k]? = info.val[k]?) ∧
    ∀ k < i, ∀ role, info.val[k]? = some role → ∃ role', now.val[k]? = some role' ∧ Settled o info.val.length k role role'
  let Inv (x : core.ops.range.Range Std.Usize × Slice Role × Suffixes) : Prop :=
    x.1.end.val = info.val.length ∧ Known o info.val.length x.2.2 ∧ Done x.1.start.val x.2.1
  let Post (r : core.result.Result Unit anyhow.Error × Slice Role) : Prop := ∀ u, r.1 = .Ok u → Done info.val.length r.2
  have first : Inv (⟨0#usize, Slice.len info⟩, info, lazy) := by
    refine ⟨by simp, fun m h => ?_, ⟨rfl, fun _ _ => rfl, fun k lt => absurd lt (by simp)⟩⟩
    rw [show lazy.text = some m from h] at fresh
    cases fresh
  have := PartialLoop.returns Inv Post ?_ first run u rfl
  · refine ⟨this.1, fun i role h => this.2.2 i (List.getElem?_eq_some_iff.mp h).1 role h⟩
  · rintro ⟨⟨lo, hi⟩, now, lazy⟩ r ⟨top, known, len, later, before⟩ step
    dsimp only at top known len later before
    unfold add_fragments_loop.body at step
    obtain ⟨⟨s, it⟩, next, step⟩ := bound step
    by_cases lt : lo.val < hi.val
    · obtain ⟨j, next', jv⟩ : ∃ j : Std.Usize, core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (some lo, ⟨j, hi⟩) ∧ j.val = lo.val + 1 := by
        obtain ⟨⟨a, b⟩, run, rfl, v, rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec ⟨lo, hi⟩ lt)
        exact ⟨_, run, v⟩
      cases ok_injective (next.symm.trans next')
      obtain ⟨⟨role, back⟩, get, step⟩ := bound step
      obtain ⟨at_, put⟩ : now.val[lo.val]? = some role ∧ ∀ y, (back y).val = now.val.set lo.val y := by
        unfold Slice.index_mut_usize at get
        obtain ⟨x, got, get⟩ := bound get
        cases ok_injective get
        exact ⟨PeWalkStep.index_ok got, fun y => by simp⟩
      obtain ⟨⟨b, lazy', role'⟩, ran, step⟩ := bound step
      obtain ⟨known', settled⟩ := settle_exact counts small known ran
      dsimp only at step
      cases b with
      | false =>
        obtain ⟨e, _, step⟩ := bound step
        cases ok_injective step
        intro u no; cases no
      | true =>
        cases ok_injective step
        have inside := (List.getElem?_eq_some_iff.mp at_).1
        refine ⟨top, known', by dsimp only; rw [put, List.length_set, len], fun k le => ?_, fun k lt' old h => ?_⟩
        · dsimp only at le ⊢
          rw [put, List.getElem?_set_ne (by omega)]
          exact later k (by omega)
        · dsimp only at lt' ⊢
          rw [put]
          by_cases e : k = lo.val
          · subst e
            rw [List.getElem?_set_self inside]
            cases (later _ (Nat.le_refl _)).symm.trans at_ |>.symm.trans h
            exact ⟨role', rfl, settled⟩
          · rw [List.getElem?_set_ne (fun h => e h.symm)]
            exact before k (by omega) old h
    · have stop : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨lo, hi⟩ = ok (none, ⟨lo, hi⟩) := by
        simp [core.iter.range.IteratorRange.next, core.iter.range.UScalarStep, core.cmp.impls.PartialOrdUsize.lt, lt]
      cases ok_injective (next.symm.trans stop)
      cases ok_injective step
      exact fun u _ => ⟨len, fun k le => by rw [List.getElem?_eq_none (len ▸ le), List.getElem?_eq_none le], fun k lt' => before k (by omega)⟩

/-! ## Definitions -/

omit [Foreign σ] [Calls σ] in
/-- `?` passes an error on. -/
theorem residual {α : Type} {e : anyhow.Error} {x : core.result.Result α anyhow.Error}
    (h : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual α (core.convert.FromSame anyhow.Error) (.Err e) = ok x) :
    ∃ e, x = .Err e := by
  unfold core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual at h
  obtain ⟨e, _, h⟩ := bound h
  exact ⟨e, (ok_injective h).symm⟩

/-- What `led` keeps from one definition of an object to the next: nothing at first, and then what it returned. -/
inductive Held (o : bald_coff.CoffObject (σ := σ)) : Fallback → Prop
  | start : Held o none
  | next {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {fallback fallback' : Fallback} {note note' : T} {d : Definition} {r}
      (before : Held o fallback) (run : led inst o d fallback note = ok (r, fallback', note')) : Held o fallback'

/-- The role that a leader gives a section. -/
def Led (o : bald_coff.CoffObject (σ := σ)) (d : Definition) (c : Comdat) : Prop :=
  ∃ (T : Type) (inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit) (fallback fallback' : Fallback) (note note' : T),
    Held o fallback ∧ led inst o d fallback note = ok (.Ok c, fallback', note')

/-- What the definition `d` makes of its section, in an object with `all` sections. -/
structure Made (o : bald_coff.CoffObject (σ := σ)) (all : Nat) (d : Definition) (c : Comdat) : Prop where
  /-- 5 is the number for a section that goes with another. -/
  associated : d.selection.val = 5 → ∃ p, c = .Associative p ∧ p.val + 1 = (core.num.U32.from_le_bytes d.detail).val ∧ p.val < all
  led : d.selection.val ≠ 5 → Led o d c

/-- LTO selected nothing here. -/
structure Unselected (o : bald_coff.CoffObject (σ := σ)) : Prop where
  one : ∀ s r, selected o s = ok r → r = none
  all : ∀ s s', select o s = ok s' → s' = s

theorem defined_exact {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {o : bald_coff.CoffObject (σ := σ)} {all : Std.Usize}
    {noted : Slice Definition} {note : T} {out} (lto : Unselected o) (run : defined inst o all noted note = ok (.Ok out)) :
    out.val.length = all.val ∧ (∀ i < all.val, (∀ d ∈ noted.val, d.section.val ≠ i) → out.val[i]? = some none) ∧
      (∀ d ∈ noted.val, ∃ c, out.val[d.section.val]? = some (some c) ∧ Made o all.val d c) ∧
      ∀ d ∈ noted.val, ∀ d' ∈ noted.val, d.section.val = d'.section.val → d = d' := by
  unfold defined at run
  obtain ⟨info, new, run⟩ := bound run
  obtain ⟨info', new', fresh, _⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneOption Comdat.Insts.CoreCloneClone) none all rfl)
  cases ok_injective (new.symm.trans new')
  obtain ⟨it, hit, run⟩ := bound run
  cases ok_injective hit
  unfold defined_loop at run
  let Good (i : Nat) (info : alloc.vec.Vec Role) : Prop := info.val.length = all.val ∧
    (∀ k < all.val, (∀ m < i, ∀ d, noted.val[m]? = some d → d.section.val ≠ k) → info.val[k]? = some none) ∧
    (∀ m < i, ∀ d, noted.val[m]? = some d → ∃ c, info.val[d.section.val]? = some (some c) ∧ Made o all.val d c) ∧
    ∀ m < i, ∀ m' < i, ∀ d d', noted.val[m]? = some d → noted.val[m']? = some d' → d.section.val = d'.section.val → d = d'
  let Inv (x : core.slice.iter.Iter Definition × T × alloc.vec.Vec Role × Fallback) : Prop := x.1.slice = noted ∧ Held o x.2.2.2 ∧ Good x.1.i x.2.2.1
  let Post (r : core.result.Result (alloc.vec.Vec Role) anyhow.Error) : Prop := ∀ v, r = .Ok v → Good noted.val.length v
  let Next (r : ControlFlow (core.slice.iter.Iter Definition × T × alloc.vec.Vec Role × Fallback) (core.result.Result (alloc.vec.Vec Role) anyhow.Error)) : Prop :=
    match r with
    | ControlFlow.cont x => Inv x
    | ControlFlow.done r => Post r
  have := PartialLoop.returns Inv Post ?_ ⟨rfl, .start, by rw [fresh]; simp, fun k lt _ => by rw [fresh]; simp [lt], fun m lt => absurd lt (by simp),
    fun m lt => absurd lt (by simp)⟩ run out rfl
  · refine ⟨this.1, fun i lt none_ => this.2.1 i lt fun m _ d h => none_ d (List.mem_of_getElem? h), fun d mem => ?_, fun d mem d' mem' => ?_⟩
    · obtain ⟨m, hm⟩ := List.getElem?_of_mem mem
      exact this.2.2.1 m (List.getElem?_eq_some_iff.mp hm).1 d hm
    · obtain ⟨m, hm⟩ := List.getElem?_of_mem mem
      obtain ⟨m', hm'⟩ := List.getElem?_of_mem mem'
      exact this.2.2.2 m (List.getElem?_eq_some_iff.mp hm).1 m' (List.getElem?_eq_some_iff.mp hm').1 d d' hm hm'
  · rintro ⟨it, note, info, fallback⟩ r ⟨rfl, held, len, empty, before, once⟩ step
    dsimp only at held len empty before once
    suffices Next r by cases r <;> exact this
    unfold defined_loop.body at step
    obtain ⟨⟨d, it'⟩, next, step⟩ := bound step
    obtain ⟨same, stop, go⟩ := next_element _ next
    dsimp only at same stop go step
    cases d with
    | none =>
      cases ok_injective step
      intro v h
      cases h
      have far := (stop rfl).1
      exact ⟨len, fun k lt none_ => empty k lt fun m _ d h => none_ m (List.getElem?_eq_some_iff.mp h).1 d h,
        fun m lt d h => before m (by dsimp only at lt; omega) d h, fun m lt m' lt' => once m (by dsimp only at lt; omega) m' (by dsimp only at lt'; omega)⟩
    | some d =>
      obtain ⟨at_, i'⟩ := go d rfl
      simp only [lift, bind_ok] at step
      have cast : (UScalar.cast .Usize d.section : Std.Usize).val = d.section.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le d.section.bv.isLt (Nat.pow_le_pow_right (by decide)
          (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
      obtain ⟨sel, hsel, step⟩ := bound step
      cases lto.one _ _ hsel
      obtain ⟨old, hold, step⟩ := bound step
      have hold := got _ hold
      rw [cast] at hold
      -- The new role is `c`, and all else stays.
      have put {c : Comdat} {info' : alloc.vec.Vec Role} {n' f'} (held : Held o f') (old_ : old = none) (is : info'.val = info.val.set d.section.val (some c)) (made : Made o all.val d c) :
          Inv (it', n', info', f') := by
        subst old_
        have inside := (List.getElem?_eq_some_iff.mp hold).1
        have fresh : ∀ m < it.i, ∀ e, it.slice.val[m]? = some e → e.section.val ≠ d.section.val := fun m lt e he same => by
          obtain ⟨c, h, _⟩ := before m lt e he
          rw [same] at h
          cases hold.symm.trans h
        refine ⟨same, held, by dsimp only; rw [is, List.length_set, len], fun k lt none_ => ?_, fun m lt e he => ?_, fun m lt m' lt' e e' he he' same' => ?_⟩
        · dsimp only at none_ ⊢
          rw [i'] at none_
          rw [is, List.getElem?_set_ne (none_ it.i (by omega) d at_)]
          exact empty k lt fun m lt => none_ m (by omega)
        · dsimp only at lt ⊢
          rw [i'] at lt
          rw [is]
          by_cases e' : m = it.i
          · subst e'
            cases at_.symm.trans he
            exact ⟨c, List.getElem?_set_self inside, made⟩
          · rw [List.getElem?_set_ne (Ne.symm (fresh m (by omega) e he))]
            exact before m (by omega) e he
        · dsimp only at lt lt'
          rw [i'] at lt lt'
          by_cases a : m = it.i <;> by_cases b : m' = it.i
          · subst a; subst b; exact Option.some.inj (he.symm.trans he')
          · subst a
            cases at_.symm.trans he
            exact absurd same'.symm (fresh m' (by omega) e' he')
          · subst b
            cases at_.symm.trans he'
            exact absurd same' (fresh m (by omega) e he)
          · exact once m (by omega) m' (by omega) e e' he he' same'
      cases old with
      | some old =>
        simp only [core.option.Option.is_some, ite_true] at step
        obtain ⟨e, _, step⟩ := bound step
        cases ok_injective step
        intro v h; cases h
      | none =>
        simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ite_false] at step
        -- Writing the role `c` into its place.
        have wrote {c : Comdat} {n' f'} (held : Held o f') (made : Made o all.val d c) (step : (do
            let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Role) info (UScalar.cast .Usize d.section)
            ok (ControlFlow.cont (it', n', back (some c), f'))) = ok r) : Next r := by
          obtain ⟨⟨x, back⟩, get, step⟩ := bound step
          have get := (got_mut _ get).2 (some c)
          rw [cast] at get
          cases ok_injective step
          exact put held rfl get made
        have detail : (UScalar.cast .Usize (core.num.U32.from_le_bytes d.detail) : Std.Usize).val = (core.num.U32.from_le_bytes d.detail).val := by
          simp only [UScalar.cast_val_eq, UScalarTy.numBits]
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (core.num.U32.from_le_bytes d.detail).bv.isLt (Nat.pow_le_pow_right (by decide)
            (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
        generalize (UScalar.cast .Usize (core.num.U32.from_le_bytes d.detail) : Std.Usize) = parent at step detail
        have err {e : Result anyhow.Error} (step : (do let e ← e; ok (ControlFlow.done (core.result.Result.Err e))) = ok r) : Next r := by
          obtain ⟨e, _, step⟩ := bound step
          cases ok_injective step
          intro v h; cases h
        have five : d.selection = bald_coff_types.IMAGE_COMDAT_SELECT_ASSOCIATIVE ↔ d.selection.val = 5 := by
          simp [UScalar.eq_equiv, bald_coff_types.IMAGE_COMDAT_SELECT_ASSOCIATIVE]
        split at step
        · rename_i is
          have is := five.mp is
          split at step
          · exact err step
          rename_i some_
          split at step
          · exact err step
          rename_i top
          have low : 1 ≤ parent.val := by
            have : parent.val ≠ 0 := fun h => some_ (UScalar.eq_of_val_eq h)
            omega
          obtain ⟨p, h1, h2, pv⟩ := Straight.minusSize parent 1#usize low
          simp only [h1, h2, lift, bind_ok] at step
          simp only [UScalar.ofNatCore_val_eq] at pv
          split at step
          · exact err step
          obtain ⟨id, hid, step⟩ := bound step
          have small : (core.num.U32.from_le_bytes d.detail).val < 2^32 := (core.num.U32.from_le_bytes d.detail).bv.isLt
          have idv := id_val hid (by omega)
          have top : parent.val ≤ all.val := by simpa using top
          exact wrote held ⟨fun _ => ⟨id, rfl, by omega, by omega⟩, fun no => absurd is no⟩ step
        · rename_i no
          have no : d.selection.val ≠ 5 := fun h => no (five.mpr h)
          obtain ⟨⟨res, f', n'⟩, hled, step⟩ := bound step
          cases res with
          | Ok c =>
            obtain ⟨cf, hcf, step⟩ := bound step
            cases ok_injective (show ok (core.ops.control_flow.ControlFlow.Continue c) = ok cf from hcf)
            exact wrote (.next held hled) ⟨fun h => absurd h no, fun _ => ⟨T, inst, fallback, f', note, n', held, hled⟩⟩ step
          | Err e =>
            obtain ⟨cf, hcf, step⟩ := bound step
            cases ok_injective (show ok (core.ops.control_flow.ControlFlow.Break (.Err e)) = ok cf from hcf)
            obtain ⟨x, hx, step⟩ := bound step
            cases ok_injective step
            obtain ⟨e, rfl⟩ := residual hx
            intro v h; cases h

/-! ## All roles -/

def debug : Bytes := [46#u8, 100#u8, 101#u8, 98#u8, 117#u8, 103#u8, 36#u8]

/-- **What `roles` says of an object** whose noted definitions are `noted`. -/
structure Right (o : bald_coff.CoffObject (σ := σ)) (noted : List Definition) (out : List Role) : Prop where
  /-- A section that is no COMDAT and has no definition has no role. -/
  plain : ∀ si : Std.Usize, si.val < out.length → is_comdat o si = ok false → (∀ d ∈ noted, d.section.val ≠ si.val) → out[si.val]? = some none
  /-- One whose definition names a parent goes with it. -/
  associated : ∀ d ∈ noted, d.selection.val = 5 → ∃ p, out[d.section.val]? = some (some (.Associative p)) ∧
    p.val + 1 = (core.num.U32.from_le_bytes d.detail).val ∧ p.val < out.length
  /-- No section has two definitions. -/
  once : ∀ d ∈ noted, ∀ d' ∈ noted, d.section.val = d'.section.val → d = d'
  /-- One without a definition, or whose leader leaves that open, goes with the first `.text$` section of its suffix. -/
  joins : ∀ (si : Std.Usize) n f gnu j, si.val < out.length → is_comdat o si = ok true → bald_coff.CoffObject.section_name_at o si = ok n →
    functionOf n.val = some (f, gnu) → ¬ debug <+: n.val →
    (∀ d ∈ noted, d.section.val = si.val → d.selection.val ≠ 5 ∧ ∀ c, Led o d c → follows_suffix o n (some c) = ok true) →
    First o out.length f j → ∃ p, out[si.val]? = some (some (.Associative p)) ∧ p.val = j

/-- `final` is what `are_final` tests with what the reader of the object noted: no COMDAT has a suffix, except for code and CodeView. -/
theorem roles_exact {T : Type} {inst : core.ops.function.FnMut T (Std.Usize × Std.Usize) Unit} {o : bald_coff.CoffObject (σ := σ)}
    {noted : Slice Definition} {note : T} {out} (lto : Unselected o) (small : ∀ k, bald_pe_comdat.count o = ok k → k.val ≤ 2^32)
    (final : ∀ k, are_final o k = ok true → ∀ (si : Std.Usize) n, is_comdat o si = ok true → bald_coff.CoffObject.section_name_at o si = ok n →
      ∀ p, functionOf n.val = some p → debug <+: n.val)
    (run : roles inst o noted note = ok (.Ok out)) : (∃ k, bald_pe_comdat.count o = ok k ∧ out.val.length = k.val) ∧ Right o noted.val out.val := by
  unfold roles at run
  obtain ⟨all, hall, run⟩ := bound run
  obtain ⟨r, hr, run⟩ := bound run
  cases r with
  | Err e =>
    obtain ⟨cf, hcf, run⟩ := bound run
    cases ok_injective (show ok (core.ops.control_flow.ControlFlow.Break (.Err e)) = ok cf from hcf)
    obtain ⟨_, no⟩ := residual run
    cases no
  | Ok info =>
    obtain ⟨cf, hcf, run⟩ := bound run
    cases ok_injective (show ok (core.ops.control_flow.ControlFlow.Continue info) = ok cf from hcf)
    obtain ⟨len, empty, made, once⟩ := defined_exact lto hr
    obtain ⟨b, hb, run⟩ := bound run
    cases b with
    | true =>
      cases ok_injective run
      refine ⟨⟨all, hall, len⟩, fun si lt _ none_ => empty _ (len ▸ lt) none_, fun d mem is => ?_, once, fun si n f gnu j lt yes hn is no _ _ => ?_⟩
      · obtain ⟨c, h, m⟩ := made d mem
        obtain ⟨p, rfl, e, lt⟩ := m.associated is
        exact ⟨p, h, e, by omega⟩
      · exact absurd (final _ hb si n yes hn _ is) no
    | false =>
      obtain ⟨⟨s, back⟩, view, run⟩ := bound run
      cases ok_injective view
      obtain ⟨⟨u, s⟩, hs, run⟩ := bound run
      obtain ⟨cf, hcf, run⟩ := bound run
      cases u with
      | Err e =>
        cases ok_injective (show ok (core.ops.control_flow.ControlFlow.Break (.Err e)) = ok cf from hcf)
        obtain ⟨_, no⟩ := residual run
        cases no
      | Ok u =>
        cases ok_injective (show ok (core.ops.control_flow.ControlFlow.Continue u) = ok cf from hcf)
        obtain ⟨⟨s2, back2⟩, view, run⟩ := bound run
        cases ok_injective view
        obtain ⟨s', hs', run⟩ := bound run
        cases lto.all _ _ hs'
        cases ok_injective run
        have counts : ∀ k, bald_pe_comdat.count o = ok k → k.val = info.val.length := fun k h => by
          cases ok_injective (hall.symm.trans h); exact len.symm
        obtain ⟨len', settled⟩ := fragments_exact (info := info.slice) counts (len ▸ small _ hall) hs
        have len' : s.val.length = info.val.length := len'
        refine ⟨⟨all, hall, len'.trans len⟩, fun si lt no none_ => ?_, fun d mem is => ?_, once, fun si n f gnu j lt yes hn is _ open_ first => ?_⟩
        · obtain ⟨role', h, set⟩ := settled si.val none (empty _ (by have : si.val < s.val.length := lt; omega) none_)
          cases set.plain si rfl no
          exact h
        · obtain ⟨c, h, m⟩ := made d mem
          obtain ⟨p, rfl, e, lt⟩ := m.associated is
          obtain ⟨role', h', set⟩ := settled _ _ h
          cases set.keeps p rfl
          exact ⟨p, h', e, by show p.val < s.val.length; omega⟩
        · have lt : si.val < s.val.length := lt
          have first : First o info.val.length f j := len' ▸ first
          by_cases there : ∃ d ∈ noted.val, d.section.val = si.val
          · obtain ⟨d, mem, e⟩ := there
            obtain ⟨c, h, m⟩ := made d mem
            obtain ⟨no, follows⟩ := open_ d mem e
            rw [e] at h
            obtain ⟨role', h', set⟩ := settled _ _ h
            obtain ⟨p, rfl, e⟩ := set.joins si n f gnu j rfl yes hn (follows c (m.led no)) is first
            exact ⟨p, h', e⟩
          · obtain ⟨role', h', set⟩ := settled si.val none (empty _ (by omega) fun d mem e => there ⟨d, mem, e⟩)
            obtain ⟨p, rfl, e⟩ := set.joins si n f gnu j rfl yes hn rfl is first
            exact ⟨p, h', e⟩

/-! ## The claim -/

open PeLink.Meaning (Suffixed Unled fragments)
open PeParts (spelled)

/-- **What the reader of objects owes**: Bald reads `object` where the Lean linker reads `b`, and `noted` has the definitions of its COMDATs.
Stream 145 proves such things of the reader (`CoffGroups.group_exact`). -/
structure Read (object : bald_coff.CoffObject (σ := σ)) (noted : List Definition) (b : PeLink.ObjectFile) : Prop where
  count : ∀ k, bald_pe_comdat.count object = ok k → k.val = b.sections.size
  small : b.sections.size ≤ 2^32
  flags : ∀ (si : Std.Usize) s, b.sections[si.val]? = some s → is_comdat object si = ok (s.flags &&& 0x1000 != 0)
  names : ∀ (si : Std.Usize) s, b.sections[si.val]? = some s → ∃ t, bald_coff.CoffObject.section_name_at object si = ok t ∧ spelled t.val = s.name
  /-- Only a COMDAT is noted, and the Lean linker has a group for it as well. -/
  comdats : ∀ d ∈ noted, ∃ s c, b.sections[d.section.val]? = some s ∧ s.flags &&& 0x1000 ≠ 0 ∧ s.comdat = some c
  groups : ∀ (n : Nat) s c, b.sections[n]? = some s → s.comdat = some c → ∃ d ∈ noted, d.section.val = n ∧
    (∀ p, c.selection = .associative p → d.selection.val = 5 ∧ (core.num.U32.from_le_bytes d.detail).val = p+1) ∧
    ((∀ p, c.selection ≠ .associative p) → d.selection.val ≠ 5)
  /-- A definition without a leader names its group after the section. `PeLed` proves this of `led` if no symbol of the object leads the section. -/
  unled : ∀ d ∈ noted, ∀ s, b.sections[d.section.val]? = some s → Unled s → ∀ (si : Std.Usize) t, si.val = d.section.val →
    bald_coff.CoffObject.section_name_at object si = ok t → 36#u8 ∈ t.val → ¬ text <+: t.val → ∀ c, Led object d c → follows_suffix object t (some c) = ok true
  /-- LTO made none of the choices, and `are_final` knows the names. -/
  lto : Unselected object
  final : ∀ k, are_final object k = ok true → ∀ (si : Std.Usize) n, is_comdat object si = ok true → bald_coff.CoffObject.section_name_at object si = ok n →
    ∀ p, functionOf n.val = some p → debug <+: n.val

omit [Foreign σ] [Calls σ] in
/-- The bytes of a name that begins so. -/
theorem spelled_cut {l : Bytes} {a c : String} (h : spelled l = a ++ c) : ∃ x y, l = x ++ y ∧ spelled x = a ∧ spelled y = c := by
  have h := congrArg String.toList h
  simp only [spelled, String.toList_ofList, String.toList_append] at h
  obtain ⟨x, y, rfl, hx, hy⟩ := List.map_eq_append_iff.mp h
  exact ⟨x, y, rfl, String.ext (by simp [spelled, hx]), String.ext (by simp [spelled, hy])⟩

omit [Foreign σ] [Calls σ] in
/-- Bald takes the function from such a name. -/
theorem fragment_name {l : Bytes} {pre func : String} (mem : pre ∈ fragments) (h : spelled l = pre ++ func) :
    ∃ f gnu, functionOf l = some (f, gnu) ∧ spelled f = func ∧ ¬ debug <+: l := by
  obtain ⟨x, f, rfl, hx, hf⟩ := spelled_cut h
  have known {y : Bytes} (e : pre = spelled y) : x = y := SpelledOrder.spelled_inj (hx.trans e)
  simp only [fragments, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with e | e | e
  · cases known (y := pdata) (e.trans (by decide))
    exact ⟨f, false, by rw [functionOf, ite_eq_left (.inl ⟨f, rfl⟩)]; rfl, hf, by simp [pdata, debug, List.cons_prefix_cons]⟩
  · cases known (y := xdata) (e.trans (by decide))
    exact ⟨f, false, by rw [functionOf, ite_eq_left (.inr ⟨f, rfl⟩)]; rfl, hf, by simp [xdata, debug, List.cons_prefix_cons]⟩
  · cases known (y := [46#u8, 101#u8, 104#u8, 95#u8, 102#u8, 114#u8, 97#u8, 109#u8, 101#u8, 36#u8]) (e.trans (by decide))
    refine ⟨f, true, ?_, hf, by simp [debug, List.cons_prefix_cons]⟩
    simp [functionOf, pdata, xdata, text, List.cons_prefix_cons, List.findIdx_cons]

variable {object : bald_coff.CoffObject (σ := σ)} {noted : List Definition} {out : List Role} {b : PeLink.ObjectFile}

theorem Read.section_ (h : Read object noted b) {i : Nat} (lt : i < b.sections.size) : ∃ si : Std.Usize, si.val = i := by
  have wide : 2^32 ≤ 2^System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> rw [e] ; decide
  have := h.small
  exact ⟨UScalar.ofNatCore i (by simp only [UScalarTy.numBits]; omega), by simp⟩

/-- A section in no group has no role. -/
theorem Right.none_ (right : Right object noted out) (read : Read object noted b) (len : out.length = b.sections.size) {n : Nat} {s : PeLink.Section}
    (hs : b.sections[n]? = some s) (no : s.flags &&& 0x1000 = 0) : out[n]? = some none := by
  have lt := (Array.getElem?_eq_some_iff.mp hs).1
  obtain ⟨si, rfl⟩ := read.section_ lt
  refine right.plain si (by omega) (by rw [read.flags si s hs]; simp [no]) fun d mem e => ?_
  obtain ⟨s', _, hs', yes, _⟩ := read.comdats d mem
  rw [e] at hs'
  cases hs.symm.trans hs'
  exact yes no

/-- **What a section goes with in the claim, it goes with for Bald.** -/
theorem Right.parent (right : Right object noted out) (read : Read object noted b) (len : out.length = b.sections.size) (named : Suffixed b)
    {n p : Nat} {s : PeLink.Section} (hs : b.sections[n]? = some s) (goes : s.parent b.leaders = some p) :
    p < b.sections.size ∧ ∃ i, out[n]? = some (some (.Associative i)) ∧ i.val = p := by
  have lt := (Array.getElem?_eq_some_iff.mp hs).1
  obtain ⟨si, rfl⟩ := read.section_ lt
  by_cases assoc : ∃ c q, s.comdat = some c ∧ c.selection = .associative q
  · obtain ⟨c, q, hc, is⟩ := assoc
    obtain ⟨sel, l, _, _⟩ := c
    cases is
    have : q = p := by simpa [PeLink.Section.parent, hc] using goes
    subst this
    obtain ⟨d, mem, e, five, _⟩ := read.groups _ s _ hs hc
    obtain ⟨five, detail⟩ := five q rfl
    obtain ⟨i, at_, iv, top⟩ := right.associated d mem five
    exact ⟨by omega, i, by rw [← e]; exact at_, by omega⟩
  · -- The name tells.
    have none_ : ∀ c, s.comdat = some c → ∀ q, c.selection ≠ .associative q := fun c hc q is => assoc ⟨c, q, hc, is⟩
    have by_name : Unled s ∧ (match s.name.splitOn "$" with
        | first :: rest => if [".pdata", ".xdata", ".eh_frame"].contains first then b.leaders["$".intercalate rest]? else none
        | [] => none) = some p := by
      unfold PeLink.Section.parent at goes
      split at goes
      · rename_i q _ _ _ hc
        exact absurd rfl (none_ _ hc q)
      · cases goes
      · rename_i no_leader
        split at goes
        · cases goes
        · rename_i yes
          refine ⟨⟨by simpa using yes, fun c hc => ⟨?_, none_ c hc⟩⟩, goes⟩
          obtain ⟨sel, l, _, _⟩ := c
          cases l with
          | none => rfl
          | some l => exact absurd hc (no_leader _ _ _ _)
    obtain ⟨unled, goes⟩ := by_name
    split at goes
    · rename_i first rest split_
      split at goes
      · rename_i mem
        have mem : first ∈ [".pdata", ".xdata", ".eh_frame"] := by simpa using mem
        rcases SplitDollar.split_first split_ with ⟨rfl, no⟩ | ⟨_, cut⟩
        · have same : s.name = first := by
            rw [SplitDollar.split_dollar, List.splitOnP_eq_singleton (fun x hx => by simp only [beq_eq_false_iff_ne]; rintro rfl; exact no hx)] at split_
            simpa using split_
          have := named.bare _ s hs unled (same ▸ mem)
          have goes : b.leaders[""]? = some p := goes
          rw [this] at goes; cases goes
        · have whole : s.name = (first ++ "$") ++ "$".intercalate rest := by
            apply String.ext
            rw [cut]
            simp only [String.toList_append, List.append_assoc]
            rfl
          have mem : first ++ "$" ∈ fragments := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
            rcases mem with rfl | rfl | rfl <;> decide
          obtain ⟨there, before⟩ := named.first _ s hs unled _ mem _ whole p goes
          obtain ⟨t, ht, called⟩ := read.names si s hs
          obtain ⟨f, gnu, is, hf, nodebug⟩ := fragment_name mem (called.trans whole)
          have title : ∀ k, Title object k (text ++ f) → (b.sections[k]?.map (·.name)) = some (".text$" ++ "$".intercalate rest) ∨ b.sections.size ≤ k := by
            rintro _ ⟨sk, u, rfl, hu, e⟩
            by_cases lt : sk.val < b.sections.size
            · obtain ⟨u', hu', called'⟩ := read.names sk _ (Array.getElem?_eq_getElem lt)
              cases ok_injective (hu.symm.trans hu')
              refine .inl ?_
              rw [Array.getElem?_eq_getElem lt, Option.map_some, ← called', e, ← hf]
              congr 1
              apply String.ext
              simp only [spelled, String.toList_ofList, List.map_append, String.toList_append]
              rfl
            · exact .inr (by omega)
          have first_ : First object out.length f p := by
            obtain ⟨sp, hsp, spn⟩ := Option.map_eq_some_iff.mp there
            have lp := (Array.getElem?_eq_some_iff.mp hsp).1
            refine ⟨by omega, ?_, fun k lt' h => ?_⟩
            · obtain ⟨sk, rfl⟩ := read.section_ lp
              obtain ⟨u, hu, called'⟩ := read.names sk sp hsp
              refine ⟨sk, u, rfl, hu, SpelledOrder.spelled_inj ?_⟩
              rw [called', spn, ← hf]
              apply String.ext
              simp only [spelled, String.toList_ofList, List.map_append, String.toList_append]
              rfl
            · rcases title k h with h | h
              · exact before k lt' h
              · omega
          have yes : is_comdat object si = ok true := by rw [read.flags si s hs]; simpa using unled.1
          refine ⟨by have := first_.1; omega, right.joins si t f gnu p (by omega) yes ht is nodebug (fun d mem e => ?_) first_⟩
          obtain ⟨s', c, hs', _, hc⟩ := read.comdats d mem
          rw [e] at hs'
          cases hs.symm.trans hs'
          obtain ⟨d', mem', e', _, no5⟩ := read.groups _ s c hs hc
          cases right.once d mem d' mem' (e.trans e'.symm)
          exact ⟨no5 (none_ c hc), fun c' led => read.unled d mem s (by rw [e]; exact hs) unled si t e.symm ht (functionOf.has is).1 (functionOf.has is).2 c' led⟩
      · cases goes
    · cases goes

#print axioms function_exact
#print axioms texts_exact
#print axioms settle_exact
#print axioms fragments_exact
#print axioms defined_exact
#print axioms roles_exact
#print axioms Right.none_
#print axioms Right.parent
end PeWalkRoles
