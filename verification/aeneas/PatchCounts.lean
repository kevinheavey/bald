import PatchLayout

/-! What a plan counted of an object's sections. -/
open Aeneas Aeneas.Std Result
namespace PatchCounts
open CacheImage CacheFields CacheWrites CacheEncode PatchRows PatchTables PatchWrite PatchSections PatchSnapshots PatchLayout bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

theorem fat {v : Std.Usize} (h : ¬ v.val ≤ Std.U32.max) : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok (.Err ()) := by
  simp only [core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from,core.num.tryFromUScalar]
  rw [ite_eq_right (show ¬ v.val ≤ UScalar.max .U32 by scalar_tac)]

theorem finish_add : ∀ (l : List (Option Bytes)) (p : Nat), p % 8 = 0 → finish p l = p + finish 0 l
  | [], p, _ => by simp [finish]
  | none :: l, p, h => finish_add l p h
  | some x :: l, p, h => by
    have m : ∀ n, up n % 8 = 0 := fun n => by unfold up; omega
    simp only [finish]
    rw [finish_add l _ (m _),finish_add l (up (0 + x.length)) (m _)]
    unfold up; omega

theorem first_whole (o : Option Bytes) : finish 0 [o] % 8 = 0 := by
  cases o
  · rfl
  · simp only [finish,up]; omega

/-- What the records of a section add to a blob. -/
theorem snapshot_len (data : Slice Std.U8) (s : Section) : ∃ o, snapshot_len_of s data = ok o ∧
    ∀ n, o = some n → Readable data s ∧ n.val = finish 0 [kept data s] := by
  rcases r : s.rela with _ | r'
  · refine ⟨some 0#usize,by unfold snapshot_len_of; simp only [r],?_⟩
    rintro n ⟨⟩
    exact ⟨fun span is => by rw [r] at is; simp at is,by unfold kept; rw [r]; simp [finish]⟩
  · have ask := asked s
    rcases c : keeps s with _ | _
    · rw [c] at ask
      refine ⟨some 0#usize,by unfold snapshot_len_of; follow [r,↓known ask,Bool.false_eq_true,↓reduceIte],?_⟩
      rintro n ⟨⟩
      exact ⟨fun span _ is => by rw [c] at is; simp at is,by unfold kept; simp [c,finish]⟩
    · rw [c] at ask
      by_cases can : ∀ span, r' = .File span → span.offset.val + span.len.val ≤ data.val.length
      · obtain ⟨v,got,vv⟩ := content_ok data r' can
        have k : kept data s = some v.val := by unfold kept; rw [r]; simp [c,vv]
        rw [k]
        have readable : Readable data s := fun span is _ => can span (by rw [r] at is; exact Option.some.inj is)
        by_cases small : v.len.val ≤ Std.U32.max
        · have thinned := thin small
          refine ⟨Std.Usize.checked_next_multiple_of v.len 8#usize,by unfold snapshot_len_of; follow [r,↓known ask,↓reduceIte,↓known got,↓known (some_try v),↓known thinned,ok_option,some_try],?_⟩
          intro n next
          exact ⟨readable,by rw [next_exact next]; simp [finish]⟩
        · have thinned := fat small
          exact ⟨none,by unfold snapshot_len_of; follow [r,↓known ask,↓reduceIte,↓known got,↓known (some_try v),↓known thinned,err_option,none_try],fun _ no => by simp at no⟩
      · obtain ⟨span,rfl,far⟩ : ∃ span, r' = .File span ∧ ¬ span.offset.val + span.len.val ≤ data.val.length := by simpa using can
        have got := outside data span far
        exact ⟨none,by unfold snapshot_len_of; follow [r,↓known ask,↓reduceIte,↓known got,none_try],fun _ no => by simp at no⟩

/-- What the counts of an object's sections say. -/
structure Counted (data : Slice Std.U8) (incremental : Bool) (l : List Section) (a b c d : Nat) (s : Sparse) : Prop where
  bodies : ∀ x ∈ l, x.body.len.val ≤ Std.U32.max
  sized : s.sized.val = a + (sizesOf l).length
  hashed : s.hashed.val = b + (hashesOf l).length
  windowed : s.relocated.val = c + (windowsOf l).length
  readable : incremental = true → ∀ x ∈ l, Readable data x
  snapshots : s.snapshot_len.val = d + if incremental then finish 0 (l.map (kept data)) else 0

private theorem flag_val (b : Bool) : ∃ i : Std.Usize, lift (core.convert.num.FromUsizeBool.from b) = ok i ∧ i.val = if b then 1 else 0 := by
  cases b <;> exact ⟨_,rfl,by simp [core.convert.num.FromUsizeBool.from]⟩

open core.iter.traits.iterator in
theorem counted (data : Slice Std.U8) (incremental : Bool) {i : core.slice.iter.Iter Section} {l : List Section} (items : (IteratorSliceIter Section).Yields i l) :
    ∀ (a b c d : Std.Usize), a.val + l.length ≤ Std.Usize.max → b.val + l.length ≤ Std.Usize.max → c.val + l.length ≤ Std.Usize.max →
      ∃ o, Sparse.of_loop i data incremental a b c d = ok o ∧ ∀ s, o = some s → Counted data incremental l a.val b.val c.val d.val s := by
  induction items with
  | nil stop =>
    intro a b c d _ _ _
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    refine ⟨some ⟨a,b,c,d⟩,by rw [Sparse.of_loop,loop.eq_1]; unfold Sparse.of_loop.body; follow [↓known stop],?_⟩
    rintro s ⟨⟩
    constructor <;> simp [sizesOf,hashesOf,windowsOf,finish]
  | @cons i j x l step _ ih =>
    intro a b c d r1 r2 r3
    have step : core.slice.iter.IteratorSliceIter.next i = ok (some x,j) := step
    simp only [List.length_cons] at r1 r2 r3
    have fails : ∀ o : Option Sparse, o = none → ∀ s, o = some s → Counted data incremental (x :: l) a.val b.val c.val d.val s := fun o no s is => by rw [no] at is; simp at is
    by_cases small : x.body.len.val ≤ Std.U32.max
    swap
    · have thinned := fat small
      refine ⟨none,?_,fails none rfl⟩
      rw [Sparse.of_loop,loop.eq_1]; unfold Sparse.of_loop.body; follow [↓known step,↓known thinned,err_option,none_try]
    have thinned := thin small
    have big : stores_size x.check = ok (stores x.check) := by cases x.check <;> rfl
    have same : bald_input_fingerprint.SectionCheck.Insts.CoreCmpPartialEqSectionCheck.eq x.check .Hashed = ok (isHashed x.check) := by
      unfold bald_input_fingerprint.SectionCheck.Insts.CoreCmpPartialEqSectionCheck.eq
      cases x.check <;> simp [isHashed,Discriminant.read_discriminant,bald_input_fingerprint.SectionCheck.read_discriminant]
    obtain ⟨n1,c1,v1⟩ := flag_val (stores x.check)
    obtain ⟨n2,c2,v2⟩ := flag_val (isHashed x.check)
    obtain ⟨n3,c3,v3⟩ := flag_val x.relocated
    have le1 : n1.val ≤ 1 := by rw [v1]; split <;> omega
    have le2 : n2.val ≤ 1 := by rw [v2]; split <;> omega
    have le3 : n3.val ≤ 1 := by rw [v3]; split <;> omega
    have s1 : (PatchSections.sizeOf x).length = n1.val := by rw [v1]; unfold PatchSections.sizeOf; split <;> rfl
    have s2 : (hashOf x).length = n2.val := by rw [v2]; unfold hashOf; split <;> rfl
    have s3 : (windowOf x).length = n3.val := by rw [v3]; unfold windowOf; split <;> rfl
    obtain ⟨a',p1,w1,av⟩ := Straight.plusSize a n1 (by omega)
    obtain ⟨b',p2,w2,bv⟩ := Straight.plusSize b n2 (by omega)
    obtain ⟨c',p3,w3,cv⟩ := Straight.plusSize c n3 (by omega)
    have w1 : lift (Std.Usize.wrapping_add a n1) = ok a' := congrArg ok w1
    have w2 : lift (Std.Usize.wrapping_add b n2) = ok b' := congrArg ok w2
    have w3 : lift (Std.Usize.wrapping_add c n3) = ok c' := congrArg ok w3
    have ns : sizesOf (x :: l) = PatchSections.sizeOf x ++ sizesOf l := rfl
    have nh : hashesOf (x :: l) = hashOf x ++ hashesOf l := rfl
    have nw : windowsOf (x :: l) = windowOf x ++ windowsOf l := rfl
    cases inc : incremental
    · subst inc
      obtain ⟨o,run,are⟩ := ih a' b' c' d (by omega) (by omega) (by omega)
      refine ⟨o,(round ?_).trans run,fun s is => ?_⟩
      · dsimp only
        unfold Sparse.of_loop.body
        follow [↓known step,↓known thinned,ok_option,↓known (some_try (UScalar.cast .U32 x.body.len)),↓known big,↓known same,↓known c1,↓known c2,↓known c3,↓known p1,↓known w1,↓known p2,↓known w2,↓known p3,↓known w3,
          Bool.false_eq_true,↓reduceIte]
      · have q := are s is
        have q1 := q.sized; have q2 := q.hashed; have q3 := q.windowed
        exact ⟨fun y mem => (List.mem_cons.mp mem).elim (· ▸ small) (q.bodies y),by rw [ns,List.length_append]; omega,by rw [nh,List.length_append]; omega,by rw [nw,List.length_append]; omega,
          fun no => by simp at no,by simpa using q.snapshots⟩
    · subst inc
      obtain ⟨o,len,are⟩ := snapshot_len data x
      cases o with
      | none =>
        refine ⟨none,?_,fails none rfl⟩
        rw [Sparse.of_loop,loop.eq_1]; unfold Sparse.of_loop.body
        follow [↓known step,↓known thinned,ok_option,↓known (some_try (UScalar.cast .U32 x.body.len)),↓known big,↓known same,↓known c1,↓known c2,↓known c3,↓known p1,↓known w1,↓known p2,↓known w2,↓known p3,↓known w3,
          ↓reduceIte,↓known len,none_try]
      | some n =>
        obtain ⟨readable,nv⟩ := are n rfl
        cases sum : Std.Usize.checked_add d n with
        | none =>
          have sum : lift (Std.Usize.checked_add d n) = ok none := congrArg ok sum
          refine ⟨none,?_,fails none rfl⟩
          rw [Sparse.of_loop,loop.eq_1]; unfold Sparse.of_loop.body
          follow [↓known step,↓known thinned,ok_option,↓known (some_try (UScalar.cast .U32 x.body.len)),↓known big,↓known same,↓known c1,↓known c2,↓known c3,↓known p1,↓known w1,↓known p2,↓known w2,↓known p3,↓known w3,
            ↓reduceIte,↓known len,↓known (some_try n),↓known sum,none_try]
        | some d' =>
          have dv := sum_exact sum
          have sum : lift (Std.Usize.checked_add d n) = ok (some d') := congrArg ok sum
          obtain ⟨o,run,are⟩ := ih a' b' c' d' (by omega) (by omega) (by omega)
          refine ⟨o,(round ?_).trans run,fun s is => ?_⟩
          · dsimp only
            unfold Sparse.of_loop.body
            follow [↓known step,↓known thinned,ok_option,↓known (some_try (UScalar.cast .U32 x.body.len)),↓known big,↓known same,↓known c1,↓known c2,↓known c3,↓known p1,↓known w1,↓known p2,↓known w2,↓known p3,↓known w3,
              ↓reduceIte,↓known len,↓known (some_try n),↓known sum,↓known (some_try d')]
          · have q := are s is
            have q1 := q.sized; have q2 := q.hashed; have q3 := q.windowed; have q4 := q.snapshots
            refine ⟨fun y mem => (List.mem_cons.mp mem).elim (· ▸ small) (q.bodies y),by rw [ns,List.length_append]; omega,by rw [nh,List.length_append]; omega,by rw [nw,List.length_append]; omega,
              fun _ y mem => (List.mem_cons.mp mem).elim (· ▸ readable) (q.readable rfl y),?_⟩
            simp only [↓reduceIte,List.map_cons] at q4 ⊢
            rw [finish_cons,finish_add (l.map (kept data)) (finish 0 [kept data x]) (first_whole _)]
            omega

#print axioms counted
