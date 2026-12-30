import ArchiveFields

/-! Whether Bald takes an entry of an archive for an index, a table of names or a member. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open Stub (field)
open CoreLink.Archive (value Blank Digits ascii)
open ArchiveFields
namespace ArchiveEntry
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem starts (s p : Slice Std.U8) {b} (h : core.slice.Slice.starts_with core.cmp.PartialEqU8 s p = ok b) : b = true ↔ nums p.val <+: nums s.val := by
  rw [core.slice.Slice.starts_with_u8] at h
  rw [← same h]
  exact List.isPrefixOf_iff_prefix

/-- The header at some place. -/
theorem header_ok {d : Slice Std.U8} {p : Std.Usize} {h} (run : bald_ar.Header.at d p = ok (.Ok h)) :
    p.val+60 ≤ d.val.length ∧ h.bytes.val = field d.val p.val 60 ∧ h.body_start.val = p.val+60 := by
  unfold bald_ar.Header.at at run
  peel run with o e1
  peel run with r e2
  peel run with cf tried
  rcases branched.mp tried with ⟨s,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · exact (residual run).elim
  obtain rfl := supplied e2
  obtain ⟨fits,s_⟩ := body_ok (n := 60#usize) e1
  have sixty : (60#usize : Std.Usize).val = 60 := rfl
  rw [sixty] at fits s_
  try dsimp only at run
  peel run with t e3
  peel run with b e4
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · cases same run
  peel run with q e5
  cases same run
  refine ⟨fits,s_,?_⟩
  have : q.val = p.val + (60#usize : Std.Usize).val := by
    first
      | exact plus e5
      | exact wrapped (m := Slice.len d) e5 (by show _ + 60 ≤ d.val.length; omega)
  exact this

theorem field_field (l : List Std.U8) (p N k n : Nat) (fits : k+n ≤ N) : field (field l p N) k n = field l (p+k) n := by
  simp only [field,List.drop_take,List.take_take,List.drop_drop]
  congr 1
  omega

theorem name_field_ok {h : bald_ar.Header} {s} (run : h.name_field = ok s) : s.val = h.bytes.val.take 16 := by
  unfold bald_ar.Header.name_field at run
  exact upto_ok run

theorem size_field_ok {h : bald_ar.Header} {s} (run : h.size_field = ok s) : s.val = field h.bytes.val 48 10 := by
  unfold bald_ar.Header.size_field at run
  exact (cut_ok run).2.2

/-! ## The names of indexes -/

def indexNames : List (List Nat) := [ascii "__.SYMDEF",ascii "__.SYMDEF SORTED",ascii "__.SYMDEF_64",ascii "__.SYMDEF_64 SORTED"]

theorem array_eq {N : Std.Usize} (s : Slice Std.U8) (a : Std.Array Std.U8 N) {b} (h : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok b) : b = true ↔ nums s.val = nums a.val := by
  have go : ∀ (x y : List Std.U8), x.length = y.length → List.allM (m := Result) (fun (p : Std.U8 × Std.U8) => core.cmp.PartialEqU8.eq p.1 p.2) (x.zip y) = ok (decide (x = y)) := by
    intro x
    induction x with
    | nil => intro y e; cases y <;> simp at e ⊢; rfl
    | cons a x ih =>
      intro y e
      cases y with
      | nil => simp at e
      | cons c y =>
        have e : x.length = y.length := by simpa using e
        rw [List.zip_cons_cons]
        unfold List.allM
        show (do let b ← ok (decide (a = c)); _) = _
        rw [ParseRun.bind_ok]
        refine ⟨_,rfl,?_⟩
        by_cases ac : a = c
        · subst ac
          rw [show decide (a = a) = true by simp]
          exact (ih y (by simpa using e)).trans (by simp)
        · simp [ac]; rfl
  unfold core.array.equality.SliceArray.eq at h
  split at h
  · rename_i long
    rw [go _ _ long] at h
    rw [← same h,decide_eq_true_iff]
    exact ⟨fun e => by rw [e],fun e => List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) e⟩
  · rename_i long
    rw [← same h]
    refine ⟨fun e => (by cases e),fun e => absurd ?_ long⟩
    simpa using congrArg List.length e

theorem index_name {s : Slice Std.U8} {b} (h : is_index_name s = ok b) : b = true ↔ nums s.val ∈ indexNames := by
  unfold is_index_name at h
  peel h with b1 e1
  have e1 := array_eq _ _ e1
  have n1 : nums (Std.Array.make 9#usize [95#u8,95#u8,46#u8,83#u8,89#u8,77#u8,68#u8,69#u8,70#u8]).val = ascii "__.SYMDEF" := by decide +kernel
  rw [n1] at e1
  rcases tested h with ⟨yes,h⟩ | ⟨no1,h⟩
  · rw [← same h,e1.mp yes]; simp [indexNames]
  peel h with b2 e2
  have e2 := array_eq _ _ e2
  have n2 : nums (Std.Array.make 16#usize [95#u8,95#u8,46#u8,83#u8,89#u8,77#u8,68#u8,69#u8,70#u8,32#u8,83#u8,79#u8,82#u8,84#u8,69#u8,68#u8]).val = ascii "__.SYMDEF SORTED" := by decide +kernel
  rw [n2] at e2
  rcases tested h with ⟨yes,h⟩ | ⟨no2,h⟩
  · rw [← same h,e2.mp yes]; simp [indexNames]
  peel h with b3 e3
  have e3 := array_eq _ _ e3
  have n3 : nums (Std.Array.make 12#usize [95#u8,95#u8,46#u8,83#u8,89#u8,77#u8,68#u8,69#u8,70#u8,95#u8,54#u8,52#u8]).val = ascii "__.SYMDEF_64" := by decide +kernel
  rw [n3] at e3
  rcases tested h with ⟨yes,h⟩ | ⟨no3,h⟩
  · rw [← same h,e3.mp yes]; simp [indexNames]
  have e4 := array_eq _ _ h
  have n4 : nums (Std.Array.make 19#usize [95#u8,95#u8,46#u8,83#u8,89#u8,77#u8,68#u8,69#u8,70#u8,95#u8,54#u8,52#u8,32#u8,83#u8,79#u8,82#u8,84#u8,69#u8,68#u8]).val = ascii "__.SYMDEF_64 SORTED" := by decide +kernel
  rw [n4] at e4
  rw [e4]
  have no1 := mt e1.mpr no1
  have no2 := mt e2.mpr no2
  have no3 := mt e3.mpr no3
  simp [indexNames,no1,no2,no3]

def upto (l : List Std.U8) : List Std.U8 := l.takeWhile (· ≠ 0#u8)

theorem before_ok {s t : Slice Std.U8} (h : before_zero s = ok t) : t.val = upto s.val := by
  unfold before_zero at h
  peel h with it e1
  cases same e1
  replace h := bind_ok.mp h
  obtain ⟨⟨o,u⟩,e2,h⟩ := h
  try dsimp only at h
  rw [core.slice.iter.IteratorSliceIter.position_eq _ () (fun x => decide (x = 0#u8)) (fun _ => rfl)] at e2
  peel h with n e3
  rw [upto_ok h,← same e3]
  have long : (upto s.val).length = s.val.findIdx (fun x => decide (x = 0#u8)) := by
    unfold upto
    induction s.val with
    | nil => rfl
    | cons b l ih =>
      rw [List.takeWhile_cons,List.findIdx_cons]
      by_cases h : b = 0#u8 <;> simp [h]
      simpa using ih
  have cut_ : s.val.take (upto s.val).length = upto s.val := List.prefix_iff_eq_take.mp (List.takeWhile_prefix _) |>.symm
  rw [← cut_]
  congr 1
  split at e2
  · cases same e2
    show _ = _
    rw [long]
    exact UScalar.ofNatCore_val_eq _
  · rename_i no
    cases same e2
    have le : (upto s.val).length ≤ s.val.length := (List.takeWhile_prefix _).length_le
    show s.val.length = _
    omega

/-! ## The kind of an entry -/

/-- Whether a name starts as BSD tools mark a longer one, and the rest. -/
theorem strip_ok {f : Slice Std.U8} {o} (h : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 3#usize) core.cmp.PartialEqU8 f (Std.Array.make 3#usize [35#u8,49#u8,47#u8]) = ok o) :
    (o = none → (nums f.val).take 3 ≠ ascii "#1/") ∧ ∀ r, o = some r → (nums f.val).take 3 = ascii "#1/" ∧ r.val = f.val.drop 3 := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.make 3#usize [35#u8,49#u8,47#u8]).to_slice rfl] at h
  have h := same h
  have mark : nums (Std.Array.make 3#usize [35#u8,49#u8,47#u8]).to_slice.val = ascii "#1/" := by decide +kernel
  have three : (Std.Array.make 3#usize [35#u8,49#u8,47#u8]).to_slice.length = 3 := by decide +kernel
  have same_ : f.val.take 3 = (Std.Array.make 3#usize [35#u8,49#u8,47#u8]).to_slice.val ↔ (nums f.val).take 3 = ascii "#1/" := by
    rw [← mark,← List.map_take]
    exact (List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq)).eq_iff.symm
  rw [three] at h
  split at h
  · rename_i yes
    subst h
    refine ⟨fun e => (by cases e),fun r e => ?_⟩
    cases e
    exact ⟨same_.mp yes,by simp [Slice.cutAt]⟩
  · rename_i no
    subst h
    exact ⟨fun _ => mt same_.mpr no,fun r e => (by cases e)⟩

/-- The length of a BSD name, as Bald reads it from the 16 bytes for a name. -/
theorem length_ok {f : Slice Std.U8} {o o1} (h : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 3#usize) core.cmp.PartialEqU8 f (Std.Array.make 3#usize [35#u8,49#u8,47#u8]) = ok o)
    (h1 : core.option.Option.and_then P.Insts.CoreOpsFunctionFnOnceTupleShared0SliceU8OptionUsize o bald_ar.decimal_field = ok o1) :
    (o = none → o1 = none ∧ (nums f.val).take 3 ≠ ascii "#1/") ∧ (∀ r, o = some r → (nums f.val).take 3 = ascii "#1/" ∧ r.val = f.val.drop 3 ∧ bald_ar.decimal_field r = ok o1) := by
  obtain ⟨a,b⟩ := strip_ok h
  cases o with
  | none => exact ⟨fun _ => ⟨(same h1).symm,a rfl⟩,fun r e => (by cases e)⟩
  | some r => exact ⟨fun e => (by cases e),fun _ e => (by cases e; exact ⟨(b _ rfl).1,(b _ rfl).2,h1⟩)⟩

/-- A name of the header that some tools take for an index. -/
def shortNames : List (List Nat) := [ascii "__.SYMDEF       ",ascii "__.SYMDEF/      ",ascii "__.SYMDEF SORTED"]

theorem magic : bald_ar.ARCHIVE_MAGIC.len = 8#usize := by unfold bald_ar.ARCHIVE_MAGIC; decide +kernel

structure Told (d : Slice Std.U8) (p : Std.Usize) (nm : List Nat) (start size : Std.Usize) (short : Bool) (b : Bool) : Prop where
  yes : b = true → ascii "/ " <+: nm ∨ ascii "/SYM64/" <+: nm ∨ (p.val = 8 ∧ ((nm.take 3 = ascii "#1/" ∧ ∃ (n : Std.Usize) (raw : Slice Std.U8), n.val = value (nm.drop 3) ∧ n.val ≤ size.val ∧ bald_ar.member_body d start n = ok (some raw) ∧ nums (upto raw.val) ∈ indexNames) ∨
    (∃ x ∈ shortNames, x <+: nm)))
  no : b = false → ¬ascii "/ " <+: nm ∧ ¬ascii "/SYM64/" <+: nm ∧ (p.val = 8 → nm.take 3 = ascii "#1/" → ∃ (r : Slice Std.U8) (o : Option Std.Usize), nums r.val = nm.drop 3 ∧ bald_ar.decimal_field r = ok o ∧
    ∀ n, o = some n → ∃ o', bald_ar.member_body d start n = ok o' ∧ ∀ raw, o' = some raw → n.val ≤ size.val → nums (upto raw.val) ∉ indexNames) ∧ (p.val = 8 → nm.take 3 ≠ ascii "#1/" → short = true → ∀ x ∈ shortNames, ¬x <+: nm)

theorem index_ok {d f : Slice Std.U8} {p start size : Std.Usize} {short b} (h : is_index d p f (start,size) short = ok b) : Told d p (nums f.val) start size short b := by
  unfold is_index at h
  try dsimp only at h
  peel h with s1 e1
  peel h with b1 e2
  have a1 := starts _ _ e2
  rw [show nums s1.val = ascii "/ " by rw [← same e1]; decide +kernel] at a1
  rcases tested h with ⟨yes,h⟩ | ⟨no1,h⟩
  · cases same h; exact ⟨fun _ => .inl (a1.mp yes),fun e => (by cases e)⟩
  peel h with s2 e3
  peel h with b2 e4
  have a2 := starts _ _ e4
  rw [show nums s2.val = ascii "/SYM64/" by rw [← same e3]; decide +kernel] at a2
  rcases tested h with ⟨yes,h⟩ | ⟨no2,h⟩
  · cases same h; exact ⟨fun _ => .inr (.inl (a2.mp yes)),fun e => (by cases e)⟩
  have no1 := mt a1.mpr no1
  have no2 := mt a2.mpr no2
  rw [magic] at h
  rcases tested h with ⟨far,h⟩ | ⟨here,h⟩
  · cases same h
    have far : p.val ≠ 8 := by
      rw [bne_iff_ne] at far
      exact fun e => far (UScalar.eq_of_val_eq e)
    exact ⟨fun e => (by cases e),fun _ => ⟨no1,no2,fun e => absurd e far,fun e => absurd e far⟩⟩
  have here : p.val = 8 := by
    rw [bne_iff_ne,not_not] at here
    rw [here]; rfl
  peel h with o e5
  peel h with o1 e6
  obtain ⟨none_,some_⟩ := length_ok e5 e6
  cases o with
  | none =>
    obtain ⟨rfl,other⟩ := none_ rfl
    try dsimp only at h
    rcases tested h with ⟨sh,h⟩ | ⟨sh,h⟩
    rotate_left
    · cases same h
      exact ⟨fun e => (by cases e),fun _ => ⟨no1,no2,fun _ e => absurd e other,fun _ _ e => absurd e sh⟩⟩
    peel h with s3 e7
    peel h with b3 e8
    have a3 := starts _ _ e8
    rw [show nums s3.val = ascii "__.SYMDEF       " by rw [← same e7]; decide +kernel] at a3
    rcases tested h with ⟨yes,h⟩ | ⟨no3,h⟩
    · cases same h; exact ⟨fun _ => .inr (.inr ⟨here,.inr ⟨_,by simp [shortNames],a3.mp yes⟩⟩),fun e => (by cases e)⟩
    peel h with s4 e9
    peel h with b4 e10
    have a4 := starts _ _ e10
    rw [show nums s4.val = ascii "__.SYMDEF/      " by rw [← same e9]; decide +kernel] at a4
    rcases tested h with ⟨yes,h⟩ | ⟨no4,h⟩
    · cases same h; exact ⟨fun _ => .inr (.inr ⟨here,.inr ⟨_,by simp [shortNames],a4.mp yes⟩⟩),fun e => (by cases e)⟩
    peel h with s5 e11
    have a5 := starts _ _ h
    rw [show nums s5.val = ascii "__.SYMDEF SORTED" by rw [← same e11]; decide +kernel] at a5
    refine ⟨fun e => .inr (.inr ⟨here,.inr ⟨_,by simp [shortNames],a5.mp e⟩⟩),fun e => ⟨no1,no2,fun _ e => absurd e other,fun _ _ _ x m => ?_⟩⟩
    simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact mt a3.mpr no3
    · exact mt a4.mpr no4
    · exact mt a5.mpr (by rw [e]; simp)
  | some r =>
    obtain ⟨bsd,r_,digits⟩ := some_ r rfl
    have r_n : nums r.val = (nums f.val).drop 3 := by rw [r_]; exact List.map_drop
    cases o1 with
    | none =>
      try dsimp only at h
      -- No such name begins like that of BSD tools.
      have none_ : ∀ x ∈ shortNames, ¬x <+: nums f.val := by
        intro x m ⟨t,e⟩
        rw [← e] at bsd
        simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at m
        rcases m with rfl | rfl | rfl <;> simp [ascii] at bsd
      have : b = false := by
        rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
        rotate_left
        · exact (same h).symm
        peel h with s3 e7
        peel h with b3 e8
        have a3 := starts _ _ e8
        rw [show nums s3.val = ascii "__.SYMDEF       " by rw [← same e7]; decide +kernel] at a3
        rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
        · exact absurd (a3.mp yes) (none_ _ (by simp [shortNames]))
        peel h with s4 e9
        peel h with b4 e10
        have a4 := starts _ _ e10
        rw [show nums s4.val = ascii "__.SYMDEF/      " by rw [← same e9]; decide +kernel] at a4
        rcases tested h with ⟨yes,_⟩ | ⟨_,h⟩
        · exact absurd (a4.mp yes) (none_ _ (by simp [shortNames]))
        peel h with s5 e11
        have a5 := starts _ _ h
        rw [show nums s5.val = ascii "__.SYMDEF SORTED" by rw [← same e11]; decide +kernel] at a5
        exact Bool.eq_false_iff.mpr (mt a5.mp (none_ _ (by simp [shortNames])))
      subst this
      exact ⟨fun e => (by cases e),fun _ => ⟨no1,no2,fun _ _ => ⟨r,_,r_n,digits,fun n e => (by cases e)⟩,fun _ e => absurd bsd e⟩⟩
    | some n =>
      try dsimp only at h
      have n_ := (decimal_ok digits).1
      rw [r_n] at n_
      peel h with o2 e7
      cases o2 with
      | none =>
        cases same h
        refine ⟨fun e => (by cases e),fun _ => ⟨no1,no2,fun _ _ => ⟨r,_,r_n,digits,fun m e => ?_⟩,fun _ e => absurd bsd e⟩⟩
        cases e
        exact ⟨_,e7,fun raw e => (by cases e)⟩
      | some raw =>
        try dsimp only at h
        rcases tested h with ⟨le,h⟩ | ⟨le,h⟩
        · peel h with t e8
          have named := index_name h
          rw [before_ok e8] at named
          refine ⟨fun e => .inr (.inr ⟨here,.inl ⟨bsd,n,raw,n_,le,e7,named.mp e⟩⟩),fun e => ⟨no1,no2,fun _ _ => ⟨r,_,r_n,digits,fun m e' => ?_⟩,fun _ e => absurd bsd e⟩⟩
          cases e'
          refine ⟨_,e7,fun raw' e' _ => ?_⟩
          cases e'
          exact mt named.mpr (by rw [e]; simp)
        · cases same h
          refine ⟨fun e => (by cases e),fun _ => ⟨no1,no2,fun _ _ => ⟨r,_,r_n,digits,fun m e' => ?_⟩,fun _ e => absurd bsd e⟩⟩
          cases e'
          exact ⟨_,e7,fun _ _ le' => absurd le' le⟩

#print axioms index_ok
end ArchiveEntry
