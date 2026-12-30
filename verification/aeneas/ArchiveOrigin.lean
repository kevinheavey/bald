import ArchiveThin

/-! **Members that a thin archive takes from another archive.** The header has their place in that one after a colon. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open CoreLink.Archive (step steps value ascii Digits Blank Short8 longName Inner value_digits)
open ArchiveFields ArchiveEntry
open ArchiveMembers hiding OneTable walk_ok Header Named Halfway
open ArchiveThin
open Stub (field)
namespace ArchiveOrigin
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def fold (l : List Nat) (n : Nat) : Nat := l.foldl (fun n c => 10*n+(c-48)) n

theorem fold_grows (l : List Nat) (n : Nat) : n ≤ fold l n := by
  induction l generalizing n with
  | nil => exact Nat.le_refl _
  | cons c l ih => exact Nat.le_trans (by omega) (ih (10*n+(c-48)))

/-- More digits don't make a number smaller. -/
theorem value_grows {ds rest : List Nat} (digits : ∀ c ∈ ds, 48 ≤ c ∧ c < 58) : fold ds 0 ≤ value (ds ++ rest) := by
  unfold value
  rw [List.takeWhile_append_of_pos (by intro c m; have := digits c m; simp; omega),List.foldl_append]
  exact fold_grows _ _

/-! Arithmetic of one round, with and without overflow checks. -/
macro "digit_step" sub:ident x:ident : tactic => `(tactic| first
  | (have total := UScalar.sub_equiv $x 48#u8
     rw [$sub:ident] at total
     simp at total
     omega)
  | (rw [← same $sub]
     simp only [Std.U8.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
     have e : (48#u8 : Std.U8).val = 48 := rfl
     rw [e,show UScalarTy.U8.numBits = 8 from rfl]
     omega))
theorem wide_ok {y : Std.U8} {z : Std.Usize} (wide : lift (UScalar.cast .Usize y) = ok z) : z.val = y.val := by
  rw [← same wide,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := y.hBounds; scalar_tac)
theorem times_ok {v w : Std.Usize} (h : lift (Std.Usize.checked_mul v 10#usize) = ok (some w)) : w.val = v.val * 10 := by
  have := Usize.checked_mul_bv_spec v 10#usize
  rw [same h] at this
  exact this.2.1
theorem times_none {v : Std.Usize} (h : lift (Std.Usize.checked_mul v 10#usize) = ok none) : Std.Usize.max < v.val * 10 := by
  have := Usize.checked_mul_bv_spec v 10#usize
  rw [same h] at this
  exact this
theorem plus_none {v w : Std.Usize} (h : lift (Std.Usize.checked_add v w) = ok none) : Std.Usize.max < v.val + w.val := by
  have := Usize.checked_add_bv_spec v w
  rw [same h] at this
  exact this

/-- Bald reads the digits at the start of a field, if there are any and the number fits. -/
theorem prefix_none {s : Slice Std.U8} (h : bald_ar.decimal_prefix s = ok none) {c0 : Nat} (head_ : (nums s.val)[0]? = some c0) (digit : 48 ≤ c0 ∧ c0 < 58) : Std.Usize.max < value (nums s.val) := by
  have split_ (k : Nat) : nums s.val = nums (s.val.take k) ++ nums (s.val.drop k) := by rw [← List.map_append,List.take_append_drop]
  unfold bald_ar.decimal_prefix bald_ar.decimal_prefix_loop at h
  refine loop_ok (Inv := fun x => x.2.val ≤ s.val.length ∧ (∀ y ∈ nums (s.val.take x.2.val), 48 ≤ y ∧ y < 58) ∧ x.1.val = fold (nums (s.val.take x.2.val)) 0)
    (left := fun x => s.val.length - x.2.val) (Post := fun o => o = none → Std.Usize.max < value (nums s.val)) ?_ ?_ _ _ ⟨Nat.zero_le _,by simp,by simp [fold]⟩ h rfl
  · rintro ⟨v,c⟩ ⟨v',c'⟩ ⟨low,digits,number⟩ run
    dsimp only at low digits number ⊢
    unfold bald_ar.decimal_prefix_loop.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · peel run with o e; cases same run
    have lt : c.val < s.val.length := lt
    peel run with x e1
    have x_ : s.val[c.val]? = some x := by
      unfold Slice.index_usize at e1
      split at e1
      · simp at e1
      · rename_i eq; cases same e1; simpa using eq
    peel run with b e2
    have b_ : b = decide (48 ≤ x.val ∧ x.val ≤ 57) := (same e2).symm
    rcases tested run with ⟨yes,run⟩ | ⟨_,run⟩
    rotate_left
    · peel run with o e; cases same run
    have digit : 48 ≤ x.val ∧ x.val ≤ 57 := by rw [b_] at yes; simpa using yes
    have number := number
    peel run with o1 m1
    peel run with cf t1
    rcases ParseRun.tried.mp t1 with ⟨w,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · exfalso; peel run with r back; cases same run
    try dsimp only at run
    peel run with y sub
    have y_ : y.val = x.val - 48 := by digit_step sub x
    peel run with z wide
    have z_ : z.val = y.val := wide_ok wide
    peel run with o2 m2
    peel run with cf1 t2
    rcases ParseRun.tried.mp t2 with ⟨u,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · exfalso; peel run with r back; cases same run
    peel run with c1 step
    cases same run
    have w_ := times_ok m1
    have u_ := added m2
    have c1_ : c'.val = c.val + 1 := by
      have : c'.val = c.val + (1#usize).val := by
        first
          | exact plus step
          | exact wrapped (m := Slice.len s) step (by show _ + 1 ≤ s.val.length; omega)
      exact this
    have grown : nums (s.val.take c'.val) = nums (s.val.take c.val) ++ [x.val] := by
      rw [c1_,List.take_add_one,x_]; simp [nums]
    refine ⟨⟨by omega,?_,?_⟩,by omega⟩
    · rw [grown]
      intro y m
      rcases List.mem_append.mp m with m | m
      · exact digits y m
      · obtain rfl := List.mem_singleton.mp m; omega
    · unfold fold at number ⊢
      rw [grown,List.foldl_append,← number]
      simp only [List.foldl_cons,List.foldl_nil]
      omega
  · rintro ⟨v,c⟩ o ⟨low,digits,number⟩ run rfl
    dsimp only at low digits number
    -- The end of the digits is behind the first one.
    have end_ {b : Bool} (b_ : b = (c != 0#usize)) (e : core.bool.Bool.then_some b (v,c) = ok none) : c.val = 0 := by
      unfold core.bool.Bool.then_some at e
      have e := same e
      split at e
      · cases e
      · rename_i no
        rw [b_,bne_iff_ne,not_not] at no
        rw [no]; rfl
    have more {x : Std.U8} (x_ : s.val[c.val]? = some x) (digit : 48 ≤ x.val ∧ x.val ≤ 57) : 10*v.val+(x.val-48) ≤ value (nums s.val) := by
      have grown : nums (s.val.take (c.val+1)) = nums (s.val.take c.val) ++ [x.val] := by
        rw [List.take_add_one,x_]; simp [nums]
      rw [split_ (c.val+1),number]
      have := value_grows (ds := nums (s.val.take (c.val+1))) (rest := nums (s.val.drop (c.val+1))) (by
        rw [grown]; intro y m
        rcases List.mem_append.mp m with m | m
        · exact digits y m
        · obtain rfl := List.mem_singleton.mp m; omega)
      refine Nat.le_trans (Nat.le_of_eq ?_) this
      rw [grown]
      unfold fold
      rw [List.foldl_append]; rfl
    unfold bald_ar.decimal_prefix_loop.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨ge,run⟩
    rotate_left
    · peel run with o e
      cases same run
      have zero := end_ rfl e
      have ge : ¬c.val < s.val.length := ge
      have := (List.getElem?_eq_some_iff.mp head_).1
      simp only [nums,List.length_map] at this
      omega
    have lt : c.val < s.val.length := lt
    peel run with x e1
    have x_ : s.val[c.val]? = some x := by
      unfold Slice.index_usize at e1
      split at e1
      · simp at e1
      · rename_i eq; cases same e1; simpa using eq
    peel run with b e2
    have b_ : b = decide (48 ≤ x.val ∧ x.val ≤ 57) := (same e2).symm
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    rotate_left
    · peel run with o e
      cases same run
      have zero := end_ rfl e
      rw [b_,decide_eq_true_eq] at no
      rw [zero] at x_
      rw [show (nums s.val)[0]? = some x.val by simp [nums,x_]] at head_
      cases head_
      omega
    have digit : 48 ≤ x.val ∧ x.val ≤ 57 := by rw [b_] at yes; simpa using yes
    have more := more x_ digit
    peel run with o1 m1
    peel run with cf t1
    rcases ParseRun.tried.mp t1 with ⟨w,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · have := times_none m1; omega
    try dsimp only at run
    peel run with y sub
    have y_ : y.val = x.val - 48 := by digit_step sub x
    peel run with z wide
    have z_ : z.val = y.val := wide_ok wide
    have w_ := times_ok m1
    peel run with o2 m2
    peel run with cf1 t2
    rcases ParseRun.tried.mp t2 with ⟨u,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · have := plus_none m2; omega
    peel run with c1 step
    cases same run
/-- The digits of a field with spaces behind them. -/
def Spaced (l : List Nat) : Prop := ∃ ds ws, l = ds ++ ws ∧ ds ≠ [] ∧ (∀ c ∈ ds, 48 ≤ c ∧ c < 58) ∧ ∀ c ∈ ws, c = 32

/-- Bald takes a number with spaces behind it, and nothing else. -/
theorem decimal_all {s : Slice Std.U8} {o} (h : bald_ar.decimal_field s = ok o) : (∀ v, o = some v → Spaced (nums s.val)) ∧ (o = none → Spaced (nums s.val) → Std.Usize.max < value (nums s.val)) := by
  unfold bald_ar.decimal_field at h
  peel h with o1 e1
  peel h with cf t1
  rcases ParseRun.tried.mp t1 with ⟨⟨w,c⟩,rfl,rfl⟩ | ⟨rfl,rfl⟩
  rotate_left
  · simp only [core.option.FromResidual.from_residual] at h
    cases same h
    refine ⟨fun v e => (by cases e),fun _ ⟨ds,ws,shape,some_,digits,_⟩ => ?_⟩
    cases ds with
    | nil => exact absurd rfl some_
    | cons c ds => exact prefix_none e1 (by rw [shape]; rfl) (digits c (by simp))
  try dsimp only at h
  obtain ⟨pos,le,digits,_,stop⟩ := prefix_ok e1 w c rfl
  peel h with r cut
  peel h with it e3
  cases same e3
  replace h := bind_ok.mp h
  obtain ⟨⟨b,u⟩,all,h⟩ := h
  try dsimp only at h
  rw [core.slice.iter.IteratorSliceIter.all_eq _ () (fun x => decide (x = 32#u8)) (fun _ => rfl)] at all
  have all := congrArg Prod.fst (same all)
  dsimp only at all
  have whole : nums s.val = nums (s.val.take c.val) ++ nums r.val := by rw [rest_ok cut,← List.map_append,List.take_append_drop]
  have spaces : b = true ↔ ∀ x ∈ nums r.val, x = 32 := by
    rw [← all]
    show (r.val.all fun x => decide (x = 32#u8)) = true ↔ _
    rw [List.all_eq_true]
    refine ⟨fun h x m => ?_,fun h x m => ?_⟩
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      have : y = 32#u8 := by simpa using h y my
      rw [this]; rfl
    · exact decide_eq_true (UScalar.eq_of_val_eq (h _ (List.mem_map_of_mem m)))
  unfold core.bool.Bool.then_some at h
  have h := same h
  have some_ : nums (s.val.take c.val) ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [nums] at this
    rcases this with e | e
    · omega
    · rw [e] at le; simp at le; omega
  split at h
  · rename_i yes
    subst h
    exact ⟨fun _ _ => ⟨_,_,whole,some_,digits,spaces.mp yes⟩,fun e => (by cases e)⟩
  · rename_i no
    subst h
    refine ⟨fun v e => (by cases e),fun _ ⟨ds,ws,shape,_,digits',blank⟩ => absurd (spaces.mpr ?_) no⟩
    -- Both split at the first byte that is no digit.
    have long : (nums (s.val.take c.val)).length = c.val := by simp [nums]; omega
    have : ds = nums (s.val.take c.val) := by
      have both := shape.symm.trans whole
      rcases List.append_eq_append_iff.mp both with ⟨a,a_,b_⟩ | ⟨a,a_,b_⟩
      · cases a with
        | nil => simpa using a_.symm
        | cons x a =>
          have d := digits x (by rw [a_]; simp)
          have := blank x (by rw [b_]; simp)
          omega
      · cases a with
        | nil => simpa using a_
        | cons x a =>
          refine absurd (digits' x (by rw [a_]; simp)) (stop x ?_)
          rw [whole,b_,← long]; simp
    rw [shape,this] at whole
    rw [← List.append_cancel_left whole]
    exact blank

theorem strip_one {f : Slice Std.U8} {x : Std.U8} {o} (h : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 1#usize) core.cmp.PartialEqU8 f (Std.Array.make 1#usize [x]) = ok o) :
    (∀ r, o = some r → f.val = x :: r.val) ∧ (o = none → ∀ r, f.val ≠ x :: r) := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Std.Array.make 1#usize [x]).to_slice rfl] at h
  have h := same h
  have one : (Std.Array.make 1#usize [x]).to_slice.length = 1 := by simp [Std.Array.to_slice]
  have mark : (Std.Array.make 1#usize [x]).to_slice.val = [x] := by simp [Std.Array.to_slice]
  rw [one,mark] at h
  split at h
  · rename_i yes
    subst h
    refine ⟨fun r e => ?_,fun e => (by cases e)⟩
    cases e
    show f.val = x :: (f.cutAt 1).2.val
    rw [show (f.cutAt 1).2.val = f.val.drop 1 by simp [Slice.cutAt]]
    conv => lhs; rw [← List.take_append_drop 1 f.val,yes]
    rfl
  · rename_i no
    subst h
    exact ⟨fun r e => (by cases e),fun _ r e => no (by rw [e]; rfl)⟩

/-- **Bald takes a member from another archive** where the Lean linker does, and from the same place. -/
theorem origin_ok {f : Slice Std.U8} {o} (h : bald_ar.nested_origin f = ok o) {inner} (lean : Inner (nums f.val) inner) :
    (∀ n, o = some n → inner = some n.val) ∧
    (∀ ds at_, nums f.val = 47 :: ds ++ 58 :: at_ → ds ≠ [] → (∀ c ∈ ds, 48 ≤ c ∧ c < 58) → Spaced at_ → value (ds ++ 58 :: at_) ≤ Std.Usize.max → value at_ ≤ Std.Usize.max → o.map (·.val) = inner) := by
  obtain ⟨_,lean⟩ := lean
  have clean {l : List Nat} (s : Spaced l) : 58 ∉ l := by
    obtain ⟨ds,ws,rfl,_,digits,blank⟩ := s
    intro m
    rcases List.mem_append.mp m with m | m
    · have := digits _ m; omega
    · have := blank _ m; omega
  unfold bald_ar.nested_origin at h
  peel h with o1 e1
  obtain ⟨yes1,no1⟩ := strip_one e1
  peel h with cf t1
  rcases ParseRun.tried.mp t1 with ⟨rest,rfl,rfl⟩ | ⟨rfl,rfl⟩
  rotate_left
  · simp only [core.option.FromResidual.from_residual] at h
    cases same h
    refine ⟨fun n e => (by cases e),fun ds at_ shape _ _ _ _ _ => ?_⟩
    exfalso
    obtain ⟨x,r,f_,x_,_⟩ := List.map_eq_cons_iff.mp (show f.val.map (·.val) = 47 :: (ds ++ 58 :: at_) from shape)
    exact no1 rfl r (by rw [f_,UScalar.eq_of_val_eq (show x.val = (47#u8 : Std.U8).val from x_)])
  have f_ := yes1 _ rfl
  have fn : nums f.val = 47 :: nums rest.val := by rw [f_]; rfl
  try dsimp only at h
  peel h with o2 e2
  peel h with cf2 t2
  rcases ParseRun.tried.mp t2 with ⟨⟨v,c⟩,rfl,rfl⟩ | ⟨rfl,rfl⟩
  rotate_left
  · simp only [core.option.FromResidual.from_residual] at h
    cases same h
    refine ⟨fun n e => (by cases e),fun ds at_ shape some_ digits _ small _ => ?_⟩
    exfalso
    have shape : nums rest.val = ds ++ 58 :: at_ := (List.cons.inj (fn.symm.trans shape)).2
    cases ds with
    | nil => exact some_ rfl
    | cons d ds =>
      have := prefix_none e2 (c0 := d) (by rw [shape]; rfl) (digits d (by simp))
      rw [shape] at this
      omega
  obtain ⟨pos,le,digits,_,stop⟩ := prefix_ok e2 v c rfl
  try dsimp only at h
  peel h with s cut
  have whole : nums rest.val = nums (rest.val.take c.val) ++ nums s.val := by rw [rest_ok cut,← List.map_append,List.take_append_drop]
  have long : (nums (rest.val.take c.val)).length = c.val := by simp [nums]; omega
  -- Bald's digits are the ones before the colon.
  have same_split {ds at_ : List Nat} (shape : nums f.val = 47 :: ds ++ 58 :: at_) (digits' : ∀ c ∈ ds, 48 ≤ c ∧ c < 58) : nums s.val = 58 :: at_ := by
    have both : ds ++ 58 :: at_ = nums (rest.val.take c.val) ++ nums s.val := (List.cons.inj (shape.symm.trans fn)).2.trans whole
    rcases List.append_eq_append_iff.mp both with ⟨a,a_,b_⟩ | ⟨a,a_,b_⟩
    · cases a with
      | nil => exact b_.symm
      | cons x a =>
        have d := digits x (by rw [a_]; simp)
        have := (List.cons.inj b_).1
        omega
    · cases a with
      | nil => exact b_
      | cons x a =>
        refine absurd (digits' x (by rw [a_]; simp)) (stop x ?_)
        rw [whole,b_,← long]; simp
  peel h with o3 e3
  obtain ⟨yes2,no2⟩ := strip_one e3
  peel h with cf3 t3
  rcases ParseRun.tried.mp t3 with ⟨tail,rfl,rfl⟩ | ⟨rfl,rfl⟩
  rotate_left
  · simp only [core.option.FromResidual.from_residual] at h
    cases same h
    refine ⟨fun n e => (by cases e),fun ds at_ shape _ digits' _ _ _ => ?_⟩
    exfalso
    obtain ⟨x,r,s_,x_,_⟩ := List.map_eq_cons_iff.mp (show s.val.map (·.val) = 58 :: at_ from same_split shape digits')
    exact no2 rfl r (by rw [s_,UScalar.eq_of_val_eq (show x.val = (58#u8 : Std.U8).val from x_)])
  have sn : nums s.val = 58 :: nums tail.val := by rw [yes2 _ rfl]; rfl
  try dsimp only at h
  obtain ⟨only_,none_⟩ := decimal_all h
  constructor
  · intro n e
    subst e
    obtain ⟨_,is⟩ := lean (nums (rest.val.take c.val)) (nums tail.val) (by rw [fn,whole,sn]; rfl) digits (clean (only_ n rfl))
    rw [is,(decimal_ok h).1]
  · intro ds at_ shape _ digits' spaced _ small
    have tail_ : nums tail.val = at_ := (List.cons.inj (sn.symm.trans (same_split shape digits'))).2
    obtain ⟨_,is⟩ := lean ds at_ shape digits' (clean spaced)
    cases o with
    | none =>
      have := none_ rfl (by rw [tail_]; exact spaced)
      rw [tail_] at this
      omega
    | some n => rw [is,← tail_,← (decimal_ok h).1]; rfl

/-- A name in the table is inside it. -/
theorem long_inside {t : ByteArray} {p : Nat} {title : String} (h : longName t p = .ok title) : p < t.size := by
  unfold longName at h
  by_contra no
  have : CoreLink.Archive.nameEnd t p = none := by unfold CoreLink.Archive.nameEnd; exact ite_eq_right no
  rw [this] at h
  cases h

/-- What both linkers say of the member at `m`, which Bald calls `r` and the Lean linker `e`, if the names are in `table`. -/
structure Same (d : List Std.U8) (table : List Std.U8) (m : Std.Usize × Std.Usize) (r : Member) (e : CoreLink.Archive.Entry) : Prop where
  place : e.offset = m.1.val
  outside : e.data = none
  /-- The path, if its line ends with a slash and a newline. -/
  path : OneTable d → (name16 d m.1.val)[0]? = some 47 → ∀ pre post, (nums table).drop (value ((name16 d m.1.val).drop 1)) = pre ++ 47 :: 10 :: post → (∀ c ∈ pre, c ≠ 10 ∧ c ≠ 0) →
    e.name.toList.map Char.toNat = pre ∧ nums r.name.val = pre
  /-- The other archive that has the member. -/
  origin : ∀ (f : Slice Std.U8) o, nums f.val = name16 d m.1.val → bald_ar.nested_origin f = ok o → ∀ n, o = some n → e.inner = some n.val
  /-- Bald knows it too, if only spaces follow the number. -/
  known : OneTable d → ∀ (f : Slice Std.U8) o, nums f.val = name16 d m.1.val → bald_ar.nested_origin f = ok o → ∀ ds at_, name16 d m.1.val = 47 :: ds ++ 58 :: at_ → ds ≠ [] → (∀ c ∈ ds, 48 ≤ c ∧ c < 58) →
    Spaced at_ → value at_ ≤ Std.Usize.max → o.map (·.val) = e.inner

/-- **Where a thin archive is read by both linkers, Bald has the Lean linker's
members, in the same order.** They come from the same files, and from the same
place there. No tool writes an index of BSD into a thin archive. -/
theorem thin_ok {d : Slice Std.U8} {short : Bool} {w} {found} (h : walk d true short = ok (.Ok w)) (lean : CoreLink.Archive.read (bytes d.val) = .ok found)
    (thin : CoreLink.Archive.isThin (bytes d.val) = true) (odd : ¬Short8 (name16 d.val 8)) (all : ∀ m ∈ w.members.val, ∃ r, member d m w.long_names = ok (.Ok r)) :
    List.Forall₂ (fun m e => ∃ r, member d m w.long_names = ok (.Ok r) ∧ Same d.val w.long_names.val m r e) w.members.val found := by
  unfold CoreLink.Archive.read at lean
  obtain ⟨_,_,lean⟩ := CoreLink.bind_ok.mp lean
  obtain ⟨es,lean,shape⟩ := CoreLink.bind_ok.mp lean
  cases shape
  rw [thin] at lean
  obtain ⟨xs,read,shape⟩ := CoreLink.bind_ok.mp lean
  obtain rfl : xs = es := List.reverse_injective (by injection shape)
  rcases walk_ok h read odd with ⟨names,same_⟩ | ⟨m,mem,bad⟩
  rotate_left
  · obtain ⟨r,run⟩ := all m mem
    exact absurd run (bad _ _)
  have := List.forall₂_iff_get.mp same_
  refine List.forall₂_iff_get.mpr ⟨this.1,fun i a b => ?_⟩
  obtain ⟨fits,place,outside,inner,_,told⟩ := this.2 i a b
  obtain ⟨r,run⟩ := all _ (List.get_mem _ ⟨i,a⟩)
  generalize w.members.val.get ⟨i,a⟩ = m at *
  generalize xs.reverse.get ⟨i,b⟩ = e at *
  have starts_ {f : Slice Std.U8} {o n} (f_ : nums f.val = name16 d.val m.1.val) (h : bald_ar.nested_origin f = ok o) (n_ : o = some n) : (name16 d.val m.1.val)[0]? = some 47 := by
    unfold bald_ar.nested_origin at h
    peel h with o1 e1
    peel h with cf t1
    rcases ParseRun.tried.mp t1 with ⟨rest,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [← f_,(strip_one e1).1 _ rfl]; rfl
    · simp only [core.option.FromResidual.from_residual] at h
      cases same h
      cases n_
  refine ⟨r,run,place,outside,fun one slash pre post shape plain => ?_,fun f o f_ h n n_ => ?_,fun one f o f_ h ds at_ shape some_ digits spaced small => ?_⟩
  · obtain ⟨_,line⟩ := told one slash
    exact ⟨CoreLink.Archive.long_told line (by rw [codes_bytes]; exact shape) plain,(member_ok (p := m.1) (size := m.2) fits run).long slash pre post shape fun m => (plain 10 m).1 rfl⟩
  · exact (origin_ok h (f_ ▸ inner (starts_ f_ h n_))).1 n n_
  · have slash : (name16 d.val m.1.val)[0]? = some 47 := by rw [shape]; rfl
    obtain ⟨_,line⟩ := told one slash
    have inside := long_inside line
    refine (origin_ok h (f_ ▸ inner slash)).2 ds at_ (f_.trans shape) some_ digits spaced ?_ small
    rw [shape] at inside
    have := w.long_names.property
    have inside : value (ds ++ 58 :: at_) < (bytes w.long_names.val).size := inside
    simp at inside
    omega
#print axioms origin_ok
#print axioms thin_ok
end ArchiveOrigin
