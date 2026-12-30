import ArchiveWalk
import ArchiveSteps
import ParseLoops
import LinkFields

/-! The numbers and names in the headers of archives. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open Stub (field)
open CoreLink.Archive (value value_digits Blank Digits ascii)
namespace ArchiveFields
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev nums (l : List Std.U8) : List Nat := l.map (·.val)

theorem codes_bytes (l : List Std.U8) : CoreLink.Archive.codes (bytes l) = nums l := by
  unfold CoreLink.Archive.codes bytes nums
  simp only [List.data_toByteArray,List.map_map]
  rfl

theorem slice_bytes (d : List Std.U8) (p n : Nat) : CoreLink.Archive.slice (bytes d) p n = nums (field d p n) := by
  unfold CoreLink.Archive.slice
  rw [LinkFields.bytes_extract,codes_bytes]

theorem field_length {d : List Std.U8} {p n : Nat} (fits : p+n ≤ d.length) : (field d p n).length = n := by simp [field]; omega

theorem cut_ok {d s : Slice Std.U8} {a z : Std.Usize} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,z⟩ = ok s) :
    a.val ≤ z.val ∧ z.val ≤ d.val.length ∧ s.val = field d.val a.val (z.val - a.val) := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i le
    obtain rfl := same h
    exact ⟨le.1,le.2,by simp [field,List.slice]⟩
  · exact (failed h).elim

theorem rest_ok {d s : Slice Std.U8} {a : Std.Usize} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) d ⟨a⟩ = ok s) : s.val = d.val.drop a.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · cases same h; simp
  · exact (failed h).elim

theorem upto_ok {d s : Slice Std.U8} {a : Std.Usize} (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d ⟨a⟩ = ok s) : s.val = d.val.take a.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at h
  split at h
  · cases same h; simp [List.slice]
  · exact (failed h).elim

/-- A part of the archive, if it lies inside. -/
theorem body_ok {d s : Slice Std.U8} {p n : Std.Usize} (h : bald_ar.member_body d p n = ok (some s)) : p.val + n.val ≤ d.val.length ∧ s.val = field d.val p.val n.val := by
  unfold bald_ar.member_body bald_binary_read.slice bald_binary_read.range_end at h
  peel h with o stop
  pick h with e is
  subst is
  peel stop with x total
  cases x with
  | none => simp [core.option.Option.filter] at stop
  | some x =>
  simp only [core.option.Option.filter] at stop
  peel stop with b test
  have test : b = decide (x.val ≤ d.val.length) := by
    simpa [bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
      bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,eq_comm] using test
  subst test
  split at stop
  rotate_left
  · cases same stop
  cases same stop
  peel h with t cut
  cases same h
  obtain ⟨_,le,eq⟩ := cut_ok cut
  rw [added total] at le eq
  exact ⟨le,by rw [eq]; congr 1; omega⟩

/-- If it doesn't, there is none. -/
theorem no_body {d : Slice Std.U8} {p n : Std.Usize} (h : bald_ar.member_body d p n = ok none) : d.val.length < p.val + n.val := by
  unfold bald_ar.member_body bald_binary_read.slice bald_binary_read.range_end at h
  peel h with o stop
  peel h with cf tried
  rcases ParseRun.tried.mp tried with ⟨x,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · peel h with t cut; cases same h
  peel stop with x total
  have spec := Usize.checked_add_bv_spec p n
  rw [same total] at spec
  have top := d.property
  cases x with
  | none => scalar_tac
  | some x =>
    simp only [core.option.Option.filter] at stop
    peel stop with b test
    have test : b = decide (x.val ≤ d.val.length) := by
      simpa [bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,eq_comm] using test
    subst test
    split at stop
    · cases same stop
    · rename_i no
      have no : ¬x.val ≤ d.val.length := by simpa using no
      have := spec.2.1
      omega

theorem even_ok (t : Std.Usize) : (t &&& ~~~1#usize).val = t.val - t.val % 2 := by
  have bits (w : Nat) (x : BitVec w) : (x &&& ~~~(BitVec.ofNat w 1)).toNat = x.toNat - x.toNat % 2 := by
    have e : x &&& ~~~(BitVec.ofNat w 1) = (x >>> 1) <<< 1 := by
      ext i h
      cases i with
      | zero => simp
      | succ i => simp; rw [Nat.add_comm 1]; exact (BitVec.getLsbD_eq_getElem h).symm
    rw [e,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have one : (1#usize : Std.Usize).bv = BitVec.ofNat _ 1 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    refine (Nat.mod_eq_of_lt ?_).symm
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  have whole : (t &&& ~~~1#usize).bv = t.bv &&& ~~~(BitVec.ofNat System.Platform.numBits 1) := congrArg (fun x => t.bv &&& ~~~x) one
  exact (congrArg BitVec.toNat whole).trans (bits _ t.bv)

theorem next_ok {p n q : Std.Usize} (h : bald_ar.next_member p n = ok (some q)) : q.val = p.val + n.val + (p.val+n.val) % 2 := by
  unfold bald_ar.next_member at h
  peel h with o total
  pick h with s is
  subst is
  have s_ := added total
  unfold bald_ar.align2 at h
  peel h with o1 total1
  cases o1 with
  | none => cases same h
  | some t =>
  have t_ := added total1
  simp only [core.option.Option.map,bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once] at h
  peel h with r run
  cases same h
  peel run with m e
  cases same e
  rw [← same run]
  have and_ := even_ok t
  rw [and_,t_,s_]
  have one : (1#usize : Std.Usize).val = 1 := rfl
  omega

/-! ## Digits -/

/-- The digits at the start of a field. -/
theorem prefix_ok {s : Slice Std.U8} {o} (h : bald_ar.decimal_prefix s = ok o) :
    ∀ v c, o = some (v,c) → 0 < c.val ∧ c.val ≤ s.val.length ∧ (∀ x ∈ nums (s.val.take c.val), 48 ≤ x ∧ x < 58) ∧ v.val = (nums (s.val.take c.val)).foldl (fun n c => 10*n+(c-48)) 0 ∧ ∀ x, (nums s.val)[c.val]? = some x → ¬(48 ≤ x ∧ x < 58) := by
  unfold bald_ar.decimal_prefix bald_ar.decimal_prefix_loop at h
  refine loop_ok (Inv := fun x => x.2.val ≤ s.val.length ∧ (∀ y ∈ nums (s.val.take x.2.val), 48 ≤ y ∧ y < 58) ∧ x.1.val = (nums (s.val.take x.2.val)).foldl (fun n c => 10*n+(c-48)) 0)
    (left := fun x => s.val.length - x.2.val) (Post := fun o => ∀ v c, o = some (v,c) → 0 < c.val ∧ c.val ≤ s.val.length ∧ (∀ x ∈ nums (s.val.take c.val), 48 ≤ x ∧ x < 58) ∧ v.val = (nums (s.val.take c.val)).foldl (fun n c => 10*n+(c-48)) 0 ∧ ∀ x, (nums s.val)[c.val]? = some x → ¬(48 ≤ x ∧ x < 58)) ?_ ?_ _ _ ⟨Nat.zero_le _,by simp,by simp⟩ h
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
    peel run with o1 m1
    peel run with cf t1
    rcases ParseRun.tried.mp t1 with ⟨w,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · exfalso; peel run with r back; cases same run
    try dsimp only at run
    peel run with y sub
    have y_ : y.val = x.val - 48 := by
      first
        | (have total := UScalar.sub_equiv x 48#u8
           rw [sub] at total
           simp at total
           omega)
        | (rw [← same sub]
           simp only [Std.U8.wrapping_sub,UScalar.wrapping_sub_val_eq,UScalar.size_def]
           have e : (48#u8 : Std.U8).val = 48 := rfl
           rw [e,show UScalarTy.U8.numBits = 8 from rfl]
           omega)
    peel run with z wide
    have z_ : z.val = y.val := by
      rw [← same wide,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := y.hBounds; scalar_tac)
    peel run with o2 m2
    peel run with cf1 t2
    rcases ParseRun.tried.mp t2 with ⟨u,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · exfalso; peel run with r back; cases same run
    peel run with c1 step
    cases same run
    have w_ : w.val = v.val * 10 := by
      have := Usize.checked_mul_bv_spec v 10#usize
      rw [same m1] at this
      exact this.2.1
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
    · rw [grown,List.foldl_append,← number]
      simp only [List.foldl_cons,List.foldl_nil]
      omega
  · rintro ⟨v,c⟩ o ⟨low,digits,number⟩ run v' c' rfl
    dsimp only at low digits number
    have last {b : Bool} (b_ : b = (c != 0#usize)) (e : core.bool.Bool.then_some b (v,c) = ok (some (v',c'))) : v' = v ∧ c' = c ∧ 0 < c.val := by
      unfold core.bool.Bool.then_some at e
      have e := same e
      split at e
      · rename_i yes
        cases e
        refine ⟨rfl,rfl,?_⟩
        rw [b_,bne_iff_ne] at yes
        by_contra no
        exact yes (UScalar.eq_of_val_eq (by show c.val = 0; omega))
      · cases e
    unfold bald_ar.decimal_prefix_loop.body at run
    try dsimp only at run
    rcases tested run with ⟨lt,run⟩ | ⟨ge,run⟩
    rotate_left
    · peel run with o e
      cases same run
      obtain ⟨rfl,rfl,pos⟩ := last rfl e
      have ge : ¬c'.val < s.val.length := ge
      exact ⟨pos,low,digits,number,fun x h => absurd (List.getElem?_eq_some_iff.mp h).1 (by simpa [nums] using ge)⟩
    peel run with x e1
    peel run with b e2
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    rotate_left
    · peel run with o e
      cases same run
      obtain ⟨rfl,rfl,pos⟩ := last rfl e
      have x_ : s.val[c'.val]? = some x := by
        unfold Slice.index_usize at e1
        split at e1
        · simp at e1
        · rename_i eq; cases same e1; simpa using eq
      have b_ : b = decide (48 ≤ x.val ∧ x.val ≤ 57) := (same e2).symm
      rw [b_,decide_eq_true_eq] at no
      refine ⟨pos,low,digits,number,fun y h => ?_⟩
      rw [show (nums s.val)[c'.val]? = some x.val by simp [nums,x_]] at h
      cases h; omega
    exfalso
    peel run with o1 m1
    peel run with cf t1
    rcases ParseRun.tried.mp t1 with ⟨w,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · peel run with r back
      cases same run
      simp [core.option.FromResidual.from_residual] at back
    try dsimp only at run
    peel run with y sub
    peel run with z wide
    peel run with o2 m2
    peel run with cf1 t2
    rcases ParseRun.tried.mp t2 with ⟨u,rfl,rfl⟩ | ⟨rfl,rfl⟩
    rotate_left
    · peel run with r back
      cases same run
      simp [core.option.FromResidual.from_residual] at back
    peel run with c1 step
    cases same run

/-- **A number in a header,** which only spaces follow, is the one that the Lean linker reads. -/
theorem decimal_ok {s : Slice Std.U8} {v} (h : bald_ar.decimal_field s = ok (some v)) : v.val = value (nums s.val) ∧ ∃ c, (nums s.val).head? = some c ∧ 48 ≤ c ∧ c < 58 := by
  unfold bald_ar.decimal_field at h
  peel h with o e1
  pick h with p e2
  obtain ⟨w,c⟩ := p
  obtain ⟨pos,le,digits,number,_⟩ := prefix_ok e1 w c e2
  peel h with r cut
  peel h with it e3
  cases same e3
  replace h := bind_ok.mp h
  obtain ⟨⟨b,u⟩,all,h⟩ := h
  try dsimp only at h
  rw [core.slice.iter.IteratorSliceIter.all_eq _ () (fun x => decide (x = 32#u8)) (fun _ => rfl)] at all
  unfold core.bool.Bool.then_some at h
  have h := same h
  split at h
  rotate_left
  · cases h
  cases h
  rename_i yes
  have all := same all
  have blank : Blank (nums r.val) := by
    intro x m
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have : (r.val.all fun x => decide (x = 32#u8)) = true := (congrArg Prod.fst all).trans yes
    have := List.all_eq_true.mp this y my
    have : y = 32#u8 := by simpa using this
    subst this; exact .inl rfl
  have whole : nums s.val = nums (s.val.take c.val) ++ nums r.val := by rw [rest_ok cut,← List.map_append,List.take_append_drop]
  refine ⟨by rw [whole,value_digits digits blank]; exact number,?_⟩
  cases e : s.val with
  | nil => rw [e] at le; simp at le; omega
  | cons a l =>
    refine ⟨a.val,by simp [nums],digits a.val ?_⟩
    obtain ⟨n,hn⟩ : ∃ n, c.val = n+1 := ⟨c.val-1,by omega⟩
    rw [e,hn]; simp [nums]

#print axioms decimal_ok
#print axioms next_ok
end ArchiveFields
