import PageRuns
import ScanOn

/-! The PDB writer's page size is the first supported one whose directory fits the page that lists it, and whose file, as the
page allocator lays it out, is within LLVM's bound. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pdb_msf_write PageRuns
namespace PageFormat
set_option linter.unusedSimpArgs false

/-- The pages that `n` bytes take. -/
def up (n b : Nat) : Nat := (n + b - 1) / b

/-- The pages of the streams, and of a directory with a word for the count, for each size and for each page. -/
def data (sizes : List Nat) (b : Nat) : Nat := (sizes.map (up · b)).sum
def directory (sizes : List Nat) (b : Nat) : Nat := up (4 + 4 * sizes.length + 4 * data sizes b) b

/-- The directory's own page numbers fit a page, and all pages from the fourth on, without the free-page maps, stay within the bound. -/
def Fits (sizes : List Nat) (f : Nat × Nat) : Prop :=
  4 * directory sizes f.1 ≤ f.1 ∧ cursor f.1 4 (data sizes f.1 + directory sizes f.1) * f.1 ≤ f.2

instance (sizes : List Nat) (f : Nat × Nat) : Decidable (Fits sizes f) := inferInstanceAs (Decidable (_ ∧ _))

/-- The page sizes, with LLVM's bounds for them. -/
def formats : List (Nat × Nat) := [(4096,2^32-1),(8192,2*(2^32-1)),(16384,3*(2^32-1)),(32768,4*(2^32-1))]

private theorem cursor_snoc (size p n : Nat) : cursor size p (n+1) = skip size (cursor size p n) + 1 := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => rw [cursor,ih (skip size p + 1)]; rfl

/-- Each `size - 2` pages after the first four pass one more pair of free-page maps. -/
theorem cursor_closed {size : Nat} (wide : 8 ≤ size) (n : Nat) : cursor size 4 n = 4 + n + 2 * (n / (size - 2)) := by
  have main : ∀ n, ∃ q r, r < size - 2 ∧ n = q * (size - 2) + r ∧ cursor size 4 n = 4 + q * size + r := by
    intro n
    induction n with
    | zero => exact ⟨0,0,by omega,by omega,by simp [cursor]⟩
    | succ n ih =>
      obtain ⟨q,r,lt,is,c⟩ := ih
      rw [cursor_snoc,c]
      have rem : (4 + q * size + r) % size = (4 + r) % size := by
        rw [show 4 + q * size + r = (4 + r) + q * size by omega,Nat.add_mul_mod_self_right]
      have grow : (q+1) * size = q * size + size := by ring
      have grow' : (q+1) * (size-2) = q * (size-2) + (size-2) := by ring
      by_cases last : r + 1 = size - 2
      · have : (4 + r) % size = 1 := by
          rw [show 4 + r = 1 + size by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
        exact ⟨q+1,0,by omega,by omega,by unfold skip; rw [rem,ite_eq_left this]; omega⟩
      · refine ⟨q,r+1,by omega,by omega,?_⟩
        unfold skip
        by_cases top : 4 + r < size
        · rw [rem,Nat.mod_eq_of_lt top,ite_eq_right (by omega),ite_eq_right (by omega)]; omega
        · have : (4 + r) % size = 0 := by rw [show 4 + r = size by omega,Nat.mod_self]
          rw [rem,this,ite_eq_right (by omega),ite_eq_right (by omega)]; omega
  obtain ⟨q,r,lt,is,c⟩ := main n
  have div : n / (size - 2) = q := by
    rw [is,Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt,Nat.add_zero]
  have : q * size = q * (size - 2) + 2 * q := by
    obtain ⟨k,rfl⟩ : ∃ k, size = k + 2 := ⟨size-2,by omega⟩
    simp only [Nat.add_sub_cancel]; ring
  rw [c,div]; omega

private theorem ceil {t} (x y : UScalar t) (h : y.val ≠ 0) : ∃ z, UScalar.div_ceil x y = ok z ∧ z.val = up x.val y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (UScalar.div_ceil.spec x y h)
  exact ⟨z,run,by rw [is,Nat.ceilDiv_eq_add_pred_div]; rfl⟩

private theorem up_mul (n : Nat) {b : Nat} (h : 0 < b) : n ≤ up n b * b ∧ up n b * b ≤ n + b - 1 := by
  refine ⟨?_,Nat.div_mul_le_self _ _⟩
  have := Nat.lt_div_mul_add (a := n + b - 1) h
  unfold up; omega

/-- A size under 4 GiB takes at most 2^21 pages. -/
private theorem up_small {n b : Nat} (h : n < 2^32) (lo : 4096 ≤ b) (hi : b ≤ 32768) : up n b ≤ 2^21 := by
  have := (up_mul n (b := b) (by omega)).2
  have := Nat.mul_le_mul_left (up n b) lo
  omega

private theorem data_small (l : List Nat) {b : Nat} (small : ∀ n ∈ l, n < 2^32) (lo : 4096 ≤ b) (hi : b ≤ 32768) :
    data l b ≤ l.length * 2^21 := by
  induction l with
  | nil => simp [data]
  | cons n l ih =>
    have := ih (fun m h => small m (List.mem_cons_of_mem _ h))
    have := up_small (small n (List.mem_cons_self ..)) lo hi
    simp only [data,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

abbrev add := write.select_format.closure_1.Insts.CoreOpsFunctionFnMutPairU64Shared1UsizeResultU64Shared2Str

/-- The checked sum of the streams' pages. -/
private theorem total (s : Slice Std.Usize) (b : Std.Usize) (pos : b.val ≠ 0) (n : Nat) : ∀ (i : Nat) (acc : Std.U64), s.val.length - i = n →
    acc.val + data ((s.val.drop i).map (·.val)) b.val ≤ Std.U64.max →
    ∃ r j, core.iter.traits.iterator.Iterator.try_fold.default (core.iter.traits.iterator.IteratorSliceIter Std.Usize) add
        (core.ops.try_trait.TryResult Std.U64 Str) ⟨s,i⟩ acc b = ok (.Ok r,j) ∧ r.val = acc.val + data ((s.val.drop i).map (·.val)) b.val := by
  induction n with
  | zero =>
    intro i acc left _
    refine ⟨acc,⟨s,i⟩,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp [data]⟩
    unfold core.iter.traits.iterator.Iterator.try_fold.default
    rw [loop.eq_def]
    simp [core.slice.iter.IteratorSliceIter.next,show ¬ i < s.val.length by omega,core.result.TryResult.from_output]
  | succ n ih =>
    intro i acc left room
    have lt : i < s.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i],⟨s,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      rfl
    rw [List.drop_eq_getElem_cons lt] at room ⊢
    simp only [List.map_cons,data,List.sum_cons] at room ⊢
    obtain ⟨z,div,zv⟩ := ceil s.val[i] b pos
    have wide : (UScalar.cast .U64 z).val = z.val := by simp
    have spec := U64.checked_add_bv_spec acc (UScalar.cast .U64 z)
    cases o : U64.checked_add acc (UScalar.cast .U64 z) with
    | none => rw [o] at spec; dsimp at spec; omega
    | some a =>
      rw [o] at spec
      have av : a.val = acc.val + z.val := by rw [← wide]; exact spec.2.1
      obtain ⟨r,j,go,is⟩ := ih (i+1) a (by omega) (by unfold data; omega)
      refine ⟨r,j,?_,by rw [is]; unfold data; omega⟩
      have call : write.select_format.closure_1.Insts.CoreOpsFunctionFnMutPairU64Shared1UsizeResultU64Shared2Str.call_mut b (acc,s.val[i]) = ok (.Ok a,b) := by
        simp only [write.select_format.closure_1.Insts.CoreOpsFunctionFnMutPairU64Shared1UsizeResultU64Shared2Str.call_mut,
          core.num.Usize.div_ceil,div,o,lift,bind_ok,bind_tc_ok,uncurry,core.option.Option.ok_or]
      refine Eq.trans ?_ go
      unfold core.iter.traits.iterator.Iterator.try_fold.default
      rw [loop.eq_def]
      simp only [next,call,bind_ok,bind_tc_ok,uncurry,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch]

/-- One page size: chosen if all fits, and else the next one is tried. -/
private theorem step (s : Slice Std.Usize) (small : ∀ n ∈ s.val.map (·.val), n < 2^32) (few : s.val.length < 2^32) (b : Std.Usize) (m : Std.U64)
    (lo : 4096 ≤ b.val) (hi : b.val ≤ 32768) (rest : List (Std.Usize × Std.U64)) :
    write.select_format_loop.body s ⟨(b,m)::rest⟩ = ok (if Fits (s.val.map (·.val)) (b.val,m.val) then done (.Ok b) else cont ⟨rest⟩) := by
  have mx : Std.U64.max = 2 ^ 64 - 1 := by rw [U64.max_eq]; norm_num
  have ds := data_small _ small lo hi
  rw [List.length_map] at ds
  obtain ⟨d,j,sum,dv⟩ := total s b (by omega) _ 0 0#u64 rfl (by simp only [List.drop_zero]; simp; omega)
  have dv : d.val = data (s.val.map (·.val)) b.val := by simpa using dv
  have cb : (UScalar.cast .U64 b).val = b.val := by simp
  have cl : (UScalar.cast .U64 (Slice.len s)).val = s.val.length := by simp
  have four : (4#u64 : Std.U64).val = 4 := rfl
  have two : (2#u64 : Std.U64).val = 2 := rfl
  obtain ⟨i3,r3,w3,v3⟩ := Straight.times64 (UScalar.cast .U64 (Slice.len s)) 4#u64 (by rw [four]; omega)
  rw [four] at v3
  obtain ⟨i4,r4,w4,v4⟩ := Straight.plus64 4#u64 i3 (by rw [four]; omega)
  rw [four] at v4
  obtain ⟨i5,r5,w5,v5⟩ := Straight.times64 d 4#u64 (by rw [four]; omega)
  rw [four] at v5
  obtain ⟨size,r6,w6,v6⟩ := Straight.plus64 i4 i5 (by omega)
  obtain ⟨dir,rd,vd⟩ := ceil size (UScalar.cast .U64 b) (by omega)
  have vd : dir.val = directory (s.val.map (·.val)) b.val := by
    rw [vd,cb,v6,v4,v5,v3,cl,dv]; unfold directory
    rw [List.length_map]; congr 1; omega
  obtain ⟨i8,r8,v8⟩ := UScalar.div_spec (UScalar.cast .U64 b) (y := 4#u64) (by decide)
  rw [cb,four] at v8
  by_cases tall : dir.val > i8.val
  · rw [ite_eq_right (by unfold Fits; dsimp only; omega)]
    simp only [write.select_format_loop.body,core.array.iter.IntoIter.next,core.slice.Slice.iter,bind_ok,bind_tc_ok,uncurry,sum,core.result.TryResult.branch,
      core.result.Result.Insts.CoreOpsTry.branch,lift,core.num.U64.div_ceil,r3,w3,r4,w4,r5,w5,r6,w6,rd,r8]
    rw [ite_eq_left (show dir > i8 from tall)]
  · have dm := (up_mul (4 + 4 * (s.val.map (·.val)).length + 4 * data (s.val.map (·.val)) b.val) (b := b.val) (by omega)).1
    change _ ≤ directory (s.val.map (·.val)) b.val * b.val at dm
    have dirs : directory (s.val.map (·.val)) b.val ≤ 8192 := by omega
    have : directory (s.val.map (·.val)) b.val * b.val ≤ 8192 * 32768 := Nat.mul_le_mul dirs hi
    obtain ⟨pay,r9,w9,v9⟩ := Straight.plus64 d dir (by omega)
    obtain ⟨use,ru,wu,vu⟩ := Straight.minus64 (UScalar.cast .U64 b) 2#u64 (by omega)
    obtain ⟨ex,re,ve⟩ := UScalar.div_spec pay (y := use) (by omega)
    have le : ex.val ≤ pay.val := by rw [ve]; exact Nat.div_le_self _ _
    obtain ⟨i10,r10,w10,v10⟩ := Straight.plus64 4#u64 pay (by rw [four]; omega)
    obtain ⟨i11,r11,w11,v11⟩ := Straight.times64 2#u64 ex (by rw [two]; omega)
    rw [two] at v11; rw [four] at v10
    obtain ⟨all,r12,w12,v12⟩ := Straight.plus64 i10 i11 (by omega)
    have pages : all.val = cursor b.val 4 (data (s.val.map (·.val)) b.val + directory (s.val.map (·.val)) b.val) := by
      rw [cursor_closed (by omega),v12,v11,v10,ve,vu,v9,cb,dv,vd,two]
    have : all.val * b.val ≤ 2^30 * 32768 := Nat.mul_le_mul (by omega) hi
    obtain ⟨bytes,r13,w13,v13⟩ := Straight.times64 all (UScalar.cast .U64 b) (by rw [cb]; omega)
    have body : write.select_format_loop.body s ⟨(b,m)::rest⟩ = if bytes ≤ m then ok (done (.Ok b)) else ok (cont ⟨rest⟩) := by
      simp only [write.select_format_loop.body,core.array.iter.IntoIter.next,core.slice.Slice.iter,bind_ok,bind_tc_ok,uncurry,sum,core.result.TryResult.branch,
        core.result.Result.Insts.CoreOpsTry.branch,lift,core.num.U64.div_ceil,r3,w3,r4,w4,r5,w5,r6,w6,rd,r8]
      rw [ite_eq_right (show ¬ dir > i8 from tall)]
      simp only [r9,w9,ru,wu,re,r10,w10,r11,w11,r12,w12,r13,w13,bind_ok,bind_tc_ok]
    have means : bytes ≤ m ↔ Fits (s.val.map (·.val)) (b.val,m.val) := by
      unfold Fits; dsimp only
      rw [← pages,← cb,← v13,cb]
      exact ⟨fun h => ⟨by omega,h⟩,fun h => h.2⟩
    rw [body]
    by_cases h : bytes ≤ m
    · rw [ite_eq_left h,ite_eq_left (means.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun f => h (means.mpr f))]

private theorem table : write.FORMATS = ok (Array.make 4#usize [(4096#usize,4294967295#u64),(8192#usize,8589934590#u64),(16384#usize,12884901885#u64),(32768#usize,17179869180#u64)]) := by
  have cast : UScalar.cast .U64 core.num.U32.MAX = 4294967295#u64 := by
    apply UScalar.eq_of_val_eq; simp [core.num.U32.MAX,U32.rMax]
  have times : ∀ k r : Std.U64, 4294967295 * k.val = r.val → 4294967295#u64 * k = ok r ∧ Std.U64.wrapping_mul 4294967295#u64 k = r := by
    intro k r h
    obtain ⟨z,run,wrap,v⟩ := Straight.times64 4294967295#u64 k (by change 4294967295 * k.val ≤ _; scalar_tac)
    have : z = r := UScalar.eq_of_val_eq (v.trans h)
    subst this; exact ⟨run,wrap⟩
  obtain ⟨a,a'⟩ := times 2#u64 8589934590#u64 rfl
  obtain ⟨b,b'⟩ := times 3#u64 12884901885#u64 rfl
  obtain ⟨c,c'⟩ := times 4#u64 17179869180#u64 rfl
  unfold write.FORMATS
  simp only [lift,cast,bind_ok,bind_tc_ok,a,a',b,b',c,c']

/-- For any number of streams of any sizes, the first page size that fits, or an error if none does. A stream or a count of
4 GiB less one or more is an error too: the largest number marks an absent stream. -/
theorem format_exact (s : Slice Std.Usize) :
    ∃ r, write.select_format s = ok r ∧
      if s.val.length < 2^32 ∧ ∀ n ∈ s.val.map (·.val), n < 2^32 - 1 then
        match formats.find? (fun f => decide (Fits (s.val.map (·.val)) f)) with
        | some (b,_) => ∃ z, r = .Ok z ∧ z.val = b
        | none => ∃ e, r = .Err e
      else ∃ e, r = .Err e := by
  have top : (UScalar.cast .Usize core.num.U32.MAX).val = 2^32 - 1 := by simp [core.num.U32.MAX,U32.rMax]
  have len : (Slice.len s).val = s.val.length := rfl
  unfold write.select_format
  by_cases many : s.val.length < 2^32
  · obtain ⟨j,any⟩ := ScanOn.any write.select_format.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool ()
      (fun n => decide (2^32 - 1 ≤ n.val)) s (by
        intro x _
        simp only [write.select_format.closure.Insts.CoreOpsFunctionFnMutTupleShared1UsizeBool.call_mut,lift,bind_ok,bind_tc_ok]
        congr 2
        exact decide_eq_decide.mpr (by rw [← top]; exact Iff.rfl))
    simp only [lift,bind_ok,bind_tc_ok,core.slice.Slice.iter,any,uncurry]
    rw [ite_eq_right (show ¬ Slice.len s > UScalar.cast .Usize core.num.U32.MAX by change ¬ (UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len s).val; rw [top,len]; omega)]
    by_cases large : ∃ n ∈ s.val, 2^32 - 1 ≤ n.val
    · obtain ⟨n,mem,ge⟩ := large
      rw [ite_eq_left (List.any_eq_true.mpr ⟨n,mem,by simpa using ge⟩)]
      refine ⟨_,rfl,?_⟩
      rw [ite_eq_right (fun h => by have := h.2 n.val (List.mem_map_of_mem mem); omega)]
      exact ⟨_,rfl⟩
    · have small : ∀ n ∈ s.val.map (·.val), n < 2^32 - 1 := by
        intro n h
        obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
        by_contra no
        exact large ⟨x,mem,by omega⟩
      have no : (s.val.any fun n => decide (2^32 - 1 ≤ n.val)) = false := by
        rw [List.any_eq_false]
        intro x mem
        have := small x.val (List.mem_map_of_mem mem)
        simp; omega
      rw [no,ite_eq_right (by decide),table]
      have small' : ∀ n ∈ s.val.map (·.val), n < 2^32 := fun n h => by have := small n h; omega
      simp only [bind_ok,bind_tc_ok,core.array.iter.IntoIter.into_iter]
      have run : ∀ (l : List (Std.Usize × Std.U64)), (∀ f ∈ l, 4096 ≤ f.1.val ∧ f.1.val ≤ 32768) →
          ∃ r, write.select_format_loop ⟨l⟩ s = ok r ∧ match (l.map fun f => (f.1.val,f.2.val)).find? (fun f => decide (Fits (s.val.map (·.val)) f)) with
            | some (b,_) => ∃ z, r = .Ok z ∧ z.val = b
            | none => ∃ e, r = .Err e := by
        intro l
        induction l with
        | nil =>
          intro _
          unfold write.select_format_loop
          rw [loop.eq_def]
          simp only [write.select_format_loop.body,core.array.iter.IntoIter.next,bind_ok,bind_tc_ok,uncurry]
          exact ⟨_,rfl,_,rfl⟩
        | cons f l ih =>
          intro ok_
          obtain ⟨r,go,is⟩ := ih (fun g h => ok_ g (List.mem_cons_of_mem _ h))
          obtain ⟨lo,hi⟩ := ok_ f (List.mem_cons_self ..)
          unfold write.select_format_loop at go ⊢
          rw [loop.eq_def]
          simp only [step s small' many f.1 f.2 lo hi l,List.map_cons,List.find?_cons]
          by_cases fits : Fits (s.val.map (·.val)) (f.1.val,f.2.val)
          · simp only [fits,ite_true,decide_true,bind_ok,bind_tc_ok]
            exact ⟨_,rfl,f.1,rfl,rfl⟩
          · simp only [fits,ite_false,decide_false,bind_ok,bind_tc_ok]
            exact ⟨r,go,is⟩
      obtain ⟨r,go,is⟩ := run [(4096#usize,4294967295#u64),(8192#usize,8589934590#u64),(16384#usize,12884901885#u64),(32768#usize,17179869180#u64)] (by simp)
      refine ⟨r,go,?_⟩
      rw [ite_eq_left ⟨many,small⟩]
      exact is
  · simp only [lift,bind_ok,bind_tc_ok]
    rw [ite_eq_left (show Slice.len s > UScalar.cast .Usize core.num.U32.MAX by change (UScalar.cast .Usize core.num.U32.MAX).val < (Slice.len s).val; rw [top,len]; omega)]
    refine ⟨_,rfl,?_⟩
    rw [ite_eq_right (fun h => many h.1)]
    exact ⟨_,rfl⟩

#print axioms cursor_closed
#print axioms format_exact

end PageFormat
