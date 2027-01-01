import PdbMsfWrite
import Straight

/-! The pages that the PDB writer takes for a stream. In every run of as many pages as a page has bytes, the second and third
belong to the free-page maps, so a stream gets the first other pages from the cursor on. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pdb_msf_write
namespace PageRuns
set_option linter.unusedSimpArgs false

/-- The page is not one of a free-page map. -/
def Free (size p : Nat) : Prop := p % size ≠ 1 ∧ p % size ≠ 2

instance (size p : Nat) : Decidable (Free size p) := inferInstanceAs (Decidable (_ ∧ _))

/-- The first free page from `p` on. -/
def skip (size p : Nat) : Nat := if p % size = 1 then p + 2 else if p % size = 2 then p + 1 else p

/-- The next `n` free pages. -/
def pages (size : Nat) : Nat → Nat → List Nat
  | _,0 => []
  | p,n+1 => skip size p :: pages size (skip size p + 1) n

/-- The page after them. -/
def cursor (size : Nat) : Nat → Nat → Nat
  | p,0 => p
  | p,n+1 => cursor size (skip size p + 1) n

private theorem rem_next {size p r : Nat} (h : p % size = r) (k : Nat) (lt : r + k < size) : (p + k) % size = r + k := by
  rw [Nat.add_mod,h,Nat.mod_eq_of_lt (show k < size by omega),Nat.mod_eq_of_lt lt]

/-- `skip` is the least free page that is not before `p`. -/
theorem skip_least {size : Nat} (wide : 4 ≤ size) (p : Nat) :
    p ≤ skip size p ∧ Free size (skip size p) ∧ ∀ q, p ≤ q → Free size q → skip size p ≤ q := by
  unfold skip
  split_ifs with a b
  · have one := rem_next a 1 (by omega)
    have two := rem_next a 2 (by omega)
    refine ⟨by omega,⟨by omega,by omega⟩,fun q le free => ?_⟩
    by_contra no
    have : q = p ∨ q = p + 1 := by omega
    rcases this with rfl | rfl
    · exact free.1 a
    · exact free.2 one
  · have one := rem_next b 1 (by omega)
    refine ⟨by omega,⟨by omega,by omega⟩,fun q le free => ?_⟩
    by_contra no
    have : q = p := by omega
    subst this; exact free.2 b
  · exact ⟨Nat.le_refl _,⟨a,b⟩,fun _ le _ => le⟩

theorem cursor_le {size : Nat} (wide : 4 ≤ size) (n p : Nat) : p + n ≤ cursor size p n := by
  induction n generalizing p with
  | zero => exact Nat.le_refl _
  | succ n ih => have := ih (skip size p + 1); have := (skip_least wide p).1; unfold cursor; omega

/-- The pages are the free ones from the cursor's old value to the new one, each once and in order. -/
theorem pages_first {size : Nat} (wide : 4 ≤ size) (n p : Nat) :
    (pages size p n).length = n ∧ (pages size p n).Pairwise (· < ·) ∧ ∀ q, q ∈ pages size p n ↔ p ≤ q ∧ q < cursor size p n ∧ Free size q := by
  induction n generalizing p with
  | zero => exact ⟨rfl,.nil,fun q => by simp [pages,cursor]; omega⟩
  | succ n ih =>
    obtain ⟨len,sorted,mem⟩ := ih (skip size p + 1)
    obtain ⟨le,free,least⟩ := skip_least wide p
    have far := cursor_le wide n (skip size p + 1)
    refine ⟨by simp [pages,len],List.pairwise_cons.mpr ⟨fun q hq => by have := ((mem q).mp hq).1; omega,sorted⟩,fun q => ?_⟩
    simp only [pages,cursor,List.mem_cons,mem]
    constructor
    · rintro (rfl | ⟨a,b,c⟩)
      · exact ⟨le,by omega,free⟩
      · exact ⟨by omega,b,c⟩
    · rintro ⟨a,b,c⟩
      have := least q a c
      by_cases e : q = skip size p
      · exact .inl e
      · exact .inr ⟨by omega,b,c⟩

/-- Two requests in turn get what one request for both numbers would. -/
theorem split (size a b p : Nat) : pages size p (a+b) = pages size p a ++ pages size (cursor size p a) b ∧
    cursor size p (a+b) = cursor size (cursor size p a) b := by
  induction a generalizing p with
  | zero => simp [pages,cursor]
  | succ a ih => rw [Nat.succ_add]; simp only [pages,cursor,ih]; simp

/-- Free pages in a row. -/
private theorem consecutive {size : Nat} (n p : Nat) (free : ∀ i, i < n → Free size (p+i)) :
    pages size p n = List.range' p n ∧ cursor size p n = p + n := by
  induction n generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have here : skip size p = p := by
      have := free 0 (by omega)
      unfold skip Free at *
      simp only [Nat.add_zero] at this
      rw [ite_eq_right this.1,ite_eq_right this.2]
    obtain ⟨a,b⟩ := ih (p+1) (fun i h => by have := free (i+1) (by omega); rwa [show p+1+i = p+(i+1) by omega])
    simp only [pages,cursor,here,a,b,List.range'_succ]
    exact ⟨trivial,by omega⟩

private theorem skip_again {size : Nat} (wide : 4 ≤ size) (p n : Nat) :
    pages size (skip size p) (n+1) = pages size p (n+1) ∧ cursor size (skip size p) (n+1) = cursor size p (n+1) := by
  have h : skip size (skip size p) = skip size p := by
    have free := (skip_least wide p).2.1
    generalize skip size p = q at free ⊢
    unfold skip
    rw [ite_eq_right free.1,ite_eq_right free.2]
  simp only [pages,cursor,h]; exact ⟨trivial,trivial⟩

/-- A run from a free page takes no page of a free-page map if it ends with the interval's first page. -/
private theorem run_free {size p : Nat} (wide : 4 ≤ size) (free : Free size p) (room : Nat) (is : room = if p % size = 0 then 1 else size - p % size + 1)
    (i : Nat) (h : i < room) : Free size (p+i) := by
  have lt := Nat.mod_lt p (show 0 < size by omega)
  split_ifs at is with z
  · have : i = 0 := by omega
    subst this; exact free
  · have r3 : 3 ≤ p % size := by have := free.1; have := free.2; omega
    by_cases last : p % size + i < size
    · have := rem_next (r := p % size) rfl i last
      exact ⟨by omega,by omega⟩
    · have e : p + i = p - p % size + size := by have := Nat.mod_le p size; omega
      have : (p + i) % size = 0 := by
        rw [e,Nat.add_mod_right]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub_mod p)
      exact ⟨by omega,by omega⟩

/-- What an allocation answers: the pages, or nothing if the cursor would not fit 32 bits. -/
def Answer (size next n : Nat) (before : List Nat) (r : Option (alloc.vec.Vec Std.U32)) (next' : Std.U32) : Prop :=
  if cursor size next n ≤ Std.U32.max then ∃ v, r = some v ∧ v.val.map (·.val) = before ++ pages size next n ∧ next'.val = cursor size next n
  else r = none

abbrev list : write.BlockList (alloc.vec.Vec Std.U32) := alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList

private theorem range32 (n : Nat) : ∀ lo hi : Std.U32, hi.val - lo.val = n →
    ∃ xs, (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32).Yields ⟨lo,hi⟩ xs ∧ xs.map (·.val) = List.range' lo.val n := by
  induction n with
  | zero =>
    intro lo hi size
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_U32_none_spec ⟨lo,hi⟩ (by dsimp; omega))
    exact ⟨[],.nil run,rfl⟩
  | succ n ih =>
    intro lo hi size
    obtain ⟨⟨_,j,last⟩,step,rfl,val,rfl⟩ :=
      Straight.result (core.iter.range.IteratorRange.next_U32_some_spec ⟨lo,hi⟩ (by dsimp; omega))
    change j.val = lo.val + 1 at val
    obtain ⟨ys,run,values⟩ := ih j last (by simp only at size; omega)
    exact ⟨lo :: ys,.cons step run,by simp [List.range',values,val]⟩

private theorem extended (v : alloc.vec.Vec Std.U32) (lo hi : Std.U32) (room : v.val.length + (hi.val - lo.val) ≤ Std.Usize.max) :
    ∃ w, list.run v ⟨lo,hi⟩ = ok w ∧ w.val.map (·.val) = v.val.map (·.val) ++ List.range' lo.val (hi.val - lo.val) := by
  obtain ⟨xs,yields,vals⟩ := range32 _ lo hi rfl
  have len : xs.length = hi.val - lo.val := by have := congrArg List.length vals; simpa using this
  refine ⟨_,alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket
    (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)) v ⟨lo,hi⟩ rfl yields (by rw [List.length_append,len]; exact room),?_⟩
  simp [vals]

private theorem runs_loop (block : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner) (wide : 4 ≤ block.inner.val.val) (n : Nat) :
    ∀ (next left : Std.U32) (v : alloc.vec.Vec Std.U32), left.val = n → v.val.length + left.val ≤ Std.U32.max →
      ∃ r next', write.allocate_runs_loop list next block v left = ok (r,next') ∧
        Answer block.inner.val.val next.val left.val (v.val.map (·.val)) r next' := by
  have wide32 : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  have mx : Std.U32.max = 2 ^ 32 - 1 := by rw [U32.max_eq]; norm_num
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro next left v count short
    unfold write.allocate_runs_loop
    rw [loop.eq_def]
    by_cases z : left.val = 0
    · have z' : left = 0#u32 := UScalar.eq_of_val_eq z
      refine ⟨some v,next,by simp [write.allocate_runs_loop.body,z'],?_⟩
      have := next.bv.isLt
      unfold Answer
      rw [z]
      simp only [cursor,pages]
      rw [ite_eq_left (by scalar_tac)]
      exact ⟨v,by simp,by simp,by simp⟩
    obtain ⟨m,hm⟩ : ∃ m, left.val = m + 1 := ⟨left.val-1,by omega⟩
    have again := skip_again wide next.val m
    rw [← hm] at again
    -- One round from the first free page, for either way to reach it.
    have round : ∀ (val : Std.U32) (avail : Std.U32), val.val = skip block.inner.val.val next.val →
        avail.val = (if val.val % block.inner.val.val = 0 then 1 else block.inner.val.val - val.val % block.inner.val.val + 1) →
        ∃ gap, core.num.U32.MAX - val = ok gap ∧ Std.U32.wrapping_sub core.num.U32.MAX val = gap ∧
          ((core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap = 0#u32 ∧ ¬ cursor block.inner.val.val next.val left.val ≤ Std.U32.max) ∨
            (core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap ≠ 0#u32 ∧
              ∃ stop v' left' r next', val + core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap = ok stop ∧
                Std.U32.wrapping_add val (core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap) = stop ∧
                list.run v ⟨val,stop⟩ = ok v' ∧ left - core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap = ok left' ∧
                Std.U32.wrapping_sub left (core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap) = left' ∧
                write.allocate_runs_loop list stop block v' left' = ok (r,next') ∧
                Answer block.inner.val.val next.val left.val (v.val.map (·.val)) r next')) := by
      intro val avail vv av
      have top : core.num.U32.MAX.val = Std.U32.max := by simp [core.num.U32.MAX,U32.max_eq,U32.rMax]
      have vm : val.val ≤ Std.U32.max := by scalar_tac
      obtain ⟨gap,sub,wsub,gv⟩ := Straight.minus32 core.num.U32.MAX val (by omega)
      refine ⟨gap,sub,wsub,?_⟩
      have rv : (core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap).val = min (min left.val avail.val) gap.val := by
        rw [core.cmp.impls.OrdU32.min_val,core.cmp.impls.OrdU32.min_val]
      generalize core.cmp.impls.OrdU32.min (core.cmp.impls.OrdU32.min left avail) gap = run at rv ⊢
      have some_ : 1 ≤ avail.val := by rw [av]; split <;> omega
      by_cases stuck : run.val = 0
      · refine .inl ⟨UScalar.eq_of_val_eq stuck,?_⟩
        have := cursor_le wide left.val val.val
        rw [vv,again.2] at this
        omega
      refine .inr ⟨fun e => stuck (by rw [e]; rfl),?_⟩
      obtain ⟨stop,add,wadd,sv⟩ := Straight.plus32 val run (by omega)
      obtain ⟨v',ext,ev⟩ := extended v val stop (by omega)
      have len := congrArg List.length ev
      simp only [List.length_append,List.length_map,List.length_range'] at len
      obtain ⟨left',sub',wsub',lv⟩ := Straight.minus32 left run (by omega)
      obtain ⟨r,next',go,are⟩ := ih left'.val (by omega) stop left' v' rfl (by omega)
      refine ⟨stop,v',left',r,next',add,wadd,ext,sub',wsub',go,?_⟩
      have free := (skip_least wide next.val).2.1
      rw [← vv] at free
      obtain ⟨p1,c1⟩ := consecutive run.val val.val (fun i h => run_free wide free avail.val av i (by omega))
      have both := split block.inner.val.val run.val left'.val val.val
      rw [show run.val + left'.val = left.val by omega,p1,c1,← sv] at both
      rw [vv,again.1,again.2,← vv] at both
      unfold Answer at are ⊢
      rw [both.1,both.2]
      rw [show stop.val - val.val = run.val by omega] at ev
      rw [ev] at are
      simpa only [List.append_assoc] using are
    obtain ⟨res,rem,rv⟩ : ∃ res, core.num.nonzero.RemU32NonZeroU32.rem next block = ok res ∧ res.val = next.val % block.inner.val.val := by
      obtain ⟨res,h,e⟩ := Straight.result (UScalar.rem_spec next (y := block.inner.val) (by omega))
      exact ⟨res,h,e⟩
    have lt := Nat.mod_lt next.val (show 0 < block.inner.val.val by omega)
    have nz : left ≠ 0#u32 := fun e => z (by rw [e]; rfl)
    by_cases map : next.val % block.inner.val.val = 1 ∨ next.val % block.inner.val.val = 2
    · obtain ⟨i,sub,wsub,iv⟩ := Straight.minus32 3#u32 res (by simp; omega)
      have three : (3#u32 : Std.U32).val = 3 := rfl
      have sk : skip block.inner.val.val next.val = next.val + i.val := by
        unfold skip; split_ifs <;> omega
      have which : res = 1#u32 ∨ res = 2#u32 := by
        rcases map with m | m
        · exact .inl (UScalar.eq_of_val_eq (rv.trans m))
        · exact .inr (UScalar.eq_of_val_eq (rv.trans m))
      have spec := U32.checked_add_bv_spec next i
      cases o : U32.checked_add next i with
      | none =>
        rw [o] at spec
        refine ⟨none,next,?_,?_⟩
        · (simp only [write.allocate_runs_loop.body,rem,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true]; split <;> first | (rcases which with e | e <;> exact absurd e (by assumption)) | simp only [sub,wsub,o,lift,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true,
            core.option.TryOption.branch,core.option.Try.branch,core.option.FromResidual.from_residual])
        · have := cursor_le wide left.val (skip block.inner.val.val next.val)
          rw [again.2] at this
          unfold Answer
          rw [ite_eq_right (by dsimp at spec; scalar_tac)]
      | some val =>
        rw [o] at spec
        have vv : val.val = next.val + i.val := spec.2.1
        have mod3 : val.val % block.inner.val.val = 3 % block.inner.val.val := by
          rw [vv,Nat.add_mod]; rcases map with m | m <;> rw [m] <;> congr 1 <;> rw [Nat.mod_eq_of_lt (a := i.val) (by omega)] <;> omega
        rw [Nat.mod_eq_of_lt (show 3 < block.inner.val.val by omega)] at mod3
        obtain ⟨i2,sub2,wsub2,iv2⟩ := Straight.minus32 block.inner.val 3#u32 (by simp; omega)
        obtain ⟨avail,add2,wadd2,av⟩ := Straight.plus32 i2 1#u32 (by simp; scalar_tac)
        obtain ⟨gap,gs,wgs,cases⟩ := round val avail (by omega) (by rw [mod3,ite_eq_right (by omega),av,iv2]; rfl)
        rcases cases with ⟨stuck,no⟩ | ⟨go,stop,v',left',r,next',add,wadd,ext,sub',wsub',rest,are⟩
        · refine ⟨none,val,?_,by unfold Answer; rw [ite_eq_right no]⟩
          (simp only [write.allocate_runs_loop.body,rem,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true]; split <;> first | (rcases which with e | e <;> exact absurd e (by assumption)) | simp only [sub,wsub,o,lift,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true,
            core.option.TryOption.branch,core.option.Try.branch,core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,sub2,wsub2,add2,wadd2,gs,wgs,stuck,
            show ¬ (3#u32 : Std.U32) = 0#u32 by decide,ite_false])
        · refine ⟨r,next',?_,are⟩
          change alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList.run _ _ = _ at ext
          have step : write.allocate_runs_loop.body list block next v left = ok (.cont (stop,v',left')) := by
            (simp only [write.allocate_runs_loop.body,rem,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true]; split <;> first | (rcases which with e | e <;> exact absurd e (by assumption)) | simp only [sub,wsub,o,lift,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true,
              core.option.TryOption.branch,core.option.Try.branch,core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,sub2,wsub2,add2,wadd2,gs,wgs,go,
              show ¬ (3#u32 : Std.U32) = 0#u32 by decide,ite_false,add,wadd,ext,sub',wsub'])
          simp only [step,bind_ok]
          exact rest
    · have n1 : res = 1#u32 → False := fun e => map (.inl (by rw [← rv,e]; rfl))
      have n2 : res = 2#u32 → False := fun e => map (.inr (by rw [← rv,e]; rfl))
      have sk : skip block.inner.val.val next.val = next.val := by unfold skip; split_ifs <;> omega
      obtain ⟨avail,room,room',av⟩ : ∃ avail : Std.U32, (if res = 0#u32 then (ok 1#u32 : Result Std.U32) else do
            let i1 ← block.inner.val - res
            i1 + 1#u32) = ok avail ∧
          (if res = 0#u32 then (ok 1#u32 : Result Std.U32) else ok (Std.U32.wrapping_add (Std.U32.wrapping_sub block.inner.val res) 1#u32)) = ok avail ∧ avail.val = (if next.val % block.inner.val.val = 0 then 1 else block.inner.val.val - next.val % block.inner.val.val + 1) := by
        by_cases zero : res.val = 0
        · rw [ite_eq_left (UScalar.eq_of_val_eq zero),ite_eq_left (UScalar.eq_of_val_eq zero),ite_eq_left (by omega)]
          exact ⟨_,rfl,rfl,rfl⟩
        · rw [ite_eq_right (fun e => zero (by rw [e]; rfl)),ite_eq_right (fun e => zero (by rw [e]; rfl)),ite_eq_right (by omega)]
          obtain ⟨i2,sub2,wsub2,iv2⟩ := Straight.minus32 block.inner.val res (by omega)
          obtain ⟨avail,add2,wadd2,av⟩ := Straight.plus32 i2 1#u32 (by simp; scalar_tac)
          exact ⟨avail,by simp only [sub2,wsub2,bind_tc_ok,bind_ok,add2,wadd2],by rw [wsub2,wadd2],by rw [av,iv2,rv]; rfl⟩
      obtain ⟨gap,gs,wgs,cases⟩ := round next avail sk.symm av
      rcases cases with ⟨stuck,no⟩ | ⟨go,stop,v',left',r,next',add,wadd,ext,sub',wsub',rest,are⟩
      · refine ⟨none,next,?_,by unfold Answer; rw [ite_eq_right no]⟩
        (simp only [write.allocate_runs_loop.body,rem,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true]; split <;> first | exact absurd rfl n1 | exact absurd rfl n2 | simp only [lift,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true,Bool.false_eq_true,ite_false,
          core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,room,room',gs,wgs,stuck])
      · refine ⟨r,next',?_,are⟩
        change alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList.run _ _ = _ at ext
        have step : write.allocate_runs_loop.body list block next v left = ok (.cont (stop,v',left')) := by
          (simp only [write.allocate_runs_loop.body,rem,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true]; split <;> first | exact absurd rfl n1 | exact absurd rfl n2 | simp only [lift,bind_ok,bind_tc_ok,bne_iff_ne,ne_eq,nz,not_false_eq_true,ite_true,Bool.false_eq_true,ite_false,
            core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,room,room',gs,wgs,go,add,wadd,ext,sub',wsub'])
        simp only [step,bind_ok]
        exact rest

/-- One page at a time, for either way to find a page's place in its interval. -/
private theorem small_loop {F : Type} (inst : core.ops.function.Fn F Std.U32 Std.U32) (f : F) {size : Nat} (wide : 4 ≤ size)
    (place : ∀ p : Std.U32, ∃ r : Std.U32, inst.call f p = ok r ∧ r.val = p.val % size) (n : Nat) :
    ∀ (lo hi next : Std.U32) (v : alloc.vec.Vec Std.U32), hi.val - lo.val = n → v.val.length + n ≤ Std.U32.max →
      ∃ o next' w, write.allocate_small_loop list inst ⟨lo,hi⟩ next v f = ok (o,next',w) ∧
        if cursor size next.val n ≤ Std.U32.max then
          o = .Ok () ∧ w.val.map (·.val) = v.val.map (·.val) ++ pages size next.val n ∧ next'.val = cursor size next.val n
        else o = .Err .DoesNotFit := by
  have wide32 : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  have mx : Std.U32.max = 2 ^ 32 - 1 := by rw [U32.max_eq]; norm_num
  induction n with
  | zero =>
    intro lo hi next v len _
    obtain ⟨⟨_,_⟩,run,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_U32_none_spec ⟨lo,hi⟩ (by dsimp; omega))
    refine ⟨.Ok (),next,v,?_,?_⟩
    · unfold write.allocate_small_loop
      rw [loop.eq_def]
      simp only [write.allocate_small_loop.body,run,bind_ok,bind_tc_ok,uncurry]
    · simp only [cursor,pages]
      rw [ite_eq_left (by scalar_tac)]
      simp
  | succ n ih =>
    intro lo hi next v len room
    obtain ⟨⟨_,j,last⟩,run,rfl,jv,hi'⟩ :=
      Straight.result (core.iter.range.IteratorRange.next_U32_some_spec ⟨lo,hi⟩ (by dsimp; omega))
    change last = hi at hi'
    subst hi'
    change j.val = lo.val + 1 at jv
    obtain ⟨res,call,rv⟩ := place next
    unfold write.allocate_small_loop
    rw [loop.eq_def]
    -- The rest of a round, once the page is a free one.
    have round : ∀ val : Std.U32, val.val = skip size next.val →
        ∃ v', alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList.page v val = ok v' ∧
          match U32.checked_add val 1#u32 with
          | none => ¬ cursor size next.val (n+1) ≤ Std.U32.max
          | some q => ∃ o next' w, write.allocate_small_loop list inst ⟨j,last⟩ q v' f = ok (o,next',w) ∧
            if cursor size next.val (n+1) ≤ Std.U32.max then
              o = .Ok () ∧ w.val.map (·.val) = v.val.map (·.val) ++ pages size next.val (n+1) ∧ next'.val = cursor size next.val (n+1)
            else o = .Err .DoesNotFit := by
      intro val vv
      obtain ⟨v',push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec v val (by scalar_tac))
      refine ⟨v',push,?_⟩
      have spec := U32.checked_add_bv_spec val 1#u32
      have one : (1#u32 : Std.U32).val = 1 := rfl
      cases o : U32.checked_add val 1#u32 with
      | none =>
        rw [o] at spec
        have := cursor_le wide n (skip size next.val + 1)
        simp only [cursor]
        dsimp at spec; scalar_tac
      | some q =>
        rw [o] at spec
        have qv : q.val = skip size next.val + 1 := by rw [← vv,← one]; exact spec.2.1
        obtain ⟨o,next',w,go,is⟩ := ih j last q v' (by omega) (by rw [pv]; simp; omega)
        refine ⟨o,next',w,go,?_⟩
        rw [qv,pv] at is
        rw [show cursor size next.val (n+1) = cursor size (skip size next.val + 1) n from rfl,
          show pages size next.val (n+1) = skip size next.val :: pages size (skip size next.val + 1) n from rfl]
        simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,vv] using is
    have lt := Nat.mod_lt next.val (show 0 < size by omega)
    by_cases map : next.val % size = 1 ∨ next.val % size = 2
    · obtain ⟨i,sub,wsub,iv⟩ := Straight.minus32 3#u32 res (by simp; omega)
      have three : (3#u32 : Std.U32).val = 3 := rfl
      have sk : skip size next.val = next.val + i.val := by unfold skip; split_ifs <;> omega
      have which : res = 1#u32 ∨ res = 2#u32 := by
        rcases map with m | m
        · exact .inl (UScalar.eq_of_val_eq (rv.trans m))
        · exact .inr (UScalar.eq_of_val_eq (rv.trans m))
      have spec := U32.checked_add_bv_spec next i
      cases o : U32.checked_add next i with
      | none =>
        rw [o] at spec
        refine ⟨.Err .DoesNotFit,next,v,?_,?_⟩
        · (simp only [write.allocate_small_loop.body,run,call,uncurry,bind_ok,bind_tc_ok]; split <;> first | (rcases which with e | e <;> exact absurd e (by assumption)) | simp only [sub,wsub,o,lift,bind_ok,bind_tc_ok,ite_true,
            core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from])
        · have := cursor_le wide n (skip size next.val + 1)
          rw [ite_eq_right (by simp only [cursor]; dsimp at spec; scalar_tac)]
      | some val =>
        rw [o] at spec
        obtain ⟨v',push,rest⟩ := round val (by rw [sk]; exact spec.2.1)
        cases a : U32.checked_add val 1#u32 with
        | none =>
          rw [a] at rest
          refine ⟨.Err .DoesNotFit,val,v',?_,by rw [ite_eq_right rest]⟩
          (simp only [write.allocate_small_loop.body,run,call,uncurry,bind_ok,bind_tc_ok]; split <;> first | (rcases which with e | e <;> exact absurd e (by assumption)) | simp only [sub,wsub,o,a,push,lift,bind_ok,bind_tc_ok,ite_true,
            core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from])
        | some q =>
          rw [a] at rest
          obtain ⟨r,next',w,go,is⟩ := rest
          refine ⟨r,next',w,?_,is⟩
          have step : write.allocate_small_loop.body list inst f ⟨lo,last⟩ next v = ok (.cont (⟨j,last⟩,q,v')) := by
            (simp only [write.allocate_small_loop.body,run,call,uncurry,bind_ok,bind_tc_ok]; split <;> first | (rcases which with e | e <;> exact absurd e (by assumption)) | simp only [sub,wsub,o,a,push,lift,bind_ok,bind_tc_ok,ite_true,
              core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from])
          simp only [step,bind_ok]
          exact go
    · have n1 : res = 1#u32 → False := fun e => map (.inl (by rw [← rv,e]; rfl))
      have n2 : res = 2#u32 → False := fun e => map (.inr (by rw [← rv,e]; rfl))
      have sk : skip size next.val = next.val := by unfold skip; split_ifs <;> omega
      obtain ⟨v',push,rest⟩ := round next sk.symm
      cases a : U32.checked_add next 1#u32 with
      | none =>
        rw [a] at rest
        refine ⟨.Err .DoesNotFit,next,v',?_,by rw [ite_eq_right rest]⟩
        (simp only [write.allocate_small_loop.body,run,call,uncurry,bind_ok,bind_tc_ok]; split <;> first | exact absurd rfl n1 | exact absurd rfl n2 | simp only [a,push,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
          core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from])
      | some q =>
        rw [a] at rest
        obtain ⟨r,next',w,go,is⟩ := rest
        refine ⟨r,next',w,?_,is⟩
        have step : write.allocate_small_loop.body list inst f ⟨lo,last⟩ next v = ok (.cont (⟨j,last⟩,q,v')) := by
          (simp only [write.allocate_small_loop.body,run,call,uncurry,bind_ok,bind_tc_ok]; split <;> first | exact absurd rfl n1 | exact absurd rfl n2 | simp only [a,push,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
            core.option.Option.ok_or,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from])
        simp only [step,bind_ok]
        exact go

/-- The mask of a power of two is the remainder. -/
private theorem masked {size : Nat} (h : size.isPowerOfTwo) (x : Nat) : x &&& (size - 1) = x % size := by
  obtain ⟨k,rfl⟩ := h
  exact Nat.and_two_pow_sub_one_eq_mod x k

/-- `count` pages from `next` on are the first `count` that no free-page map uses, by either path and for any page size. The
cursor then follows the last. It fails exactly if the cursor does not fit 32 bits. -/
theorem allocate_exact (next count : Std.U32) (block : core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner)
    (wide : 4 ≤ block.inner.val.val) :
    ∃ r next', write.allocate_blocks next count block = ok (r,next') ∧
      if cursor block.inner.val.val next.val count.val ≤ Std.U32.max then
        ∃ v, r = .Ok v ∧ v.val.map (·.val) = pages block.inner.val.val next.val count.val ∧ next'.val = cursor block.inner.val.val next.val count.val
      else r = .Err () := by
  have wide32 : Std.U32.max ≤ Std.Usize.max := by scalar_tac
  have cm : count.val ≤ Std.U32.max := by scalar_tac
  have reserve : alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList.reserve count = ok (alloc.vec.Vec.with_capacity Std.U32 (UScalar.cast .Usize count)) := by
    simp only [alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList.reserve,lift,bind_ok,bind_tc_ok]
  have none_ : (alloc.vec.Vec.with_capacity Std.U32 (UScalar.cast .Usize count)).val = [] := rfl
  by_cases big : count.val > 16 ∧ 512 ≤ block.inner.val.val
  · obtain ⟨r,next',go,is⟩ := runs_loop block wide count.val next count (alloc.vec.Vec.with_capacity Std.U32 (UScalar.cast .Usize count)) rfl (by rw [none_]; simpa using cm)
    unfold write.allocate_blocks write.allocate_to write.allocate_runs
    rw [ite_eq_left (show count > 16#u32 from big.1)]
    simp only [core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,bind_ok,bind_tc_ok]
    rw [ite_eq_left (show block.inner.val ≥ 512#u32 from big.2)]
    simp only [reserve,bind_ok,bind_tc_ok]
    unfold list at go
    simp only [go,bind_ok,bind_tc_ok,uncurry,core.option.Option.Insts.AnyhowContextTNever.context]
    unfold Answer at is
    split_ifs at is ⊢ with fit
    · obtain ⟨v,rfl,pg,c⟩ := is
      exact ⟨_,_,rfl,v,rfl,by simpa [none_] using pg,c⟩
    · subst is
      exact ⟨_,_,rfl,rfl⟩
  · have power : core.num.nonzero.NonZeroU32.is_power_of_two block = ok (decide block.inner.val.val.isPowerOfTwo) := rfl
    have start : count.val - (0#u32 : Std.U32).val = count.val := by simp
    have few : (alloc.vec.Vec.with_capacity Std.U32 (UScalar.cast .Usize count)).val.length + count.val ≤ Std.U32.max := by rw [none_]; simpa using cm
    have tail : ∀ (o : core.result.Result Unit bald_failure.Failure) (next' : Std.U32) (w : alloc.vec.Vec Std.U32),
        (if cursor block.inner.val.val next.val count.val ≤ Std.U32.max then
          o = .Ok () ∧ w.val.map (·.val) = (alloc.vec.Vec.with_capacity Std.U32 (UScalar.cast .Usize count)).val.map (·.val) ++ pages block.inner.val.val next.val count.val ∧
            next'.val = cursor block.inner.val.val next.val count.val
        else o = .Err .DoesNotFit) →
        ∃ r, (do
          let kept ← core.result.Result.ok o
          let r ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) kept (toStr "PDB block count overflow")
          let cf ← core.result.TryResult.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok w,next')
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Std.U32) (core.convert.FromSame anyhow.Error) residual
            ok (r1,next')) = ok (r,next') ∧
          if cursor block.inner.val.val next.val count.val ≤ Std.U32.max then
            ∃ v, r = .Ok v ∧ v.val.map (·.val) = pages block.inner.val.val next.val count.val ∧ next'.val = cursor block.inner.val.val next.val count.val
          else r = .Err () := by
      intro o next' w is
      split_ifs at is ⊢ with fit
      · obtain ⟨rfl,pg,c⟩ := is
        exact ⟨.Ok w,by simp [core.result.Result.ok,core.option.Option.Insts.AnyhowContextTNever.context,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],w,rfl,by simpa [none_] using pg,c⟩
      · subst is
        exact ⟨.Err (),by simp [core.result.Result.ok,core.option.Option.Insts.AnyhowContextTNever.context,core.result.TryResult.branch,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from],rfl⟩
    have unsplit : write.allocate_blocks next count block = (do
        let blocks ← alloc.vec.VecU32.Insts.Bald_pdb_msf_writeWriteBlockList.reserve count
        let (o,next1,blocks1) ← if block.inner.val.val.isPowerOfTwo then
            write.allocate_small list (write.allocate_to.closure.Insts.CoreOpsFunctionFnTupleU32U32 list) next count blocks block
          else write.allocate_small list (write.allocate_to.closure_1.Insts.CoreOpsFunctionFnTupleU32U32 list) next count blocks block
        let kept ← core.result.Result.ok o
        let r ← core.option.Option.Insts.AnyhowContextTNever.context (core.fmt.DisplayShared Str.Insts.CoreFmtDisplay) kept (toStr "PDB block count overflow")
        let cf ← core.result.TryResult.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok blocks1,next1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (alloc.vec.Vec Std.U32) (core.convert.FromSame anyhow.Error) residual
          ok (r1,next1)) := by
      unfold write.allocate_blocks write.allocate_to
      by_cases p : block.inner.val.val.isPowerOfTwo <;> by_cases many : count.val > 16
      all_goals simp only [power,p,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok,
        show count > 16#u32 ↔ count.val > 16 from Iff.rfl,many,core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32]
      all_goals first | (rw [ite_eq_right (fun h : block.inner.val ≥ 512#u32 => big ⟨many,h⟩)]; rfl) | rfl
    rw [unsplit]
    simp only [reserve,bind_ok,bind_tc_ok]
    by_cases p : block.inner.val.val.isPowerOfTwo
    · obtain ⟨o,next',w,go,is⟩ := small_loop (write.allocate_to.closure.Insts.CoreOpsFunctionFnTupleU32U32 list) block wide (fun x => by
        obtain ⟨m,sub,wsub,mv⟩ := Straight.minus32 block.inner.val 1#u32 (by simp; omega)
        refine ⟨x &&& m,?_,?_⟩
        · simp only [write.allocate_to.closure.Insts.CoreOpsFunctionFnTupleU32U32,write.allocate_to.closure.Insts.CoreOpsFunctionFnTupleU32U32.call,
            core.num.nonzero.NonZero.get,core.num.nonzero.ZeroablePrimitiveU32,sub,wsub,lift,bind_ok,bind_tc_ok]
        · rw [UScalar.val_and,mv]; exact masked p x.val) count.val 0#u32 count next _ start few
      obtain ⟨r,run,ans⟩ := tail o next' w is
      refine ⟨r,next',?_,ans⟩
      rw [ite_eq_left p]
      unfold write.allocate_small
      simp only [go,bind_ok,bind_tc_ok,uncurry]
      exact run
    · obtain ⟨o,next',w,go,is⟩ := small_loop (write.allocate_to.closure_1.Insts.CoreOpsFunctionFnTupleU32U32 list) block wide (fun x => by
        obtain ⟨res,h,e⟩ := Straight.result (UScalar.rem_spec x (y := block.inner.val) (by omega))
        exact ⟨res,h,e⟩) count.val 0#u32 count next _ start few
      obtain ⟨r,run,ans⟩ := tail o next' w is
      refine ⟨r,next',?_,ans⟩
      rw [ite_eq_right p]
      unfold write.allocate_small
      simp only [go,bind_ok,bind_tc_ok,uncurry]
      exact run

#print axioms pages_first
#print axioms allocate_exact

end PageRuns
