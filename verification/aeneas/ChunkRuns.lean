import LayoutBinChunks
import AlignUp
import Straight

/-! One file's sections of one output name, packed into runs. A run starts
with its strictest section, so the serial pass can place it as a whole:
`RunPacking.placeAll_exact` then gives the offsets of one pass over all sections. -/
open Aeneas Aeneas.Std Result
namespace ChunkRuns
open bald_layout_bin_chunks AlignUp
open RunPacking (up pack Item Run)
-- Subtraction is checked or wraps, depending on the build.
set_option linter.unusedSimpArgs false

private theorem aligned (a x : Std.U64) (h : Power a) :
    ∃ r, bald_arithmetic.Pow2Alignment.checked_align_up a x = ok r ∧
      r.map UScalar.val = if x.val + (a.val - 1) < 2^64 then some (up a.val x.val) else none := by
  have pos : 1 ≤ a.val := h.pos
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 a 1#u64 (by scalar_tac)
  replace mv : m.val = a.val - 1 := by scalar_tac
  have sum := Std.U64.checked_add_bv_spec x m
  unfold bald_arithmetic.Pow2Alignment.checked_align_up
  simp only [sub,wrap,lift,bind_ok]
  cases e : Std.U64.checked_add x m with
  | none =>
    rw [e] at sum
    refine ⟨none,by simp,?_⟩
    rw [ite_eq_right (by simp only at sum; scalar_tac)]
    rfl
  | some y =>
    rw [e] at sum
    simp only at sum
    refine ⟨some (y &&& ~~~m),by simp [bald_arithmetic.Pow2Alignment.align_down,sub,wrap,lift],?_⟩
    rw [ite_eq_left (by have := y.hBounds; scalar_tac)]
    rw [Option.map_some,masked h mv sum.2.1]

/-- `reserve` succeeds if the padded run fits in 64 bits, and changes only the size. -/
theorem reserve_exact (c : Chunk) (a advance : Std.U64) (h : Power a) :
    ∃ r new, c.reserve a advance = ok (r,new) ∧
      if c.size.val + (a.val - 1) < 2^64 ∧ up a.val c.size.val + advance.val < 2^64 then
        ∃ o, r = .Ok o ∧ o.val = up a.val c.size.val ∧ new = {c with size := new.size} ∧ new.size.val = o.val + advance.val
      else ∃ s, r = .Err s := by
  obtain ⟨r,run,value⟩ := aligned a c.size h
  unfold Chunk.reserve
  rw [run]
  cases r with
  | none =>
    refine ⟨_,_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]; exact ⟨rfl,rfl⟩,?_⟩
    have : ¬c.size.val + (a.val - 1) < 2^64 := fun yes => by
      rw [ite_eq_left yes] at value
      cases value
    rw [ite_eq_right fun both => this both.1]
    exact ⟨_,rfl⟩
  | some o =>
    have fits : c.size.val + (a.val - 1) < 2^64 := by
      by_contra no
      rw [ite_eq_right no] at value
      cases value
    simp only [fits,ite_true,Option.map_some,Option.some.injEq] at value
    have sum := Std.U64.checked_add_bv_spec o advance
    cases e : Std.U64.checked_add o advance with
    | none =>
      rw [e] at sum
      refine ⟨_,_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,lift,e]; exact ⟨rfl,rfl⟩,?_⟩
      rw [ite_eq_right fun both => by simp only at sum; scalar_tac]
      exact ⟨_,rfl⟩
    | some z =>
      rw [e] at sum
      simp only at sum
      refine ⟨_,_,by simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,lift,e]; exact ⟨rfl,rfl⟩,?_⟩
      have := z.hBounds
      rw [ite_eq_left ⟨fits,by scalar_tac⟩]
      exact ⟨o,rfl,value,rfl,sum.2.1⟩

/-- The run that `first` points to. -/
def last (first : Std.Usize) (c : Chunk) : Nat := (c.latest.map fun n => n.inner.val.val).getD first.val

/-- The latest run takes a section that is no stricter than it. Otherwise an empty run follows. -/
theorem choose_exact (runs : Slice Chunk) (first : Std.Usize) (a : Std.U64) {c r : Chunk}
    (here : runs.val[first.val]? = some c) (there : runs.val[last first c]? = some r) :
    ∃ i, choose_run runs first a = ok (i,if r.align.val < a.val then some {r with size := 0#u64, align := a, latest := none, continued := true} else none) ∧
      i.val = last first c := by
  obtain ⟨lt,ce⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨lt',re⟩ := List.getElem?_eq_some_iff.mp there
  obtain ⟨c',fetch,is⟩ := Straight.result (Slice.index_usize_spec runs first lt)
  obtain rfl : c' = c := by rw [is]; exact ce
  have found (i : Std.Usize) (value : i.val = last first c') : runs.index_usize i = ok r := by
    obtain ⟨r',run,is'⟩ := Straight.result (Slice.index_usize_spec runs i (value ▸ lt'))
    rw [run,is',← re]
    simp only [value]
  have rest (i : Std.Usize) (value : i.val = last first c') : (do
      let c1 ← runs.index_usize i
      let i2 ← bald_arithmetic.Pow2Alignment.get a
      let i1 ← bald_arithmetic.Pow2Alignment.get c1.align
      if i2 > i1 then do
        let c2 ← Chunk.next_run c1 a
        ok (i,some c2)
      else ok (i,none)) =
        ok (i,if r.align.val < a.val then some {r with size := 0#u64, align := a, latest := none, continued := true} else none) := by
    simp only [found i value,bind_ok,bald_arithmetic.Pow2Alignment.get,Chunk.next_run]
    by_cases more : r.align.val < a.val
    · have : a > r.align := more
      simp only [this,more,ite_true]
    · have : ¬a > r.align := more
      simp only [this,more,ite_false]
  unfold choose_run
  simp only [fetch,bind_ok]
  cases next : c'.latest with
  | none =>
    have value : first.val = last first c' := by simp [last,next]
    exact ⟨first,by simpa only [bind_ok] using rest first value,value⟩
  | some n =>
    have value : (UScalar.cast .Usize n.inner.val : Std.Usize).val = last first c' := by simp [last,next]
    exact ⟨_,by simpa only [core.num.nonzero.NonZero.get,bind_ok] using rest _ value,value⟩

/-- The run holds these sections, the first of them the strictest. -/
structure Holds (c : Chunk) (xs : List Item) : Prop where
  run : Run xs
  align : ∃ x ys, xs = x :: ys ∧ c.align.val = x.align
  size : c.size.val = (pack 0 xs).2

/-- A section that the run can take goes where packing puts it. -/
theorem holds_next {c new : Chunk} {xs : List Item} {a advance o : Std.U64} (h : Holds c xs)
    (pc : Power c.align) (pa : Power a) (le : a.val ≤ c.align.val) (ran : c.reserve a advance = ok (.Ok o,new)) :
    Holds new (xs ++ [⟨a.val,advance.val⟩]) ∧
      (pack 0 (xs ++ [⟨a.val,advance.val⟩])).1 = (pack 0 xs).1 ++ [o.val] := by
  obtain ⟨r,new',run,value⟩ := reserve_exact c a advance pa
  have eq := ran.symm.trans run
  simp only [ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  split at value
  swap
  · obtain ⟨_,no⟩ := value
    cases no
  obtain ⟨o',same,start,kept,stop⟩ := value
  cases same
  obtain ⟨⟨_,_,_,all⟩,⟨x,ys,rfl,first⟩,size⟩ := h
  have append := RunPacking.pack_append 0 (x :: ys) [⟨a.val,advance.val⟩]
  rw [append]
  rw [size] at start
  simp only [pack] at append ⊢
  refine ⟨⟨⟨x,ys ++ [⟨a.val,advance.val⟩],rfl,?_⟩,⟨x,ys ++ [⟨a.val,advance.val⟩],rfl,?_⟩,?_⟩,?_⟩
  · intro y m
    rcases List.mem_append.mp m with m | m
    · rename_i eq _
      cases eq
      exact all y m
    · obtain rfl := List.mem_singleton.mp m
      exact ⟨pa.pos,first ▸ pa.dvd pc le⟩
  · rw [kept]
    exact first
  · rw [stop,start,append]
    simp only [pack]
  · simp only [start,pack]

/-- The first section starts a run. Every run after it starts empty and takes its first section the same way. -/
theorem holds_first (c : Chunk) (advance : Std.U64) (size : c.size = advance) (pos : 0 < c.align.val) :
    Holds c [⟨c.align.val,advance.val⟩] := by
  have zero : up c.align.val 0 = 0 := Nat.le_antisymm (RunPacking.up_least pos (Nat.le_refl 0) (Nat.zero_mod _)) (Nat.zero_le _)
  exact ⟨⟨_,[],rfl,fun y m => by obtain rfl := List.mem_singleton.mp m; exact ⟨pos,Nat.dvd_refl _⟩⟩,⟨_,[],rfl,rfl⟩,
    by simp [size,pack,zero]⟩

#print axioms choose_exact
#print axioms holds_next
#print axioms holds_first
#print axioms reserve_exact
end ChunkRuns
