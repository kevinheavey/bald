import LayoutAssignSymbols
import LoopRounds
import Straight

/-! The output symbol table lists all local symbols and then all others, each group in the given order. Workers handle fixed
chunks of positions: each first counts its records, and the sums give every group of every chunk its own slots. -/
open Aeneas Aeneas.Std Result
open bald_layout_assign_symbols
namespace SymbolRuns
variable {T L : Type} {N : Std.Usize}

/-- The records at the positions `order` lists, or at every position if it is empty. Some positions have none. -/
def rows (c : SymbolChunks T L) : List (Option T) :=
  if c.order.val = [] then c.records.val else c.order.val.map fun p => (c.records.val[p.val]?).join

/-- The table can be read: every listed position is inside, and `loc` tells which records are local. -/
structure Reads (fn : core.ops.function.Fn L T Bool) (c : SymbolChunks T L) (loc : T → Bool) : Prop where
  listed : ∀ p ∈ c.order.val, p.val < c.records.val.length
  tells : ∀ x, fn.call c.local x = ok (loc x)

/-- The positions of chunk `k`. -/
def lo (N : Std.Usize) (k : Nat) : Nat := k * N.val
def hi (N : Std.Usize) (c : SymbolChunks T L) (k : Nat) : Nat := min ((k+1) * N.val) (rows c).length

/-- The records of chunk `k`, in order. -/
def chunk (N : Std.Usize) (c : SymbolChunks T L) (k : Nat) : List T := (((rows c).take ((k+1) * N.val)).drop (k * N.val)).filterMap id

variable {fn : core.ops.function.Fn L T Bool} {copies : core.marker.Copy T} {loc : T → Bool}

private theorem record_exact (c : SymbolChunks T L) (r : Reads fn c loc) (p : Std.Usize) (h : p.val < (rows c).length) :
    SymbolChunks.record copies fn c p = ok (rows c)[p.val] := by
  unfold SymbolChunks.record
  by_cases e : c.order.val = []
  · have blank : core.slice.Slice.is_empty c.order = ok true := by simp [core.slice.Slice.is_empty,e]
    have is : rows c = c.records.val := by simp [rows,e]
    obtain ⟨x,run,val⟩ := Straight.result (Slice.index_usize_spec c.records p (by simpa [is] using h))
    simp only [blank,bind_ok,ite_true,run,core.option.Option.as_ref,val]
    simp [is]
  · have some_ : core.slice.Slice.is_empty c.order = ok false := by simp [core.slice.Slice.is_empty,e]
    have is : rows c = c.order.val.map fun p => (c.records.val[p.val]?).join := by simp [rows,e]
    have inside : p.val < c.order.val.length := by simpa [is] using h
    obtain ⟨q,run,at_⟩ := Straight.result (Slice.index_usize_spec c.order p inside)
    have there : q.val < c.records.val.length := r.listed q (by rw [at_]; exact List.getElem_mem _)
    obtain ⟨x,run2,val⟩ := Straight.result (Slice.index_usize_spec c.records q there)
    simp only [some_,bind_ok,Bool.false_eq_true,ite_false,run,run2,core.option.Option.as_ref,val]
    simp [is,← at_,List.getElem?_eq_getElem there]

set_option linter.unusedSimpArgs false in
private theorem positions_exact (c : SymbolChunks T L) (k : Std.Usize) (small : k.val + 1 ≤ Std.Usize.max) (fits : (k.val+1) * N.val ≤ Std.Usize.max) :
    ∃ a b, SymbolChunks.positions N copies fn c k = ok ⟨a,b⟩ ∧ a.val = lo N k.val ∧ b.val = hi N c k.val := by
  have low : k.val * N.val ≤ Std.Usize.max := (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans fits
  have next : k.val + (1#usize : Std.Usize).val ≤ Std.Usize.max := small
  obtain ⟨a,run1,wrap1,is1⟩ := Straight.timesSize k N low
  obtain ⟨n,run2,wrap2,is2⟩ := Straight.plusSize k 1#usize next
  have one : n.val = k.val + 1 := is2
  obtain ⟨e,run3,wrap3,is3⟩ := Straight.timesSize n N (by rw [one]; exact fits)
  have least (x y : Std.Usize) : (core.cmp.impls.OrdUsize.min x y).val = min x.val y.val := by
    simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
  have len : ∃ l : Std.Usize, (do
      let b ← core.slice.Slice.is_empty c.order
      if b then ok (Slice.len c.records) else ok (Slice.len c.order)) = ok l ∧ l.val = (rows c).length := by
    by_cases e : c.order.val = []
    · exact ⟨Slice.len c.records,by simp [core.slice.Slice.is_empty,e],by simp [rows,e]⟩
    · exact ⟨Slice.len c.order,by simp [core.slice.Slice.is_empty,e],by simp [rows,e]⟩
  obtain ⟨l,run,isl⟩ := len
  refine ⟨a,core.cmp.impls.OrdUsize.min e l,?_,is1,by rw [least,is3,one,isl]; rfl⟩
  unfold SymbolChunks.positions
  have chain (f : Std.Usize → Result (core.ops.range.Range Std.Usize)) : (do
      let b ← core.slice.Slice.is_empty c.order
      let len ← if b then ok (Slice.len c.records) else ok (Slice.len c.order)
      f len) = f l := (bind_assoc_eq _ _ _).symm.trans (Straight.pass run f)
  refine (chain _).trans ?_
  simp only [bind_ok,run1,run2,run3,wrap1,wrap2,wrap3,lift]

/-- What positions `a` to `b` hold. -/
def span (c : SymbolChunks T L) (a b : Nat) : List (Option T) := ((rows c).take b).drop a

private theorem span_cons (c : SymbolChunks T L) {a b : Nat} (h : a < b) (inside : b ≤ (rows c).length) :
    span c a b = (rows c)[a] :: span c (a+1) b := by
  unfold span
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

private theorem span_nil (c : SymbolChunks T L) {a b : Nat} (h : ¬ a < b) : span c a b = [] := by
  unfold span
  rw [List.drop_eq_nil_iff,List.length_take]; omega

theorem chunk_span (N : Std.Usize) (c : SymbolChunks T L) (k : Nat) : chunk N c k = (span c (lo N k) (hi N c k)).filterMap id := by
  unfold chunk span lo hi
  rw [← List.take_eq_take_min]

set_option linter.unusedSimpArgs false in
/-- A chunk's counts are its records and its local ones. -/
theorem count_exact (c : SymbolChunks T L) (r : Reads fn c loc) (k : Std.Usize) (small : k.val + 1 ≤ Std.Usize.max) (fits : (k.val+1) * N.val ≤ Std.Usize.max) :
    ∃ a b, SymbolChunks.count N copies fn c k = ok (a,b) ∧ a.val = (chunk N c k.val).length ∧ b.val = (chunk N c k.val).countP loc := by
  obtain ⟨start,stop,place,is_lo,is_hi⟩ := positions_exact (copies := copies) (fn := fn) c k small fits
  have inside : stop.val ≤ (rows c).length := by rw [is_hi]; exact Nat.min_le_right _ _
  unfold SymbolChunks.count SymbolChunks.count_loop
  simp only [place,bind_ok]
  rw [chunk_span N,← is_lo,← is_hi]
  suffices walk : ∀ (n : Nat) (start present locals : Std.Usize), stop.val - start.val = n →
      present.val + (span c start.val stop.val).length ≤ Std.Usize.max → locals.val + (span c start.val stop.val).length ≤ Std.Usize.max →
      ∃ a b, loop (fun (iter,present,locals) => SymbolChunks.count_loop.body copies fn c c.local iter present locals)
          (⟨start,stop⟩,present,locals) = ok (a,b) ∧ a.val = present.val + ((span c start.val stop.val).filterMap id).length ∧
        b.val = locals.val + ((span c start.val stop.val).filterMap id).countP loc by
    have room : (0#usize : Std.Usize).val + (span c start.val stop.val).length ≤ Std.Usize.max := by
      have := stop.hBounds
      have : (span c start.val stop.val).length ≤ stop.val := by simp [span]
      have : stop.val ≤ Std.Usize.max := by scalar_tac
      simp; omega
    obtain ⟨a,b,run,ha,hb⟩ := walk _ start 0#usize 0#usize rfl room room
    exact ⟨a,b,run,by simpa using ha,by simpa using hb⟩
  have split (x : Option T) (xs : List (Option T)) :
      ((x :: xs).filterMap id).length = ([x].filterMap id).length + (xs.filterMap id).length ∧
      ((x :: xs).filterMap id).countP loc = ([x].filterMap id).countP loc + (xs.filterMap id).countP loc := by
    cases x with
    | none => simp
    | some x => cases e : loc x <;> simp [e,Nat.add_comm]
  intro n
  induction n with
  | zero =>
    intro start present locals z _ _
    have out : ¬ start.val < stop.val := by omega
    refine ⟨present,locals,LoopRounds.last ?_,?_,?_⟩
    · simp [SymbolChunks.count_loop.body,LoopRounds.noNumber _ _ out]
    · simp [span_nil c out]
    · simp [span_nil c out]
  | succ n ih =>
    intro start present locals z room1 room2
    have more : start.val < stop.val := by omega
    obtain ⟨next,is,number⟩ := LoopRounds.number start stop more
    rw [span_cons c more inside] at room1 room2 ⊢
    simp only [List.length_cons] at room1 room2
    have own := record_exact (copies := copies) c r start (by omega)
    have go (d e : Std.Usize) (small : d.val ≤ 1 ∧ e.val ≤ 1) (seen : SymbolChunks.tally copies fn c start = ok (d,e))
        (one : d.val = ([(rows c)[start.val]].filterMap id).length) (two : e.val = ([(rows c)[start.val]].filterMap id).countP loc) :
        ∃ a b, loop (fun (iter,present,locals) => SymbolChunks.count_loop.body copies fn c c.local iter present locals)
          (⟨start,stop⟩,present,locals) = ok (a,b) ∧
          a.val = present.val + (((rows c)[start.val] :: span c (start.val+1) stop.val).filterMap id).length ∧
          b.val = locals.val + (((rows c)[start.val] :: span c (start.val+1) stop.val).filterMap id).countP loc := by
      obtain ⟨p1,add1,wrap1,is1⟩ := Straight.plusSize present d (by omega)
      obtain ⟨l1,add2,wrap2,is2⟩ := Straight.plusSize locals e (by omega)
      obtain ⟨a,b,run,ha,hb⟩ := ih next p1 l1 (by omega) (by rw [is]; omega) (by rw [is]; omega)
      refine ⟨a,b,(LoopRounds.more ?_).trans run,?_,?_⟩
      · simp only [SymbolChunks.count_loop.body,number,bind_ok]
        refine (Straight.pass seen _).trans ?_
        simp [add1,add2,wrap1,wrap2,lift]
      · rw [ha,is1,one,is,(split (rows c)[start.val] (span c (start.val+1) stop.val)).1]; omega
      · rw [hb,is2,two,is,(split (rows c)[start.val] (span c (start.val+1) stop.val)).2]; omega
    obtain row | ⟨x,row⟩ := Option.eq_none_or_eq_some (rows c)[start.val]
    · exact go 0#usize 0#usize (by simp) (by simp [SymbolChunks.tally,own,row]) (by simp [row]) (by simp [row])
    · refine go 1#usize (core.convert.num.FromUsizeBool.from (loc x)) ?_ (by simp [SymbolChunks.tally,own,row,r.tells,lift]) (by simp [row]) ?_
      · cases loc x <;> simp [core.convert.num.FromUsizeBool.from]
      · cases e : loc x <;> simp [core.convert.num.FromUsizeBool.from,row,e]

/-- Whether a record belongs to the run. -/
def member (loc : T → Bool) (whole group : Bool) (x : T) : Bool := whole || loc x == group

set_option linter.unusedSimpArgs false in
private theorem chosen_exact (c : SymbolChunks T L) (r : Reads fn c loc) (whole group : Bool) (p : Std.Usize) (h : p.val < (rows c).length) :
    SymbolChunks.chosen copies fn c p whole group = ok ((rows c)[p.val].filter (member loc whole group)) := by
  unfold SymbolChunks.chosen
  rw [record_exact c r p h]
  cases row : (rows c)[p.val] with
  | none => simp
  | some x =>
    simp only [bind_ok,r.tells,Option.filter,member]
    by_cases g : loc x = group <;> cases whole <;> simp [g]

set_option linter.unusedSimpArgs false in
/-- The next record of a run: the first one from `start` on in its group, and the position after it. -/
theorem take_exact (c : SymbolChunks T L) (r : Reads fn c loc) (stop : Std.Usize) (inside : stop.val ≤ (rows c).length)
    (whole group : Bool) (x : T) (xs : List T) (start : Std.Usize)
    (left : ((span c start.val stop.val).filterMap id).filter (member loc whole group) = x :: xs) :
    ∃ next, SymbolChunks.take copies fn c start stop whole group = ok (x,next) ∧
      ((span c next.val stop.val).filterMap id).filter (member loc whole group) = xs := by
  unfold SymbolChunks.take SymbolChunks.take_loop
  suffices walk : ∀ (n : Nat) (start : Std.Usize), stop.val - start.val = n →
      ((span c start.val stop.val).filterMap id).filter (member loc whole group) = x :: xs →
      ∃ next, loop (fun p => SymbolChunks.take_loop.body copies fn c c.local stop whole group p) start = ok (x,next) ∧
        ((span c next.val stop.val).filterMap id).filter (member loc whole group) = xs by
    exact walk _ start rfl left
  intro n
  induction n with
  | zero =>
    intro start z left
    rw [span_nil c (by omega)] at left
    simp at left
  | succ n ih =>
    intro start z left
    have more : start.val < stop.val := by omega
    have room : start.val + (1#usize : Std.Usize).val ≤ Std.Usize.max := by
      have : stop.val ≤ Std.Usize.max := by scalar_tac
      have : (1#usize : Std.Usize).val = 1 := rfl
      omega
    obtain ⟨p,add,wrap,is⟩ := Straight.plusSize start 1#usize room
    have is : p.val = start.val + 1 := is
    have asked := chosen_exact (copies := copies) c r whole group start (by omega)
    have body : SymbolChunks.take_loop.body copies fn c c.local stop whole group start =
        ok (match (rows c)[start.val].filter (member loc whole group) with
          | none => .cont p
          | some y => .done (y,p)) := by
      unfold SymbolChunks.take_loop.body
      rw [Straight.holds _ (by simpa using more)]
      simp only [add,wrap,bind_ok,lift]
      refine (Straight.pass asked _).trans ?_
      generalize (rows c)[start.val].filter (member loc whole group) = q
      cases q <;> rfl
    rw [span_cons c more inside,← is] at left
    cases row : (rows c)[start.val] with
    | none =>
      rw [row] at left body
      obtain ⟨next,run,rest⟩ := ih p (by omega) (by simpa using left)
      exact ⟨next,(LoopRounds.more body).trans run,rest⟩
    | some y =>
      rw [row] at left body
      by_cases yes : member loc whole group y
      · simp only [List.filterMap_cons_some (show id (some y) = some y from rfl),List.filter_cons_of_pos yes,List.cons.injEq] at left
        obtain ⟨rfl,rest⟩ := left
        exact ⟨p,LoopRounds.last (by rw [body]; simp [Option.filter,yes]),rest⟩
      · simp only [List.filterMap_cons_some (show id (some y) = some y from rfl),List.filter_cons_of_neg yes] at left
        obtain ⟨next,run,rest⟩ := ih p (by omega) left
        exact ⟨next,(LoopRounds.more (by rw [body]; simp [Option.filter,yes])).trans run,rest⟩

/-- A run reads its records with this many calls of `take`. -/
def takes (copies : core.marker.Copy T) (fn : core.ops.function.Fn L T Bool) (c : SymbolChunks T L) (stop : Std.Usize)
    (whole group : Bool) : Nat → Std.Usize → Result (List T)
  | 0, _ => ok []
  | n+1, start => do
    let (x,next) ← SymbolChunks.take copies fn c start stop whole group
    let xs ← takes copies fn c stop whole group n next
    ok (x :: xs)

private theorem takes_exact (c : SymbolChunks T L) (r : Reads fn c loc) (stop : Std.Usize) (inside : stop.val ≤ (rows c).length)
    (whole group : Bool) (xs : List T) (start : Std.Usize)
    (left : ((span c start.val stop.val).filterMap id).filter (member loc whole group) = xs) :
    takes copies fn c stop whole group xs.length start = ok xs := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨next,run,rest⟩ := take_exact (copies := copies) c r stop inside whole group x xs start left
    simp only [List.length_cons,takes,run,bind_ok]
    simp [ih next rest]

/-- The size of a group of a chunk with these counts. -/
def size (p : Std.Usize × Std.Usize) (group : Bool) : Nat := if group then p.2.val else p.1.val - p.2.val

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- The first runs are the local groups of all chunks, and the others the rest of the same chunks. -/
theorem run_exact (counts : Slice (Std.Usize × Std.Usize)) (k : Nat) (h : k < counts.val.length) (group : Bool) (i : Std.Usize)
    (is : i.val = if group then k else counts.val.length + k) (le : counts.val[k].2.val ≤ counts.val[k].1.val) :
    ∃ run, Run.of i counts = ok run ∧ run.chunk.val = k ∧ run.local = group ∧ run.size.val = size counts.val[k] group ∧
      (run.whole = true ↔ run.size = counts.val[k].1) := by
  obtain ⟨rest,sub1,sub2,isRest⟩ := Straight.minusSize counts.val[k].1 counts.val[k].2 le
  cases group with
  | true =>
    have i_lt : i < Slice.len counts := by simp at is; simp; omega
    obtain ⟨p,read,val⟩ := Straight.result (Slice.index_usize_spec counts i (by simp at is; show i.val < counts.val.length; omega))
    have val : p = counts.val[k] := by simp at is; simp [val,is]
    refine ⟨⟨i,true,p.2,p.2 = p.1⟩,?_,by simpa using is,rfl,by simp [size,val],by simp [val]⟩
    simp [Run.of,i_lt,read]
    rfl
  | false =>
    have i_ge : ¬ i < Slice.len counts := by simp at is; simp; omega
    obtain ⟨j,sub3,sub4,isJ⟩ := Straight.minusSize i (Slice.len counts) (by simp at is; simp; omega)
    have isJ : j.val = k := by simp at is isJ; omega
    obtain ⟨p,read,val⟩ := Straight.result (Slice.index_usize_spec counts j (by show j.val < counts.val.length; omega))
    have val : p = counts.val[k] := by simp [val,isJ]
    refine ⟨⟨j,false,rest,rest = p.1⟩,?_,isJ,rfl,by simp [size,isRest],by simp [val]⟩
    simp only [Run.of,i_ge,ite_false,sub3,sub4,bind_ok,read,lift,decide_false,Bool.false_eq_true]
    rw [val]
    first
      | exact Straight.pass sub1 _
      | exact congrArg (fun n : Std.Usize => ok (⟨j,false,n,decide (n = counts.val[k].1)⟩ : Run)) sub2

/-- Each run gives the records of its group and chunk in the given order, for any table. Its size comes from the counts, so
`take` never runs out. -/
theorem taken_in_order (c : SymbolChunks T L) (r : Reads fn c loc) (counts : Slice (Std.Usize × Std.Usize)) (k : Nat)
    (h : k < counts.val.length) (group : Bool) (i : Std.Usize) (is : i.val = if group then k else counts.val.length + k)
    (counted : ∀ n : Std.Usize, n.val = k → SymbolChunks.count N copies fn c n = ok counts.val[k])
    (small : k + 1 ≤ Std.Usize.max) (fits : (k+1) * N.val ≤ Std.Usize.max) :
    ∃ run start stop, Run.of i counts = ok run ∧ SymbolChunks.positions N copies fn c run.chunk = ok ⟨start,stop⟩ ∧
      run.local = group ∧
      takes copies fn c stop run.whole run.local run.size.val start = ok ((chunk N c k).filter (loc · == group)) := by
  let n : Std.Usize := UScalar.ofNatCore (ty := .Usize) k (Nat.lt_trans h (by have := (Slice.len counts).hBounds; simpa using this))
  have isN : n.val = k := rfl
  obtain ⟨a,b,run,ha,hb⟩ := count_exact (copies := copies) (N := N) c r n small fits
  rw [counted n isN] at run
  have pair : counts.val[k] = (a,b) := by simpa using run
  rw [isN] at ha hb
  have le : b.val ≤ a.val := by rw [ha,hb]; exact List.countP_le_length
  obtain ⟨run,of,isC,isL,isS,isW⟩ := run_exact counts k h group i is (by rw [pair]; exact le)
  obtain ⟨start,stop,place,isLo,isHi⟩ := positions_exact (copies := copies) (fn := fn) (N := N) c run.chunk (by rw [isC]; exact small) (by rw [isC]; exact fits)
  refine ⟨run,start,stop,of,place,isL,?_⟩
  have inside : stop.val ≤ (rows c).length := by rw [isHi]; exact Nat.min_le_right _ _
  have all : (span c start.val stop.val).filterMap id = chunk N c k := by rw [chunk_span,isLo,isHi,isC]
  rw [pair] at isS isW
  have others : ((chunk N c k).filter (loc · == group)).length = run.size.val := by
    rw [isS,size,ha,hb]
    have split := List.length_eq_countP_add_countP loc (l := chunk N c k)
    cases group with
    | true => simp [List.countP_eq_length_filter]
    | false =>
      have : (chunk N c k).countP (fun x => decide ¬ loc x = true) = ((chunk N c k).filter (loc · == false)).length := by
        rw [List.countP_eq_length_filter]; congr 2
      rw [← this]; simp only [Bool.false_eq_true,ite_false]; exact (Nat.sub_eq_of_eq_add' split).symm
  have same : ((span c start.val stop.val).filterMap id).filter (member loc run.whole run.local) = (chunk N c k).filter (loc · == group) := by
    rw [all,isL]
    cases w : run.whole with
    | false => rfl
    | true =>
      have full : ((chunk N c k).filter (loc · == group)).length = (chunk N c k).length := by
        rw [others,isW.mp w,ha]
      rw [List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp full)]
      exact List.filter_eq_self.mpr fun _ _ => rfl
  rw [← others]
  exact takes_exact c r stop inside run.whole run.local _ start same

/-- The runs of one group over all chunks give every record of the group once, in the given order. -/
theorem all_chunks (N : Std.Usize) (c : SymbolChunks T L) (keep : T → Bool) (n : Nat) (enough : (rows c).length ≤ n * N.val) :
    (List.range n).flatMap (fun k => (chunk N c k).filter keep) = ((rows c).filterMap id).filter keep := by
  have upto : ∀ n, (List.range n).flatMap (fun k => (chunk N c k).filter keep) =
      (((rows c).take (n * N.val)).filterMap id).filter keep := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,ih]
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,chunk]
      rw [← List.filter_append,← List.filterMap_append]
      congr 2
      have : (rows c).take (n * N.val) = ((rows c).take ((n+1) * N.val)).take (n * N.val) := by
        rw [List.take_take,Nat.min_eq_left (Nat.mul_le_mul_right _ (Nat.le_succ _))]
      rw [this,List.take_append_drop]
  rw [upto,List.take_of_length_le enough]

/-- Where runs of these sizes start after `next`, with the end of each. -/
def ends : Nat → List Nat → List Nat
  | _, [] => []
  | next, s :: ss => (next+s) :: ends (next+s) ss

private theorem ends_append (next : Nat) (a b : List Nat) : ends next (a ++ b) = ends next a ++ ends (next + a.sum) b := by
  induction a generalizing next with
  | nil => simp [ends]
  | cons x a ih => simp [ends,ih,Nat.add_assoc]

private theorem length_ends (next : Nat) (a : List Nat) : (ends next a).length = a.length := by
  induction a generalizing next with
  | nil => rfl
  | cons x a ih => simp [ends,ih]

set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
private theorem group_starts (group : Bool) (counts : List (Std.Usize × Std.Usize)) (iter : core.slice.iter.Iter (Std.Usize × Std.Usize))
    (yields : (core.iter.traits.iterator.IteratorSliceIter _).Yields iter counts) (le : ∀ p ∈ counts, p.2.val ≤ p.1.val)
    (offsets : alloc.vec.Vec Std.Usize) (next : Std.Usize)
    (fits : next.val + (counts.map (size · group)).sum ≤ Std.Usize.max) (room : offsets.val.length + counts.length ≤ Std.Usize.max) :
    ∃ out last, symbol_starts_loop0_loop0 iter offsets next group = ok (out,last) ∧
      out.val.map UScalar.val = offsets.val.map UScalar.val ++ ends next.val (counts.map (size · group)) ∧
      last.val = next.val + (counts.map (size · group)).sum := by
  unfold symbol_starts_loop0_loop0
  induction yields generalizing offsets next with
  | nil stop =>
    exact ⟨offsets,next,LoopRounds.last (by simp only [symbol_starts_loop0_loop0.body,core.slice.iter.IteratorSliceIter.next] at stop ⊢; simp_all),
      by simp [ends],by simp⟩
  | cons step rest ih =>
    rename_i it it' p ps
    have step : core.slice.iter.IteratorSliceIter.next it = ok (some p,it') := step
    simp only [List.map_cons,List.sum_cons,List.length_cons] at fits room ⊢
    have own := le p List.mem_cons_self
    have take : ∃ n : Std.Usize, (if group then ok p.2 else p.1 - p.2) = ok n ∧ n.val = size p group ∧
        (if group then p.2 else p.1.wrapping_sub p.2) = n := by
      cases group with
      | true => exact ⟨p.2,rfl,rfl,rfl⟩
      | false => obtain ⟨n,a,b,c⟩ := Straight.minusSize p.1 p.2 own; exact ⟨n,a,c,b⟩
    obtain ⟨n,sized,isN,sized'⟩ := take
    obtain ⟨next',add1,add2,isNext⟩ := Straight.plusSize next n (by omega)
    obtain ⟨offsets',push,isOffsets⟩ := Straight.result (alloc.vec.Vec.push_spec offsets next' (by omega))
    obtain ⟨out,last,run,isOut,isLast⟩ := ih (fun q hq => le q (List.mem_cons_of_mem _ hq)) offsets' next'
      (by rw [isNext,isN]; omega) (by rw [isOffsets]; simp; omega)
    refine ⟨out,last,(LoopRounds.more ?_).trans run,?_,by rw [isLast,isNext,isN]; omega⟩
    · simp only [symbol_starts_loop0_loop0.body,step,bind_ok]
      obtain ⟨p1,p2⟩ := p
      simp only at sized sized' ⊢
      first
        | rw [sized]; simp [add1,push]
        | cases group <;> simp_all [lift]
    · rw [isOut,isOffsets]; simp [ends,isNext,isN]

set_option linter.unusedSimpArgs false in
/-- The offsets are 0 and the ends of all runs: the local groups of the chunks in order, then the others. -/
theorem starts_exact (counts : Slice (Std.Usize × Std.Usize)) (le : ∀ p ∈ counts.val, p.2.val ≤ p.1.val)
    (fits : (counts.val.map (·.1.val)).sum ≤ Std.Usize.max) (room : 2 * counts.val.length + 1 ≤ Std.Usize.max) :
    ∃ out, symbol_starts counts = ok out ∧
      out.val.map UScalar.val = 0 :: ends 0 (counts.val.map (size · true) ++ counts.val.map (size · false)) := by
  have two : (2#usize : Std.Usize).val * (Slice.len counts).val ≤ Std.Usize.max := by simp; omega
  obtain ⟨m,mul1,mul2,isM⟩ := Straight.timesSize 2#usize (Slice.len counts) two
  have isM : m.val = 2 * counts.val.length := by simpa using isM
  obtain ⟨m',add1,add2,_⟩ := Straight.plusSize m 1#usize (by rw [isM]; simpa using room)
  obtain ⟨first,push,isFirst⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity Std.Usize m') 0#usize (by simp [alloc.vec.Vec.with_capacity]; scalar_tac))
  have isFirst : first.val = [0#usize] := by simpa [alloc.vec.Vec.with_capacity] using isFirst
  have sums : ((counts.val.map (size · true)) ++ counts.val.map (size · false)).sum = (counts.val.map (·.1.val)).sum := by
    rw [List.sum_append]
    generalize counts.val = l at le
    induction l with
    | nil => rfl
    | cons p l ih =>
      have := le p List.mem_cons_self
      have := ih fun q hq => le q (List.mem_cons_of_mem _ hq)
      simp only [List.map_cons,List.sum_cons,size,ite_true,Bool.false_eq_true,ite_false] at *
      omega
  rw [List.sum_append] at sums
  have yields : (core.iter.traits.iterator.IteratorSliceIter _).Yields ⟨counts,0⟩ counts.val := by
    simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice counts 0
  obtain ⟨o1,l1,run1,is1,isL1⟩ := group_starts true counts.val _ yields le first 0#usize (by simp; omega) (by rw [isFirst]; simp; omega)
  have length1 : o1.val.length = counts.val.length + 1 := by
    have := congrArg List.length is1
    simpa [isFirst,length_ends] using this
  obtain ⟨o2,l2,run2,is2,_⟩ := group_starts false counts.val _ yields le o1 l1 (by rw [isL1]; simp; omega) (by rw [length1]; omega)
  refine ⟨o2,?_,by rw [is2,is1,isL1,isFirst,ends_append]; simp⟩
  unfold symbol_starts
  simp only [mul1,mul2,add1,add2,lift,bind_ok,push,core.array.iter.IntoIter.into_iter]
  unfold symbol_starts_loop0
  have into : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter counts = ok ⟨counts,0⟩ := rfl
  refine (LoopRounds.more (y := (⟨[false]⟩,o1,l1)) ?_).trans
    ((LoopRounds.more (y := (⟨[]⟩,o2,l2)) ?_).trans (LoopRounds.last ?_))
  · simp [symbol_starts_loop0.body,core.array.iter.IntoIter.next,into,run1]
  · simp [symbol_starts_loop0.body,core.array.iter.IntoIter.next,into,run2]
  · simp [symbol_starts_loop0.body,core.array.iter.IntoIter.next]

#print axioms count_exact
#print axioms starts_exact
#print axioms run_exact
#print axioms take_exact
#print axioms taken_in_order
#print axioms all_chunks
end SymbolRuns
