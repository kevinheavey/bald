import PartialLoop
import WindowGaps
import InputPatchSpans

/-! **What a patch copies in a section that a link deleted code from** (`gap_copies`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_patch_spans WindowGaps
open core.iter.traits.iterator
open PartialLoop (bound)
namespace DeletedGaps

def num (w : PatchWindow) : Nat × Nat := (w.start.val,w.end.val)
/-- A deleted range: its start and its length. -/
abbrev Cut := Std.U32 × Std.U32
/-- The bytes that these ranges have. -/
def total (l : List Cut) : Nat := (l.map (·.2.val)).sum

theorem total_append (a b : List Cut) : total (a ++ b) = total a + total b := by simp [total]

/-- The ranges are not empty, lie between `lo` and `hi`, and each starts behind the ones before it. -/
def Between (lo hi : Nat) (l : List Cut) : Prop :=
  (∀ d ∈ l, 0 < d.2.val ∧ lo ≤ d.1.val ∧ d.1.val + d.2.val ≤ hi) ∧ l.Pairwise fun d e => d.1.val + d.2.val ≤ e.1.val

/-- The first `n` deletions lie before the copy and the others behind it. It moves down by the bytes of the first ones. -/
def Moved (cuts : List Cut) (c : GapCopy) : Prop :=
  ∃ n ≤ cuts.length, c.output_start.val + total (cuts.take n) = c.input_start.val ∧
    (∀ d ∈ cuts.take n, d.1.val + d.2.val ≤ c.input_start.val) ∧ ∀ d ∈ cuts.drop n, c.input_end.val ≤ d.1.val

private theorem Moved.more {a b : List Cut} {c : GapCopy} (h : Moved a c) (behind : ∀ d ∈ b, c.input_end.val ≤ d.1.val) : Moved (a ++ b) c := by
  obtain ⟨n,le,at_,before,after⟩ := h
  refine ⟨n,by simp; omega,by rwa [List.take_append_of_le_length le],by rwa [List.take_append_of_le_length le],fun d m => ?_⟩
  rw [List.drop_append_of_le_length le] at m
  exact (List.mem_append.mp m).elim (after d) (behind d)

private theorem inj {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem take_next {α : Type} {l : List α} {n : Nat} {x : α} (h : l[n]? = some x) : l.take (n+1) = l.take n ++ [x] := by
  rw [List.take_add_one,h]; rfl

/-- One of the two operations of the overflow modes. -/
macro "either_" : tactic => `(tactic| first | exact Or.inl rfl | exact Or.inr rfl)

/-- Use a step for the addition that this mode has. -/
macro "added" goes:ident body:ident y:ident : tactic => `(tactic| (
  first
    | (have done_ := $goes (fun a b => a + b) (fun _ _ => by either_) $body; cases $y:ident <;> exact done_)
    | (have done_ := $goes (fun a b => lift (a.wrapping_add b)) (fun _ _ => by either_) $body; cases $y:ident <;> exact done_)))

/-- A sum that fits, with and without overflow checks. -/
private theorem fit_sum {a b x : Std.Usize} {r : Result Std.Usize} (h : r = ok x) (added : r = a + b ∨ r = lift (a.wrapping_add b))
    (fits : a.val + b.val ≤ Std.Usize.max) : x.val = a.val + b.val := by
  rcases added with rfl | rfl
  · have := UScalar.add_equiv a b
    rw [h] at this
    exact this.2.1
  · obtain rfl := inj h
    rw [Std.Usize.wrapping_add_val_eq a b]
    refine Nat.mod_eq_of_lt ?_
    have : 0 < 2 ^ System.Platform.numBits := by positivity
    simp only [UScalar.size,Std.Usize.max,Usize.numBits,UScalarTy.Usize_numBits_eq] at fits ⊢
    omega

/-- The deletions up to `n` are those up to `next` and some between `lo` and `hi`. The first ones have `removed` bytes. -/
private def Taken (cuts : List Cut) (next lo hi n removed : Nat) : Prop :=
  removed = total (cuts.take n) ∧ removed ≤ hi ∧ lo ≤ hi ∧ n ≤ cuts.length ∧ ∃ new, cuts.take n = cuts.take next ++ new ∧ Between lo hi new

/-- The loop over the deletions of one window. -/
private theorem within {cuts : Slice Cut} {len at_ hi lo next removed : Std.Usize} {a r n} (sum : removed.val = total (cuts.val.take next.val))
    (low : removed.val ≤ lo.val) (up : lo.val ≤ hi.val) (top : next.val ≤ cuts.val.length)
    (run : gap_copies_loop0_loop1 next cuts len at_ removed hi lo = ok (a,r,n,none)) :
    a = hi ∧ Taken cuts.val next.val lo.val hi.val n.val r.val ∧ (hi.val = len.val → cuts.val.length ≤ n.val) := by
  unfold gap_copies_loop0_loop1 at run
  refine PartialLoop.returns (fun x : Std.Usize × Std.Usize × Std.Usize => Taken cuts.val next.val lo.val x.2.2.val x.1.val x.2.1.val ∧ x.2.2.val ≤ hi.val)
    (fun y => ∀ a r n, y = (a,r,n,none) → a = hi ∧ Taken cuts.val next.val lo.val hi.val n.val r.val ∧ (hi.val = len.val → cuts.val.length ≤ n.val)) ?_
    ⟨⟨sum,low,Nat.le_refl _,top,[],by simp,by simp,.nil⟩,up⟩ run a r n rfl
  rintro ⟨n,r,p⟩ y ⟨⟨sum,low,lo_,top,new,ends,each,order⟩,up⟩ body
  dsimp only at sum low lo_ top ends each up
  unfold gap_copies_loop0_loop1.body at body
  obtain ⟨o,eo,body⟩ := bound body
  have got_ : o = cuts.val[n.val]? := by
    simp [core.slice.Slice.get] at eo
    exact eo.symm
  -- The loop ends with this window.
  have stops (all : hi.val = len.val → cuts.val.length ≤ n.val) : ∀ a r' n', (hi,r,n,(none : Option (Option (alloc.vec.Vec GapCopy)))) = (a,r',n',none) →
      a = hi ∧ Taken cuts.val next.val lo.val hi.val n'.val r'.val ∧ (hi.val = len.val → cuts.val.length ≤ n'.val) := by
    rintro _ _ _ ⟨⟩
    exact ⟨rfl,⟨sum,by omega,by omega,top,new,ends,fun d m => by have := each d m; omega,order⟩,all⟩
  cases o with
  | none =>
    obtain rfl := inj body
    exact stops fun _ => List.getElem?_eq_none_iff.mp got_.symm
  | some d =>
    obtain ⟨start,count⟩ := d
    have lt := (List.getElem?_eq_some_iff.mp got_.symm).1
    dsimp only at body
    obtain ⟨s,es,body⟩ := bound body
    obtain rfl := inj es
    have wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
    -- The deletion lies in the window, and the loop goes on behind it.
    have goes (plus : Std.Usize → Std.Usize → Result Std.Usize) (is : ∀ a b, plus a b = a + b ∨ plus a b = lift (a.wrapping_add b)) (body : (do
        let i ← lift (UScalar.cast .Usize count)
        let o1 ← lift (Usize.checked_add (UScalar.cast .Usize start) i)
        let cf ← core.option.Try.branch o1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if UScalar.cast .Usize start < p then ok (done (at_,r,n,some none))
          else if val > hi then ok (done (at_,r,n,some none))
          else if count = 0#u32 then ok (done (at_,r,n,some none))
          else do
            let i1 ← lift (UScalar.cast .Usize count)
            let removed1 ← plus r i1
            let next1 ← plus n 1#usize
            ok (cont (next1,removed1,val))
        | core.ops.control_flow.ControlFlow.Break residual => do
          let o2 ← core.option.FromResidual.from_residual (alloc.vec.Vec GapCopy) residual
          ok (done (at_,r,n,some o2))) = ok y) : match (generalizing := false) y with
          | cont x => Taken cuts.val next.val lo.val x.2.2.val x.1.val x.2.1.val ∧ x.2.2.val ≤ hi.val
          | done y => ∀ a r n, y = (a,r,n,none) → a = hi ∧ Taken cuts.val next.val lo.val hi.val n.val r.val ∧ (hi.val = len.val → cuts.val.length ≤ n.val) := by
      obtain ⟨c,ec,body⟩ := bound body
      obtain rfl := inj ec
      obtain ⟨e,ee,body⟩ := bound body
      have sum_ := Usize.checked_add_bv_spec (UScalar.cast .Usize start) (UScalar.cast .Usize count)
      rw [inj ee] at sum_
      obtain ⟨cf,ecf,body⟩ := bound body
      cases e with
      | none =>
        obtain rfl := inj ecf
        obtain ⟨o,eo,body⟩ := bound body
        obtain rfl := inj eo
        obtain rfl := inj body
        rintro _ _ _ ⟨⟩
      | some e =>
        obtain rfl := inj ecf
        dsimp only at body sum_
        have end_ : e.val = start.val + count.val := by have := sum_.2.1; rwa [wide,wide] at this
        split at body
        · obtain rfl := inj body; rintro _ _ _ ⟨⟩
        rename_i behind
        split at body
        · obtain rfl := inj body; rintro _ _ _ ⟨⟩
        rename_i fits
        split at body
        · obtain rfl := inj body; rintro _ _ _ ⟨⟩
        rename_i some_
        have behind : p.val ≤ start.val := by have : ¬ (UScalar.cast .Usize start).val < p.val := behind; rw [wide] at this; omega
        have fits : e.val ≤ hi.val := by scalar_tac
        have some_ : 0 < count.val := by
          rcases Nat.eq_zero_or_pos count.val with h | h
          · exact absurd (UScalar.eq_of_val_eq h) some_
          · exact h
        obtain ⟨c,ec,body⟩ := bound body
        obtain rfl := inj ec
        obtain ⟨r',er,body⟩ := bound body
        obtain ⟨n',en,body⟩ := bound body
        obtain rfl := inj body
        have r_ : r'.val = r.val + count.val := by
          have := fit_sum (a := r) (b := UScalar.cast .Usize count) er (is _ _) (by rw [wide]; scalar_tac)
          rwa [wide] at this
        have n_ : n'.val = n.val + 1 := fit_sum (a := n) (b := 1#usize) en (is _ _) (by have := cuts.property; scalar_tac)
        have more := take_next got_.symm
        refine ⟨⟨?_,?_,?_,?_,new ++ [(start,count)],?_,?_,?_⟩,fits⟩ <;> try dsimp only
        · rw [n_,more,total_append,r_,sum]; simp [total]
        · omega
        · omega
        · omega
        · rw [n_,more,ends,List.append_assoc]
        · intro d m
          rcases List.mem_append.mp m with m | m
          · have := each d m; omega
          · obtain rfl := List.mem_singleton.mp m
            dsimp only; omega
        · refine List.pairwise_append.mpr ⟨order,by simp,fun a ma b mb => ?_⟩
          obtain rfl := List.mem_singleton.mp mb
          have := each a ma
          dsimp only; omega
    split at body
    · rename_i past
      split at body
      · rename_i more
        obtain rfl := inj body
        exact stops fun h => by have : hi.val < len.val := more; omega
      · added goes body y
    · added goes body y

/-- The inner loop has no copies of its own to return. -/
private theorem refused {cuts : Slice Cut} {len at_ hi lo next removed : Std.Usize} {a r n o}
    (run : gap_copies_loop0_loop1 next cuts len at_ removed hi lo = ok (a,r,n,some o)) : o = none := by
  unfold gap_copies_loop0_loop1 at run
  refine PartialLoop.returns (fun _ => True) (fun y => ∀ o, y.2.2.2 = some o → o = none) ?_ trivial run o rfl
  rintro ⟨n,r,p⟩ y _ body
  unfold gap_copies_loop0_loop1.body at body
  obtain ⟨o,eo,body⟩ := bound body
  cases o with
  | none => obtain rfl := inj body; rintro _ ⟨⟩
  | some d =>
    obtain ⟨s,es,body⟩ := bound body
    repeat' split at body
    all_goals try (obtain rfl := inj body; rintro _ ⟨⟩)
    all_goals
      obtain ⟨c,ec,body⟩ := bound body
      obtain ⟨e,ee,body⟩ := bound body
      obtain ⟨cf,ecf,body⟩ := bound body
      cases e with
      | none =>
        obtain rfl := inj ecf
        obtain ⟨o,eo,body⟩ := bound body
        obtain rfl := inj eo
        obtain rfl := inj body
        rintro _ ⟨⟩; rfl
      | some e =>
        obtain rfl := inj ecf
        dsimp only at body
        repeat' split at body
        all_goals first
          | (obtain rfl := inj body; rintro _ ⟨⟩; rfl)
          | (obtain ⟨_,_,body⟩ := bound body
             obtain ⟨_,_,body⟩ := bound body
             obtain ⟨_,_,body⟩ := bound body
             obtain rfl := inj body
             trivial)

private theorem same_loop : gap_copies_loop0_loop0 = gap_copies_loop0_loop1 := rfl

/-- `l` goes on as `t`, whose windows start at `at_` or behind it: then the windows of both are in order, and the gaps are those of the copies and of `t`. -/
private def Joined (len : Nat) (past : List PatchWindow) (copies : List GapCopy) (at_ : Nat) : Prop :=
  ∀ t : Windows, Ordered len at_ t → Ordered len 0 (past.map num ++ t) ∧
    gaps len 0 (past.map num ++ t) = copies.map (fun c => (c.input_start.val,c.input_end.val)) ++ gaps len at_ t

private theorem closed {len : Nat} : ∀ {at_ : Nat} {l : Windows}, Ordered len at_ (l ++ [(len,len)]) → Ordered len at_ l ∧ gaps len at_ (l ++ [(len,len)]) = gaps len at_ l
  | at_,[],h => by
    refine ⟨h.1,?_⟩
    simp only [List.nil_append,gaps]
    split <;> simp
  | at_,w :: l,h => by
    obtain ⟨a,b,c⟩ := h
    obtain ⟨o,g⟩ := closed c
    exact ⟨⟨a,b,o⟩,by simp only [List.cons_append,gaps]; rw [g]⟩

private abbrev chained := IteratorChain (IteratorSliceIter PatchWindow) (IteratorIntoIterArray PatchWindow 1#usize)

/-- **The copies of a section with deletions.** The windows are in order, each deletion lies in one of them, the copies are the gaps between the
windows, and each moves down by the bytes that were deleted before it. -/
theorem gap_copies_sound {windows : Slice PatchWindow} {cuts : Slice Cut} {len : Std.Usize} {copies} (run : gap_copies windows cuts len = ok (some copies)) :
    Ordered len.val 0 (windows.val.map num) ∧
    copies.val.map (fun c => (c.input_start.val,c.input_end.val)) = gaps len.val 0 (windows.val.map num) ∧
    (∀ c ∈ copies.val, Moved cuts.val c) ∧
    (∀ d ∈ cuts.val, 0 < d.2.val ∧ ∃ w ∈ windows.val.map num, w.1 ≤ d.1.val ∧ d.1.val + d.2.val ≤ w.2) ∧
    cuts.val.Pairwise fun d e => d.1.val + d.2.val ≤ e.1.val := by
  unfold gap_copies at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨it,ei,run⟩ := bound run
  obtain ⟨chain,ec,run⟩ := bound run
  let last : PatchWindow := ⟨len,len⟩
  have yields : chained.Yields chain (windows.val ++ [last]) := by
    unfold core.slice.Slice.iter at ei
    obtain rfl := inj ei
    simp [Iterator.chain.default,core.array.iter.IntoIter.into_iter] at ec
    subst ec
    have left := Iterator.Yields.ofSlice windows 0
    exact Iterator.Yields.chain left (Iterator.Yields.ofArray 1#usize [last])
  unfold gap_copies_loop0 at run
  have ends := PartialLoop.returns
    (fun x : _ × alloc.vec.Vec GapCopy × Std.Usize × Std.Usize × Std.Usize => ∃ past rest, windows.val ++ [last] = past ++ rest ∧ chained.Yields x.1 rest ∧
      Joined len.val past x.2.1.val x.2.2.1.val ∧ x.2.2.2.1.val = total (cuts.val.take x.2.2.2.2.val) ∧ x.2.2.2.1.val ≤ x.2.2.1.val ∧
      x.2.2.1.val ≤ len.val ∧ x.2.2.2.2.val ≤ cuts.val.length ∧ (past.getLast? = some last → cuts.val.length ≤ x.2.2.2.2.val ∧ x.2.2.1.val = len.val) ∧
      (∀ c ∈ x.2.1.val, c.input_end.val ≤ x.2.2.1.val ∧ Moved (cuts.val.take x.2.2.2.2.val) c) ∧
      (∀ d ∈ cuts.val.take x.2.2.2.2.val, 0 < d.2.val ∧ d.1.val + d.2.val ≤ x.2.2.1.val ∧ ∃ w ∈ past.map num, w.1 ≤ d.1.val ∧ d.1.val + d.2.val ≤ w.2) ∧
      (cuts.val.take x.2.2.2.2.val).Pairwise fun d e => d.1.val + d.2.val ≤ e.1.val)
    (fun r => ∀ copies, r = some copies → ∃ n : Nat, cuts.val.length ≤ n ∧ Joined len.val (windows.val ++ [last]) copies.val len.val ∧
      (∀ c ∈ copies.val, Moved (cuts.val.take n) c) ∧
      (∀ d ∈ cuts.val.take n, 0 < d.2.val ∧ ∃ w ∈ (windows.val ++ [last]).map num, w.1 ≤ d.1.val ∧ d.1.val + d.2.val ≤ w.2) ∧
      (cuts.val.take n).Pairwise fun d e => d.1.val + d.2.val ≤ e.1.val) ?_
    ⟨[],windows.val ++ [last],rfl,yields,fun t h => ⟨by simpa using h,by rw [show (alloc.vec.Vec.with_capacity GapCopy _).val = [] from rfl]; rfl⟩,by simp [total],by simp,by simp,by simp,by simp,
      by simp [alloc.vec.Vec.with_capacity],by simp,by simp⟩ run
  · obtain ⟨n,all,joined,moved,inside,order⟩ := ends copies rfl
    rw [List.take_of_length_le all] at moved inside order
    obtain ⟨o,g⟩ := joined [] (Nat.le_refl _)
    simp only [List.map_append,List.append_nil,List.map_cons,List.map_nil] at o g
    obtain ⟨o,g'⟩ := closed (l := windows.val.map num) o
    refine ⟨o,?_,moved,fun d m => ?_,order⟩
    · have : gaps len.val 0 (windows.val.map num ++ [num last]) = gaps len.val 0 (windows.val.map num) := g'
      rw [this] at g
      simpa [gaps] using g.symm
    · obtain ⟨p,w,mw,a,b⟩ := inside d m
      rw [List.map_append] at mw
      rcases List.mem_append.mp mw with mw | mw
      · exact ⟨p,w,mw,a,b⟩
      · obtain rfl : w = num last := by simpa using mw
        dsimp only [num,last] at a b
        omega
  rintro ⟨it,copies,at_,removed,next⟩ r ⟨past,rest,all,yields,joined,sum,low,top,count,done_,moved,inside,order⟩ body
  dsimp only at all yields joined sum low top count done_ moved inside order
  unfold gap_copies_loop0.body at body
  obtain ⟨⟨found,it'⟩,ef,body⟩ := bound body
  cases yields with
  | nil stop =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj (stop.symm.trans ef))
    obtain rfl := inj body
    rintro _ ⟨⟩
    rw [List.append_nil] at all
    have ended : past.getLast? = some last := by rw [← all]; simp
    obtain ⟨none_,at_len⟩ := done_ ended
    exact ⟨next.val,none_,by rw [all]; exact at_len ▸ joined,fun c m => (moved c m).2,fun d m => ⟨(inside d m).1,by rw [all]; exact (inside d m).2.2⟩,order⟩
  | @cons _ t w rest step tail =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (inj (step.symm.trans ef))
    change (if w.start < at_ then _ else if w.start > w.end then _ else if w.end > len then _ else _) = ok r at body
    split at body
    · obtain rfl := inj body; rintro _ ⟨⟩
    rename_i a
    split at body
    · obtain rfl := inj body; rintro _ ⟨⟩
    rename_i b
    split at body
    · obtain rfl := inj body; rintro _ ⟨⟩
    rename_i c
    have a : at_.val ≤ w.start.val := by scalar_tac
    have b : w.start.val ≤ w.end.val := by scalar_tac
    have c : w.end.val ≤ len.val := by scalar_tac
    -- The state behind this window. `made` is the copy before it, if the gap is not empty.
    have next_ {copies' : alloc.vec.Vec GapCopy} {made : List GapCopy} {at' removed' next' : Std.Usize} (more : copies'.val = copies.val ++ made)
        (gap : made.map (fun c => (c.input_start.val,c.input_end.val)) = if at_.val < w.start.val then [(at_.val,w.start.val)] else [])
        (down : ∀ c ∈ made, c.input_end.val = w.start.val ∧ c.input_start = at_ ∧ c.output_start.val + removed.val = at_.val)
        (inner : gap_copies_loop0_loop1 next cuts len at_ removed w.end w.start = ok (at',removed',next',none)) :
        ∃ past rest, windows.val ++ [last] = past ++ rest ∧ chained.Yields t rest ∧
          Joined len.val past copies'.val at'.val ∧ removed'.val = total (cuts.val.take next'.val) ∧ removed'.val ≤ at'.val ∧
          at'.val ≤ len.val ∧ next'.val ≤ cuts.val.length ∧ (past.getLast? = some last → cuts.val.length ≤ next'.val ∧ at'.val = len.val) ∧
          (∀ c ∈ copies'.val, c.input_end.val ≤ at'.val ∧ Moved (cuts.val.take next'.val) c) ∧
          (∀ d ∈ cuts.val.take next'.val, 0 < d.2.val ∧ d.1.val + d.2.val ≤ at'.val ∧ ∃ w ∈ past.map num, w.1 ≤ d.1.val ∧ d.1.val + d.2.val ≤ w.2) ∧
          (cuts.val.take next'.val).Pairwise fun d e => d.1.val + d.2.val ≤ e.1.val := by
      obtain ⟨rfl,⟨sum',low',_,count',new,ends',between,sorted⟩,done'⟩ := within sum (by omega) b count inner
      refine ⟨past ++ [w],rest,by rw [all]; simp,tail,?_,sum',low',c,count',?_,?_,?_,?_⟩
      · intro t o
        obtain ⟨o',g⟩ := joined (num w :: t) ⟨a,b,o⟩
        refine ⟨by simpa using o',?_⟩
        rw [List.map_append,List.append_assoc,more,List.map_append,gap]
        refine (show gaps len.val 0 (past.map num ++ ([w].map num ++ t)) = gaps len.val 0 (past.map num ++ num w :: t) from rfl).trans (g.trans ?_)
        simp only [gaps,num]
        by_cases h : at_.val < w.start.val <;> simp [h]
      · intro h
        simp at h
        subst h
        exact ⟨done' rfl,rfl⟩
      · intro c m
        rw [more] at m
        rw [ends']
        rcases List.mem_append.mp m with m | m
        · obtain ⟨e,mv⟩ := moved c m
          exact ⟨by omega,mv.more fun d md => by have := between d md; omega⟩
        · obtain ⟨e1,e2,e3⟩ := down c m
          refine ⟨by omega,Moved.more ⟨(cuts.val.take next.val).length,Nat.le_refl _,?_,?_,by simp⟩ fun d md => by have := between d md; omega⟩
          · rw [List.take_length,← sum,e2]; exact e3
          · rw [List.take_length,e2]; exact fun d md => (inside d md).2.1
      · intro d m
        rw [ends'] at m
        rcases List.mem_append.mp m with m | m
        · obtain ⟨p,q,v,mv,x⟩ := inside d m
          exact ⟨p,by omega,v,by rw [List.map_append]; exact List.mem_append_left _ mv,x⟩
        · have := between d m
          exact ⟨this.1,this.2.2,num w,by simp,this.2⟩
      · rw [ends']
        refine List.pairwise_append.mpr ⟨order,sorted,fun d md e me => ?_⟩
        have := (inside d md).2.1; have := between e me; omega
    split at body
    · rename_i gap
      have gap : at_.val < w.start.val := gap
      obtain ⟨o,eo,body⟩ := bound body
      have diff := Usize.checked_sub_bv_spec at_ removed
      rw [inj eo] at diff
      cases o with
      | none => dsimp only at diff; omega
      | some down =>
        obtain ⟨cf,ecf,body⟩ := bound body
        obtain rfl := inj ecf
        dsimp only at body diff
        obtain ⟨copies',ep,body⟩ := bound body
        rw [same_loop] at body
        obtain ⟨⟨at',removed',next',o⟩,inner,body⟩ := bound body
        cases o with
        | none =>
          obtain rfl := inj body
          exact next_ (made := [⟨at_,w.start,down⟩]) (PartialLoop.pushed _ ep) (by rw [ite_eq_left gap]; rfl)
            (fun c m => by obtain rfl := List.mem_singleton.mp m; exact ⟨rfl,rfl,by dsimp only; omega⟩) inner
        | some o =>
          obtain rfl := inj body
          rintro _ rfl
          exact absurd (refused inner) (by simp)
    · rename_i gap
      have gap : ¬ at_.val < w.start.val := gap
      obtain ⟨⟨at',removed',next',o⟩,inner,body⟩ := bound body
      cases o with
      | none =>
        obtain rfl := inj body
        exact next_ (made := []) (by simp) (by rw [ite_eq_right gap]; rfl) (by simp) inner
      | some o =>
        obtain rfl := inj body
        rintro _ rfl
        exact absurd (refused inner) (by simp)

#print axioms gap_copies_sound

end DeletedGaps
