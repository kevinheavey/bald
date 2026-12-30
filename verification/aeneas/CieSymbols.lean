import ScanFrames

/-! The symbols that each CIE refers to, in one flat list with the start of each run. An FDE finds the run
of its CIE by binary search. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_section_scan
open ScanFrames
namespace CieSymbols
set_option linter.unusedSimpArgs false

/-- CIEs by offset, each with its symbols. -/
abbrev Groups := List (Nat × List Nat)

/-- The symbols before the group with this number. -/
def before (g : Groups) (i : Nat) : List Nat := (g.take i).flatMap (·.2)

/-- What the table holds. -/
structure Holds (p : Personalities) (g : Groups) : Prop where
  rows : p.cies.val.map (fun c => (c.1.val,c.2.val)) = (List.range g.length).map fun i => ((g[i]?.map (·.1)).getD 0,(before g i).length)
  symbols : p.symbols.val.map (·.val) = g.flatMap (·.2)
  sorted : (g.map (·.1)).Pairwise (· < ·)

/-- The symbols of one CIE. -/
def find (g : Groups) (cie : Nat) : List Nat := (g.filter (·.1 = cie)).flatMap (·.2)

private theorem length_eq {p : Personalities} {g : Groups} (h : Holds p g) : p.cies.val.length = g.length := by
  simpa using congrArg List.length h.rows

private theorem at_ {p : Personalities} {g : Groups} (h : Holds p g) {i : Nat} (hi : i < g.length) :
    ∃ c, p.cies.val[i]? = some c ∧ c.1.val = g[i].1 ∧ c.2.val = (before g i).length := by
  have inside : i < p.cies.val.length := length_eq h ▸ hi
  refine ⟨p.cies.val[i],List.getElem?_eq_getElem inside,?_⟩
  have := congrArg (·[i]?) h.rows
  simp only [List.getElem?_map,List.getElem?_eq_getElem inside,List.getElem?_range hi,List.getElem?_eq_getElem hi,Option.map_some,
    Option.getD_some,Option.some.injEq,Prod.mk.injEq] at this
  exact this

private theorem rising {g : Groups} (h : (g.map (·.1)).Pairwise (· < ·)) {i j : Nat} (less : i < j) (hj : j < g.length) :
    (g[i]'(by omega)).1 < g[j].1 := by
  have := List.pairwise_iff_getElem.mp h i j (by simp; omega) (by simpa) less
  simpa using this

private theorem half (d : Std.Usize) : ∃ e, d / 2#usize = ok e ∧ e.val = d.val / 2 := by
  obtain ⟨e,run,is⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
  exact ⟨e,run,by simpa using is⟩

private theorem vec_at {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  simp [h]

private theorem search {p : Personalities} {g : Groups} (h : Holds p g) (cie : Std.Usize) :
    ∀ (n : Nat) (low high i : Std.Usize), high.val - low.val = n → low.val ≤ high.val → high.val ≤ g.length →
      (∀ j (hj : j < g.length), j < low.val → g[j].1 < cie.val) → (∀ j (hj : j < g.length), high.val ≤ j → cie.val ≤ g[j].1) →
      Personalities.range_loop p.cies cie low high = ok i →
      i.val ≤ g.length ∧ (∀ j (hj : j < g.length), j < i.val → g[j].1 < cie.val) ∧ ∀ j (hj : j < g.length), i.val ≤ j → cie.val ≤ g[j].1
  | n,low,high,i,left,le,top,below,above,run => by
    unfold Personalities.range_loop at run
    have length := length_eq h
    have limit : p.cies.val.length ≤ Std.Usize.max := p.cies.property
    by_cases more : low.val < high.val
    · obtain ⟨d,sub,wsub,dv⟩ := Straight.minusSize high low (by omega)
      obtain ⟨e,div,ev⟩ := half d
      obtain ⟨mid,add,wadd,mv⟩ := Straight.plusSize low e (by omega)
      obtain ⟨up,plus,wrap,value⟩ := next_ mid (by omega)
      have inside : mid.val < g.length := by omega
      obtain ⟨c,here,first,-⟩ := at_ h inside
      have load := vec_at here
      rcases round run with ⟨⟨l2,h2⟩,body,rest⟩ | body
      all_goals
        simp only [Personalities.range_loop.body,UScalar.lt_equiv,more,ite_true,sub,wsub,div,add,wadd,lift,bind_ok,load,uncurry,first] at body
      · by_cases less : g[mid.val].1 < cie.val
        · simp only [less,ite_true,plus,wrap,lift,bind_ok] at body
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
          exact search h cie (high.val - up.val) up high i rfl (by omega) top (fun j hj lt => by
            rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by omega) with lt | rfl
            · exact (rising h.sorted lt inside).trans less
            · exact less) above (by unfold Personalities.range_loop; exact rest)
        · simp only [less,ite_false] at body
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
          exact search h cie (mid.val - low.val) low mid i rfl (by omega) (by omega) below (fun j hj le => by
            rcases Nat.lt_or_eq_of_le le with lt | rfl
            · exact (Nat.le_of_not_lt less).trans (rising h.sorted lt hj).le
            · exact Nat.le_of_not_lt less) (by unfold Personalities.range_loop; exact rest)
      · split at body <;> (try simp only [plus,wrap,lift,bind_ok] at body) <;> cases ok_injective body
    · have body : Personalities.range_loop.body p.cies cie low high = ok (.done low) := by
        simp only [Personalities.range_loop.body,UScalar.lt_equiv,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      obtain rfl := ok_injective run
      exact ⟨by omega,below,fun j hj le => above j hj (by omega)⟩
  termination_by n => n
  decreasing_by all_goals omega

private theorem absent {g : Groups} {cie : Nat} (h : ∀ j (hj : j < g.length), g[j].1 ≠ cie) : find g cie = [] := by
  unfold find
  rw [List.filter_eq_nil_iff.mpr,List.flatMap_nil]
  intro c mem
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
  simpa using h j hj

private theorem cut (g : Groups) {i : Nat} (hi : i < g.length) : g = g.take i ++ g[i] :: g.drop (i+1) := by
  rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]

private theorem whole (g : Groups) {i : Nat} (hi : i < g.length) :
    g.flatMap (·.2) = before g i ++ (g[i].2 ++ (g.drop (i+1)).flatMap (·.2)) := by
  refine (congrArg (·.flatMap (·.2)) (cut g hi)).trans ?_
  simp only [before,List.flatMap_append,List.flatMap_cons]

private theorem before_next (g : Groups) {i : Nat} (hi : i < g.length) : before g (i+1) = before g i ++ g[i].2 := by
  simp only [before,List.take_succ_eq_append_getElem hi,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

private theorem present {g : Groups} (sorted : (g.map (·.1)).Pairwise (· < ·)) {i : Nat} (hi : i < g.length) :
    find g g[i].1 = g[i].2 := by
  refine (congrArg (find · g[i].1) (cut g hi)).trans ?_
  unfold find
  have low : (g.take i).filter (·.1 = g[i].1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    have hj : j < i ∧ j < g.length := by simpa using hj
    have := rising sorted hj.1 hi
    simp only [List.getElem_take,decide_eq_true_eq]
    omega
  have high : (g.drop (i+1)).filter (·.1 = g[i].1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    have hj : i + 1 + j < g.length := by simp at hj; omega
    have := rising sorted (show i < i + 1 + j by omega) hj
    simp only [List.getElem_drop,decide_eq_true_eq]
    omega
  rw [List.filter_append,low,List.filter_cons_of_pos (by simp),high]
  simp

theorem range_exact {p : Personalities} {g : Groups} (h : Holds p g) (cie : Std.Usize) {a b : Std.Usize}
    (run : Personalities.range p cie = ok (a,b)) :
    a.val ≤ b.val ∧ b.val ≤ p.symbols.val.length ∧
      ((p.symbols.val.drop a.val).take (b.val - a.val)).map (·.val) = find g cie.val := by
  have length := length_eq h
  have limit : p.cies.val.length ≤ Std.Usize.max := p.cies.property
  have size : (alloc.vec.Vec.len p.cies).val = g.length := by simpa using length
  unfold Personalities.range at run
  obtain ⟨i,found,run⟩ := split run
  obtain ⟨le,low,high⟩ := search h cie _ 0#usize _ i rfl (by simp) (by omega) (fun j _ lt => by simp at lt)
    (fun j hj le => by omega) found
  have none_ (no : ∀ j (hj : j < g.length), g[j].1 ≠ cie.val) (run : ok ((0#usize : Std.Usize),(0#usize : Std.Usize)) = ok (a,b)) :
      a.val ≤ b.val ∧ b.val ≤ p.symbols.val.length ∧
        ((p.symbols.val.drop a.val).take (b.val - a.val)).map (·.val) = find g cie.val := by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    exact ⟨le_rfl,Nat.zero_le _,by rw [absent no]; simp⟩
  by_cases last : i.val = g.length
  · have end_ : i = alloc.vec.Vec.len p.cies := UScalar.eq_of_val_eq (last.trans size.symm)
    simp only [end_,ite_true] at run
    exact none_ (fun j hj => (low j hj (by omega)).ne) run
  have hi : i.val < g.length := by omega
  have more : ¬ i = alloc.vec.Vec.len p.cies := fun e => last (by rw [e]; exact size)
  obtain ⟨c,here,first,start⟩ := at_ h hi
  simp only [more,ite_false,vec_at here,bind_ok,uncurry] at run
  by_cases same : c.1 = cie
  · have key : g[i.val].1 = cie.val := by rw [← first,same]
    simp only [same,bne_self_eq_false,Bool.false_eq_true,ite_false] at run
    obtain ⟨up,plus,wrap,value⟩ := next_ i (by omega)
    simp only [plus,wrap,lift,bind_ok] at run
    obtain ⟨e,stop,run⟩ := split run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective run)
    have from_ : (UScalar.cast .Usize c.2 : Std.Usize).val = (before g i.val).length := by rw [← start]; simp
    have all := whole g hi
    have total : p.symbols.val.length = (g.flatMap (·.2)).length := by simpa using congrArg List.length h.symbols
    have until_ : e.val = (before g i.val).length + g[i.val].2.length := by
      by_cases follow : up.val < g.length
      · obtain ⟨c',here',-,start'⟩ := at_ h follow
        simp only [UScalar.lt_equiv,size,follow,ite_true,vec_at here',bind_ok,uncurry] at stop
        rw [← ok_injective stop,show (UScalar.cast .Usize c'.2 : Std.Usize).val = c'.2.val by simp,start',value]
        rw [before_next g hi,List.length_append]
      · simp only [UScalar.lt_equiv,size,follow,ite_false] at stop
        rw [← ok_injective stop]
        have rest : g.drop (i.val+1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [rest] at all
        have : (alloc.vec.Vec.len p.symbols).val = p.symbols.val.length := by simp
        rw [this,total,all]
        simp
    refine ⟨by omega,by rw [total,all,until_]; simp,?_⟩
    rw [List.map_take,List.map_drop,h.symbols,all,from_,until_,List.drop_left,Nat.add_sub_cancel_left,List.take_left,
      ← key,present h.sorted hi]
  · have other : (c.1 != cie) = true := bne_iff_ne.mpr same
    have differs : g[i.val].1 ≠ cie.val := fun e => same (UScalar.eq_of_val_eq (first.trans e))
    simp only [other,ite_true] at run
    refine none_ (fun j hj e => ?_) run
    rcases Nat.lt_trichotomy j i.val with lt | rfl | gt
    · exact (low j hj lt).ne e
    · exact differs e
    · have := rising h.sorted gt hj
      have := high i.val hi le_rfl
      omega

/-- The rows of the table. -/
private def rowsOf (g : Groups) : List (Nat × Nat) := (List.range g.length).map fun i => ((g[i]?.map (·.1)).getD 0,(before g i).length)

private theorem rowsOf_append (g : Groups) (x : Nat × List Nat) : rowsOf (g ++ [x]) = rowsOf g ++ [(x.1,(g.flatMap (·.2)).length)] := by
  unfold rowsOf
  rw [List.length_append,List.length_singleton,List.range_succ,List.map_append,List.map_singleton]
  congr 1
  · apply List.map_congr_left
    intro i mem
    have hi := List.mem_range.mp mem
    simp only [before,List.getElem?_append_left hi,List.take_append_of_le_length hi.le]
  · simp only [before,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_cons_zero,Option.map_some,Option.getD_some,
      List.take_left]

private theorem find_append (g h : Groups) (n : Nat) : find (g ++ h) n = find g n ++ find h n := by
  simp only [find,List.filter_append,List.flatMap_append]

private theorem find_one (c : Nat) (xs : List Nat) (n : Nat) : find [(c,xs)] n = if n = c then xs else [] := by
  by_cases h : n = c
  · simp [find,h]
  · simp [find,h,Ne.symm h]

theorem starts : Holds ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ [] := ⟨by simp,by simp,by simp⟩

theorem add_exact {p p' : Personalities} {g : Groups} (h : Holds p g) (cie : Std.Usize) (symbol : Std.U32)
    (later : ∀ c ∈ g, c.1 ≤ cie.val) (small : p.symbols.val.length < 2^32) (run : Personalities.add p cie symbol = ok p') :
    ∃ g', Holds p' g' ∧ (∀ c ∈ g', c.1 ≤ cie.val) ∧
      ∀ n, find g' n = if n = cie.val then find g n ++ [symbol.val] else find g n := by
  have rows : p.cies.val.map (fun c => (c.1.val,c.2.val)) = rowsOf g := h.rows
  have push {α : Type} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
    unfold alloc.vec.Vec.push at run
    dsimp only at run
    split at run
    · rw [← ok_injective run]
      simp
    · simp at run
  -- A new CIE, after all others.
  have fresh (below : ∀ c ∈ g, c.1 < cie.val) (run : (do
      let v ← alloc.vec.Vec.push p.cies (cie,UScalar.cast .U32 (alloc.vec.Vec.len p.symbols))
      let v1 ← alloc.vec.Vec.push p.symbols symbol
      ok (⟨v,v1⟩ : Personalities)) = ok p') : ∃ g', Holds p' g' ∧ (∀ c ∈ g', c.1 ≤ cie.val) ∧
        ∀ n, find g' n = if n = cie.val then find g n ++ [symbol.val] else find g n := by
    obtain ⟨v,one_,run⟩ := split run
    obtain ⟨w,two,run⟩ := split run
    obtain rfl := ok_injective run
    have total : p.symbols.val.length = (g.flatMap (·.2)).length := by simpa using congrArg List.length h.symbols
    have start : (UScalar.cast .U32 (alloc.vec.Vec.len p.symbols) : Std.U32).val = (g.flatMap (·.2)).length := by
      rw [UScalar.cast_val_eq,← total]
      exact Nat.mod_eq_of_lt (by simpa using small)
    refine ⟨g ++ [(cie.val,[symbol.val])],⟨?_,?_,?_⟩,?_,fun n => ?_⟩
    · change v.val.map _ = rowsOf _
      rw [push one_,List.map_append,rows,rowsOf_append]
      simp [start]
    · change w.val.map _ = _
      rw [push two,List.map_append,h.symbols]
      simp
    · rw [List.map_append,List.pairwise_append]
      refine ⟨h.sorted,by simp,fun a ha b hb => ?_⟩
      obtain ⟨c,mem,rfl⟩ := List.mem_map.mp ha
      simp only [List.map_cons,List.map_nil,List.mem_singleton] at hb
      exact hb ▸ below c mem
    · intro c mem
      rcases List.mem_append.mp mem with mem | mem
      · exact later c mem
      · rw [List.mem_singleton.mp mem]
    · rw [find_append,find_one]
      split <;> simp
  unfold Personalities.add at run
  have seen : core.slice.Slice.last (alloc.vec.Vec.deref p.cies) = ok p.cies.val.getLast? := by
    simp [core.slice.Slice.last,alloc.vec.Vec.deref]
  dsimp only at run
  rw [seen,bind_ok] at run
  simp only [lift,bind_ok] at run
  rcases List.eq_nil_or_concat g with rfl | ⟨init,last,rfl⟩
  · have empty : p.cies.val = [] := by simpa [rowsOf] using rows
    rw [empty] at run
    simp only [List.getLast?_nil,bind_ok,Bool.false_eq_true,ite_false] at run
    exact fresh (by simp) run
  · rw [List.concat_eq_append] at *
    rw [rowsOf_append] at rows
    obtain ⟨front,back,parts,-,row⟩ := List.map_eq_append_iff.mp rows
    obtain ⟨c,rfl,is⟩ := List.map_eq_singleton_iff.mp row
    rw [parts] at run
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or,bind_ok,uncurry] at run
    have key : c.1.val = last.1 := congrArg Prod.fst is
    by_cases same : c.1 = cie
    · have here : last.1 = cie.val := by rw [← key,same]
      simp only [same,decide_true,ite_true,bind_ok] at run
      obtain ⟨w,two,run⟩ := split run
      obtain rfl := ok_injective run
      refine ⟨init ++ [(cie.val,last.2 ++ [symbol.val])],⟨?_,?_,?_⟩,?_,fun n => ?_⟩
      · change p.cies.val.map _ = rowsOf _
        rw [rowsOf_append,rows,here]
      · change w.val.map _ = _
        rw [push two,List.map_append,h.symbols]
        simp
      · simpa [here] using h.sorted
      · intro c mem
        rcases List.mem_append.mp mem with mem | mem
        · exact later c (List.mem_append_left _ mem)
        · rw [List.mem_singleton.mp mem]
      · obtain ⟨a,b⟩ := last
        simp only at here
        subst here
        rw [find_append,find_append,find_one,find_one]
        split <;> simp
    · have differs : last.1 ≠ cie.val := fun e => same (UScalar.eq_of_val_eq (key.trans e))
      simp only [same,decide_false,Bool.false_eq_true,ite_false] at run
      refine fresh (fun c mem => ?_) run
      have top := later last (by simp)
      rcases List.mem_append.mp mem with mem | mem
      · have := (List.pairwise_append.mp (List.map_append ▸ h.sorted)).2.2 c.1 (List.mem_map_of_mem mem) last.1 (by simp)
        omega
      · rw [List.mem_singleton.mp mem]
        omega

theorem add_length {p p' : Personalities} {cie : Std.Usize} {symbol : Std.U32} (run : Personalities.add p cie symbol = ok p') :
    p'.symbols.val.length = p.symbols.val.length + 1 := by
  unfold Personalities.add at run
  dsimp only at run
  obtain ⟨_,-,run⟩ := split run
  obtain ⟨_,-,run⟩ := split run
  obtain ⟨_,-,run⟩ := split run
  obtain ⟨w,push,run⟩ := split run
  rw [← ok_injective run]
  unfold alloc.vec.Vec.push at push
  dsimp only at push
  split at push
  · rw [← ok_injective push]; simp
  · simp at push

#print axioms range_exact
#print axioms add_exact
end CieSymbols
