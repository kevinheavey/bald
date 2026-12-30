import TargetBits
import GcEdgeWord
import LiveMark

/-! Which sections refer to a marker such as __start_x: first the dense index that a file's edges give each
marker, then the edges with one of these indices. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure bald_gc_pre.markers
open ScanFrames (split round indexed next_)
open GcEdgeWord
namespace MarkerRefs
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The number that belongs to a key. -/
def lookup (rows : List (Nat × Nat)) (key : Nat) : Option Nat := (rows.find? (·.1 = key)).map (·.2)

theorem half (d : Std.Usize) : ∃ e, d / 2#usize = ok e ∧ e.val = d.val / 2 := by
  obtain ⟨e,run,is⟩ := UScalar.div_spec d (y := 2#usize) (by simp)
  exact ⟨e,run,by simpa using is⟩

/-- Binary search in a list of sorted keys, for any loop whose rounds compare the middle one. -/
theorem bisect (keys : List Nat) (rising : keys.Pairwise (· ≤ ·)) (key : Nat) (limit : keys.length ≤ Std.Usize.max)
    (body : Std.Usize × Std.Usize → Result (ControlFlow (Std.Usize × Std.Usize) Std.Usize))
    (stop : ∀ low high, ¬low.val < high.val → body (low,high) = ok (.done low))
    (go : ∀ (low high mid up : Std.Usize) (h : mid.val < keys.length), low.val < high.val → mid.val = low.val + (high.val - low.val) / 2 →
      up.val = mid.val + 1 → body (low,high) = ok (.cont (if keys[mid.val] < key then (up,high) else (low,mid)))) :
    ∀ (n : Nat) (low high i : Std.Usize), high.val - low.val = n → low.val ≤ high.val → high.val ≤ keys.length →
      (∀ j (hj : j < keys.length), j < low.val → keys[j] < key) → (∀ j (hj : j < keys.length), high.val ≤ j → key ≤ keys[j]) →
      loop body (low,high) = ok i →
      i.val ≤ keys.length ∧ (∀ j (hj : j < keys.length), j < i.val → keys[j] < key) ∧ ∀ j (hj : j < keys.length), i.val ≤ j → key ≤ keys[j]
  | n,low,high,i,left,le,top,below,above,run => by
    have order {a b : Nat} (less : a < b) (hb : b < keys.length) : keys[a]'(by omega) ≤ keys[b] :=
      List.pairwise_iff_getElem.mp rising a b (by omega) hb less
    by_cases more : low.val < high.val
    · obtain ⟨mid,mv⟩ : ∃ mid : Std.Usize, mid.val = low.val + (high.val - low.val) / 2 :=
        ⟨UScalar.ofNatCore (low.val + (high.val - low.val) / 2) (by have := high.hBounds; omega),UScalar.ofNatCore_val_eq ..⟩
      have inside : mid.val < keys.length := by omega
      obtain ⟨up,-,-,uv⟩ := next_ mid (by omega)
      rw [LoopRounds.more (go low high mid up inside more mv uv)] at run
      by_cases less : keys[mid.val] < key
      · simp only [less,ite_true] at run
        exact bisect keys rising key limit body stop go (high.val - up.val) up high i rfl (by omega) top (fun j hj lt => by
          rcases Nat.lt_or_eq_of_le (show j ≤ mid.val by omega) with lt | rfl
          · exact (order lt inside).trans_lt less
          · exact less) above run
      · simp only [less,ite_false] at run
        exact bisect keys rising key limit body stop go (mid.val - low.val) low mid i rfl (by omega) (by omega) below (fun j hj le => by
          rcases Nat.lt_or_eq_of_le le with lt | rfl
          · exact (Nat.le_of_not_lt less).trans (order lt hj)
          · exact Nat.le_of_not_lt less) run
    · rw [LoopRounds.last (stop low high more)] at run
      obtain rfl := ok_injective run
      exact ⟨by omega,below,fun j hj le => above j hj (by omega)⟩
  termination_by n => n
  decreasing_by all_goals omega

/-- What such a search says about the row where it ends. -/
theorem found_exact (rows : List (Nat × Nat)) (rising : (rows.map (·.1)).Pairwise (· < ·)) (key i : Nat)
    (low : ∀ j (hj : j < (rows.map (·.1)).length), j < i → (rows.map (·.1))[j] < key)
    (high : ∀ j (hj : j < (rows.map (·.1)).length), i ≤ j → key ≤ (rows.map (·.1))[j]) :
    lookup rows key = match rows[i]? with
      | some r => if r.1 = key then some r.2 else none
      | none => none := by
  have size : (rows.map (·.1)).length = rows.length := List.length_map _
  have key_at (j : Nat) (hj : j < rows.length) : (rows.map (·.1))[j]'(by omega) = rows[j].1 := List.getElem_map _
  have absent (h : ∀ j (hj : j < rows.length), rows[j].1 ≠ key) : lookup rows key = none := by
    unfold lookup
    rw [List.find?_eq_none.mpr,Option.map_none]
    intro r mem
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem mem
    simpa using h j hj
  by_cases hi : i < rows.length
  · rw [List.getElem?_eq_getElem hi]
    dsimp only
    split
    · rename_i same
      unfold lookup
      have : rows.find? (·.1 = key) = some rows[i] := by
        apply List.find?_eq_some_iff_getElem.mpr
        refine ⟨by simpa using same,i,hi,rfl,fun j lt => ?_⟩
        have := low j (by omega) lt
        rw [key_at j (by omega)] at this
        simp only [Bool.not_eq_eq_eq_not,Bool.not_true,decide_eq_false_iff_not]
        omega
      rw [this,Option.map_some]
    · rename_i other
      apply absent
      intro j hj same
      rcases Nat.lt_trichotomy j i with lt | rfl | gt
      · have := low j (by omega) lt
        rw [key_at j hj] at this; omega
      · exact other same
      · have less := List.pairwise_iff_getElem.mp rising i j (by omega) (by omega) gt
        have := high i (by omega) le_rfl
        rw [key_at i hi] at this less
        rw [key_at j hj] at less
        omega
  · rw [List.getElem?_eq_none (by omega)]
    apply absent
    intro j hj same
    have := low j (by omega) (by omega)
    rw [key_at j hj] at this
    omega

private theorem wide (n : Std.U32) : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp

/-- The markers as numbers. -/
def rowsOf (m : Markers) : List (Nat × Nat) := m.rows.val.map fun r => (UScalar.val (ty := .U32) r.1,r.2.val)

/-- The markers rise, and the filter has their bits. -/
structure Good (m : Markers) : Prop where
  rising : ((rowsOf m).map (·.1)).Pairwise (· < ·)
  filter : ∀ r ∈ rowsOf m, m.filter.bv.getLsbD (r.1 % 64) = true

theorem name_exact (m : Markers) (good : Good m) (global : bald_input_types.GlobalId) {o : Option Std.U32}
    (run : Markers.name m global = ok o) : o.map (·.val) = lookup (rowsOf m) (UScalar.val (ty := .U32) global) := by
  change Std.U32 at global
  unfold Markers.name at run
  obtain ⟨k,rem,kv⟩ : ∃ k, global % 64#u32 = ok k ∧ k.val = global.val % 64 := by
    obtain ⟨k,go,is⟩ := Straight.result (UScalar.rem_spec global (y := 64#u32) (by simp))
    exact ⟨k,go,by simpa using is⟩
  have small : k.val < 64 := by omega
  have shift := Straight.shlBy (1#u64) k small
  have wraps := Straight.shlU64By (1#u64) k small
  have test := LiveMark.bit_zero m.filter k.val small
  have length : (rowsOf m).length = m.rows.val.length := List.length_map _
  have size : (Slice.len m.rows).val = m.rows.val.length := by simp
  simp only [bald_input_types.GlobalId.get,bald_input_types.GlobalId.index,bind_ok,rem,shift,wraps,lift] at run
  by_cases off : m.filter.bv.getLsbD k.val = false
  · have zero : (m.filter &&& (⟨(1#u64 : Std.U64).bv <<< k.val⟩ : Std.U64)) = 0#u64 := test.mpr off
    simp only [zero,ite_true,ok.injEq] at run
    rw [← run,Option.map_none,lookup,List.find?_eq_none.mpr,Option.map_none]
    intro r mem
    simp only [decide_eq_true_eq]
    intro same
    have := good.filter r mem
    rw [same,← kv,off] at this
    cases this
  · have nonzero : ¬ (m.filter &&& (⟨(1#u64 : Std.U64).bv <<< k.val⟩ : Std.U64)) = 0#u64 := fun h => off (test.mp h)
    simp only [nonzero,ite_false] at run
    obtain ⟨i,search,run⟩ := split run
    have at_ {j : Std.Usize} (hj : j.val < m.rows.val.length) : Slice.index_usize m.rows j = ok m.rows.val[j.val] := SymbolEdge.read _ _ hj
    obtain ⟨le,low,high⟩ := bisect ((rowsOf m).map (·.1)) (good.rising.imp Nat.le_of_lt) global.val (by rw [List.length_map,length]; exact m.rows.property) _ (by
        intro low high no
        simp only [Markers.name_loop.body,UScalar.lt_equiv,no,ite_false]) (by
        intro low high mid up inside more mv uv
        have inside : mid.val < m.rows.val.length := by rw [List.length_map,length] at inside; exact inside
        obtain ⟨d,sub,wsub,dv⟩ := Straight.minusSize high low (by omega)
        obtain ⟨e,div,ev⟩ := half d
        obtain ⟨mid',add,wadd,mv'⟩ := Straight.plusSize low e (by have := high.hBounds; scalar_tac)
        obtain rfl : mid' = mid := UScalar.eq_of_val_eq (by omega)
        obtain ⟨up',plus,wrap,uv'⟩ := next_ mid' (by have := m.rows.property; omega)
        obtain rfl : up' = up := UScalar.eq_of_val_eq (by omega)
        have key : ((rowsOf m).map (·.1))[mid'.val]'(by rw [List.length_map,length]; exact inside) = UScalar.val (ty := .U32) m.rows.val[mid'.val].1 := by
          simp [rowsOf]
        simp only [Markers.name_loop.body,UScalar.lt_equiv,more,ite_true,sub,wsub,div,add,wadd,lift,bind_ok,at_ inside,uncurry,
          bald_input_types.GlobalId.index,wide,key]
        split <;> simp only [plus,wrap,lift,bind_ok]) _ 0#usize (Slice.len m.rows) i rfl (by simp) (by rw [List.length_map,length,size])
      (fun j _ lt => by simp at lt) (fun j hj le => by rw [List.length_map,length] at hj; omega) search
    rw [found_exact (rowsOf m) good.rising global.val i.val low high]
    by_cases hi : i.val < m.rows.val.length
    · simp only [UScalar.lt_equiv,size,hi,ite_true,at_ hi,bind_ok,uncurry] at run
      have row : (rowsOf m)[i.val]? = some (UScalar.val (ty := .U32) m.rows.val[i.val].1,m.rows.val[i.val].2.val) := by
        simp [rowsOf,hi]
      rw [row]
      dsimp only
      have same : UScalar.cast .Usize (m.rows.val[i.val].1 : Std.U32) = UScalar.cast .Usize global ↔
          UScalar.val (ty := .U32) m.rows.val[i.val].1 = global.val := by
        constructor
        · intro h; have := congrArg UScalar.val h; rwa [wide,wide] at this
        · intro h; exact UScalar.eq_of_val_eq (by rw [wide,wide]; exact h)
      by_cases eq : UScalar.val (ty := .U32) m.rows.val[i.val].1 = global.val
      · rw [ite_eq_left (same.mpr eq)] at run
        rw [ite_eq_left eq,← ok_injective run]; rfl
      · rw [ite_eq_right (fun h => eq (same.mp h))] at run
        rw [ite_eq_right eq,← ok_injective run]; rfl
    · simp only [UScalar.lt_equiv,size,hi,ite_false,ok.injEq] at run
      rw [List.getElem?_eq_none (by omega),← run]; rfl

/-- The dense indices of a file's markers, with their numbers. -/
def denseOf (dense : List (Std.Usize × Std.U32 × Std.U32)) : List (Nat × Nat) := dense.map fun r => (r.2.1.val,r.2.2.val)

theorem dense_name_exact (dense : Slice (Std.Usize × Std.U32 × Std.U32)) (rising : ((denseOf dense.val).map (·.1)).Pairwise (· < ·))
    (index : Std.Usize) {o : Option Std.U32} (run : dense_name dense index = ok o) : o.map (·.val) = lookup (denseOf dense.val) index.val := by
  unfold dense_name at run
  have length : (denseOf dense.val).length = dense.val.length := List.length_map _
  have size : (Slice.len dense).val = dense.val.length := by simp
  obtain ⟨i,search,run⟩ := split run
  have at_ {j : Std.Usize} (hj : j.val < dense.val.length) : Slice.index_usize dense j = ok dense.val[j.val] := SymbolEdge.read _ _ hj
  obtain ⟨le,low,high⟩ := bisect ((denseOf dense.val).map (·.1)) (rising.imp Nat.le_of_lt) index.val (by rw [List.length_map,length]; exact dense.property) _ (by
      intro low high no
      simp only [dense_name_loop.body,UScalar.lt_equiv,no,ite_false]) (by
      intro low high mid up inside more mv uv
      have inside : mid.val < dense.val.length := by rw [List.length_map,length] at inside; exact inside
      obtain ⟨d,sub,wsub,dv⟩ := Straight.minusSize high low (by omega)
      obtain ⟨e,div,ev⟩ := half d
      obtain ⟨mid',add,wadd,mv'⟩ := Straight.plusSize low e (by have := high.hBounds; scalar_tac)
      obtain rfl : mid' = mid := UScalar.eq_of_val_eq (by omega)
      obtain ⟨up',plus,wrap,uv'⟩ := next_ mid' (by have := dense.property; omega)
      obtain rfl : up' = up := UScalar.eq_of_val_eq (by omega)
      have key : ((denseOf dense.val).map (·.1))[mid'.val]'(by rw [List.length_map,length]; exact inside) = dense.val[mid'.val].2.1.val := by
        simp [denseOf]
      simp only [dense_name_loop.body,UScalar.lt_equiv,more,ite_true,sub,wsub,div,add,wadd,lift,bind_ok,at_ inside,uncurry,wide,key]
      split <;> simp only [plus,wrap,lift,bind_ok]) _ 0#usize (Slice.len dense) i rfl (by simp) (by rw [List.length_map,length,size])
    (fun j _ lt => by simp at lt) (fun j hj le => by rw [List.length_map,length] at hj; omega) search
  rw [found_exact (denseOf dense.val) rising index.val i.val low high]
  by_cases hi : i.val < dense.val.length
  · simp only [UScalar.lt_equiv,size,hi,ite_true,at_ hi,bind_ok,uncurry,lift] at run
    have row : (denseOf dense.val)[i.val]? = some (dense.val[i.val].2.1.val,dense.val[i.val].2.2.val) := by simp [denseOf,hi]
    rw [row]
    dsimp only
    have same : UScalar.cast .Usize dense.val[i.val].2.1 = index ↔ dense.val[i.val].2.1.val = index.val := by
      constructor
      · intro h; have := congrArg UScalar.val h; rwa [wide] at this
      · intro h; exact UScalar.eq_of_val_eq (by rw [wide]; exact h)
    by_cases eq : dense.val[i.val].2.1.val = index.val
    · rw [ite_eq_left (same.mpr eq)] at run
      rw [ite_eq_left eq,← ok_injective run]; rfl
    · rw [ite_eq_right (fun h => eq (same.mp h))] at run
      rw [ite_eq_right eq,← ok_injective run]; rfl
  · simp only [UScalar.lt_equiv,size,hi,ite_false,ok.injEq] at run
    rw [List.getElem?_eq_none (by omega),← run]; rfl

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  dsimp only at run
  split at run
  · rw [← ok_injective run]; simp
  · simp at run

/-- What one edge of a section gives: the number of the marker that it refers to. -/
def refers (dense : List (Nat × Nat)) (e : bald_gc_edges.GcEdge) : Option Nat := (Edge.global e).bind (lookup dense)

private theorem edges_exact (edges : Slice bald_gc_edges.GcEdge) (dense : Slice (Std.Usize × Std.U32 × Std.U32))
    (rising : ((denseOf dense.val).map (·.1)).Pairwise (· < ·)) (section_ stop : Std.Usize) :
    ∀ (n : Nat) (edge : Std.Usize) (found found' : alloc.vec.Vec (Std.Usize × Std.U32)), stop.val - edge.val = n →
      referring_sections_loop0_loop0 edges dense found section_ edge stop = ok found' →
      found'.val.map (fun r => (r.1.val,r.2.val)) = found.val.map (fun r => (r.1.val,r.2.val)) ++
        (((edges.val.drop edge.val).take (stop.val - edge.val)).filterMap (refers (denseOf dense.val))).map (section_.val,·)
  | n,edge,found,found',left,run => by
    unfold referring_sections_loop0_loop0 at run
    have limit : stop.val ≤ Std.Usize.max := by scalar_tac
    by_cases more : edge.val < stop.val
    · obtain ⟨up,plus,wrap,value⟩ := next_ edge (by omega)
      rcases round run with ⟨⟨f2,e2⟩,body,rest⟩ | body
      all_goals
        simp only [referring_sections_loop0_loop0.body,UScalar.lt_equiv,more,ite_true] at body
        obtain ⟨e,here,body⟩ := split body
        obtain ⟨g,global,body⟩ := split body
        obtain ⟨f1,put,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
        obtain ⟨g',global',gv⟩ := Edge.global_exact e
        rw [global] at global'
        obtain rfl := ok_injective global'
        have one : f1.val.map (fun r => (r.1.val,r.2.val)) = found.val.map (fun r => (r.1.val,r.2.val)) ++
            ([e].filterMap (refers (denseOf dense.val))).map (section_.val,·) := by
          have is : refers (denseOf dense.val) e = (g.map (·.val)).bind (lookup (denseOf dense.val)) := by rw [gv]; rfl
          cases g with
          | none =>
            rw [← ok_injective put]
            simp [is]
          | some index =>
            dsimp only at put
            obtain ⟨o,named,put⟩ := split put
            have known := dense_name_exact dense rising index named
            cases o with
            | none =>
              rw [← ok_injective put]
              simp [is,← known]
            | some name_ =>
              dsimp only at put
              rw [pushed put]
              simp [is,← known]
        obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp (indexed here)
        rw [edges_exact edges dense rising section_ stop (n-1) up f1 found' (by omega) (by unfold referring_sections_loop0_loop0; exact rest),
          one,value,List.drop_eq_getElem_cons inside,at_,show stop.val - edge.val = (stop.val - (edge.val + 1)) + 1 by omega,List.take_succ_cons,
          List.append_assoc,← List.map_append,← List.filterMap_append,List.singleton_append]
      · cases ok_injective body
    · have body : referring_sections_loop0_loop0.body edges dense section_ stop found edge = ok (.done found) := by
        simp only [referring_sections_loop0_loop0.body,UScalar.lt_equiv,more,ite_false]
      rw [LoopRounds.last (by exact body)] at run
      rw [← ok_injective run,show stop.val - edge.val = 0 by omega]
      simp
  termination_by n => n
  decreasing_by omega

/-- The edges of one section. -/
def edgesOf (edges : List bald_gc_edges.GcEdge) (offsets : List Std.U32) (n : Nat) : List bald_gc_edges.GcEdge :=
  match offsets[n]?,offsets[n+1]? with
  | some a,some b => (edges.drop a.val).take (b.val - a.val)
  | _,_ => []

/-- For each section in the range and each of its edges to a marker, the section with that marker's number. -/
theorem referring_exact (edges : Slice bald_gc_edges.GcEdge) (offsets : Slice Std.U32) (dense : Slice (Std.Usize × Std.U32 × Std.U32))
    (rising : ((denseOf dense.val).map (·.1)).Pairwise (· < ·)) (first last : Std.Usize) {found : alloc.vec.Vec (Std.Usize × Std.U32)}
    (run : referring_sections edges offsets dense first last = ok found) :
    found.val.map (fun r => (r.1.val,r.2.val)) = ((List.range' first.val (last.val - first.val)).flatMap fun n =>
      ((edgesOf edges.val offsets.val n).filterMap (refers (denseOf dense.val))).map (n,·)) := by
  suffices ∀ (n : Nat) (section_ : Std.Usize) (found found' : alloc.vec.Vec (Std.Usize × Std.U32)), last.val - section_.val = n →
      referring_sections_loop0 edges offsets dense last found section_ = ok found' →
      found'.val.map (fun r => (r.1.val,r.2.val)) = found.val.map (fun r => (r.1.val,r.2.val)) ++
        ((List.range' section_.val n).flatMap fun n => ((edgesOf edges.val offsets.val n).filterMap (refers (denseOf dense.val))).map (n,·)) by
    simpa using this _ first (alloc.vec.Vec.new _) found rfl run
  intro n
  induction n with
  | zero =>
    intro section_ found found' left run
    unfold referring_sections_loop0 at run
    have body : referring_sections_loop0.body edges offsets dense last found section_ = ok (.done found) := by
      simp only [referring_sections_loop0.body,UScalar.lt_equiv,show ¬ section_.val < last.val by omega,ite_false]
    rw [LoopRounds.last (by exact body)] at run
    rw [← ok_injective run]; simp
  | succ n ih =>
    intro section_ found found' left run
    unfold referring_sections_loop0 at run
    have limit : last.val ≤ Std.Usize.max := by scalar_tac
    obtain ⟨up,plus,wrap,value⟩ := next_ section_ (by omega)
    rcases round run with ⟨⟨f2,s2⟩,body,rest⟩ | body
    all_goals
      simp only [referring_sections_loop0.body,UScalar.lt_equiv,show section_.val < last.val by omega,ite_true,plus,wrap,lift,bind_ok] at body
      obtain ⟨a,start,body⟩ := split body
      obtain ⟨b,stop,body⟩ := split body
      obtain ⟨f1,scan,body⟩ := split body
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
      have one := edges_exact edges dense rising section_ _ _ _ found f1 rfl scan
      rw [wide,wide] at one
      have start := indexed start
      have stop := indexed stop
      rw [value] at stop
      rw [ih up f1 found' (by omega) (by unfold referring_sections_loop0; exact rest),one,List.range'_succ,List.flatMap_cons,edgesOf,start,stop,
        value,List.append_assoc]
    · cases ok_injective body

/-- The marker that a symbol of the file stands for. -/
def markOf (m : Markers) (first_global : Nat) (globals : List bald_input_types.GlobalId) (symbol : Nat) : Option Nat :=
  if first_global ≤ symbol then globals[symbol - first_global]?.bind fun g => lookup (rowsOf m) (UScalar.val (ty := .U32) g) else none

private theorem ranked_filter (p : Nat → Bool) (start base : Nat) : ∀ k, (((List.range k).filter p).map (base + ·)).zipIdx start =
    ((List.range k).filter p).map fun j => (base + j,start + ((List.range j).filter p).length)
  | 0 => rfl
  | k+1 => by
    rw [List.range_succ,List.filter_append,List.map_append,List.zipIdx_append,ranked_filter p start base k,List.map_append]
    congr 1
    by_cases h : p k <;> simp [h]

/-- In one word of the bitmap, the symbols have the ranks from the count before the word on. -/
private theorem row_ranks (words : List Std.U64) (w : Nat) (word : Std.U64) (h : words[w]? = some word) :
    (TargetBits.row w word).zipIdx (DenseRank.before words (64 * w)) = (TargetBits.row w word).map fun s => (s,DenseRank.before words s) := by
  unfold TargetBits.row Wasm.Marks.hot
  rw [ranked_filter,List.map_map]
  apply List.map_congr_left
  intro j mem
  have hj := List.mem_range.mp (List.mem_filter.mp mem).1
  simp only [Function.comp_apply]
  rw [DenseRank.inside words w j word h (by omega)]

private theorem word_exact (m : Markers) (good : Good m) (first_global : Std.Usize) (globals : Slice bald_input_types.GlobalId)
    (index : Std.Usize) (room : 64 * index.val + 63 ≤ Std.Usize.max) :
    ∀ (n : Nat) (bits : Std.U64) (dense : Std.U32) (found found' : alloc.vec.Vec (Std.U32 × Std.U32)), (TargetBits.row index.val bits).length = n →
      dense.val + n < 2^32 → marked_ranks_loop0_loop0 m.rows m.filter first_global globals found index bits dense = ok found' →
      found'.val.map (fun r => (r.1.val,r.2.val)) = found.val.map (fun r => (r.1.val,r.2.val)) ++
        ((TargetBits.row index.val bits).zipIdx dense.val).filterMap fun s => (markOf m first_global.val globals.val s.1).map (s.2,·)
  | n,bits,dense,found,found',count,few,run => by
    unfold marked_ranks_loop0_loop0 at run
    by_cases zero : bits = 0#u64
    · have body : marked_ranks_loop0_loop0.body m.rows m.filter first_global globals index found bits dense = ok (.done found) := by
        simp [marked_ranks_loop0_loop0.body,zero]
      rw [LoopRounds.last (by exact body)] at run
      rw [← ok_injective run,zero,show TargetBits.row index.val 0#u64 = [] by rw [TargetBits.row,TargetBits.none_]; rfl]
      simp
    · have nz : bits.bv ≠ 0 := fun h => zero ((UScalar.eq_equiv_bv_eq _ _).mpr h)
      have positive : 1 ≤ bits.val := by
        rcases Nat.eq_zero_or_pos bits.val with h | h
        · exact absurd (UScalar.eq_of_val_eq h) zero
        · exact h
      have firstBit := Wasm.Marks.scalarFirst bits nz
      have bit : Wasm.Marks.first bits.bv < 64 := ((Wasm.Marks.mem _ _).mp (Wasm.Marks.picked nz)).1
      obtain ⟨down,minus,wminus,dv⟩ := Straight.minus64 bits 1#u64 (by simpa using positive)
      obtain ⟨t,times,wtimes,tv⟩ := Straight.timesSize index 64#usize (by simp; omega)
      have tv : t.val = index.val * 64 := tv
      obtain ⟨symbol,add,wadd,sv⟩ := Straight.plusSize t (UScalar.cast .Usize (core.num.U64.trailing_zeros bits)) (by rw [firstBit]; omega)
      have sv : symbol.val = 64 * index.val + Wasm.Marks.first bits.bv := by omega
      have peeled : TargetBits.row index.val bits = symbol.val :: TargetBits.row index.val (bits &&& down) := by
        have cleared : (bits &&& down).bv = Wasm.Marks.clear bits.bv := TargetBits.lowest bits.bv down.bv positive dv
        simp only [TargetBits.row,Wasm.Marks.peel nz,cleared,List.map_cons,sv]
      rw [peeled,List.length_cons] at count
      have some_ : 0 < n := by omega
      obtain ⟨next,plus,wrap,nv⟩ := Straight.plus32 dense 1#u32 (by simp; scalar_tac)
      have nv : next.val = dense.val + 1 := nv
      have on : (bits != 0#u64) = true := bne_iff_ne.mpr zero
      rcases round run with ⟨⟨f2,b2,d2⟩,body,rest⟩ | body
      all_goals
        simp only [marked_ranks_loop0_loop0.body,on,ite_true,times,wtimes,add,wadd,minus,wminus,lift,bind_ok] at body
        obtain ⟨f1,put,body⟩ := split body
        simp only [plus,wrap,lift,bind_ok] at body
      · have both := ControlFlow.cont.inj (ok_injective body)
        simp only [Prod.mk.injEq] at both
        obtain ⟨rfl,rfl,rfl⟩ := both
        have one : f1.val.map (fun r => (r.1.val,r.2.val)) = found.val.map (fun r => (r.1.val,r.2.val)) ++
            ((markOf m first_global.val globals.val symbol.val).map (dense.val,·)).toList := by
          have size : (Slice.len globals).val = globals.val.length := by simp
          by_cases local_ : first_global.val ≤ symbol.val
          · obtain ⟨d,sub,wsub,dv⟩ := Straight.minusSize symbol first_global local_
            simp only [ge_iff_le,UScalar.le_equiv,UScalar.lt_equiv,local_,ite_true,sub,wsub,lift,bind_ok,size] at put
            by_cases known : d.val < globals.val.length
            · simp only [known,ite_true] at put
              obtain ⟨g,here,put⟩ := split put
              obtain ⟨o,named,put⟩ := split put
              have named := name_exact m good g named
              have here := indexed here
              rw [dv] at here
              cases o with
              | none =>
                rw [← ok_injective put]
                simp [markOf,local_,here,← named]
              | some name_ =>
                dsimp only at put
                rw [pushed put]
                simp [markOf,local_,here,← named]
            · simp only [known,ite_false] at put
              rw [← ok_injective put,markOf,ite_eq_left local_,List.getElem?_eq_none (by omega)]
              simp
          · simp only [ge_iff_le,UScalar.le_equiv,local_,ite_false] at put
            rw [← ok_injective put,markOf,ite_eq_right local_]
            simp
        rw [word_exact m good first_global globals index room (n-1) (bits &&& down) next f1 found' (by omega) (by omega)
          (by unfold marked_ranks_loop0_loop0; exact rest),one,peeled,List.zipIdx_cons,List.filterMap_cons,nv,List.append_assoc]
        cases markOf m first_global.val globals.val symbol.val <;> rfl
      · cases ok_injective body
  termination_by n => n
  decreasing_by omega

/-- For each referenced symbol in these words of the bitmap that stands for a marker, its dense index and the marker's number. -/
theorem marked_exact (m : Markers) (good : Good m) (referenced : Slice Std.U64) (rank : Slice Std.U32)
    (ranked : DenseRank.Ranked referenced.val rank.val) (small : 64 * referenced.val.length < 2^32 - 64) (first_global : Std.Usize)
    (globals : Slice bald_input_types.GlobalId) (first last : Std.Usize) (inside : last.val ≤ referenced.val.length)
    {found : alloc.vec.Vec (Std.U32 × Std.U32)} (run : marked_ranks m referenced rank first_global globals first last = ok found) :
    found.val.map (fun r => (r.1.val,r.2.val)) = (List.range' first.val (last.val - first.val)).flatMap fun w =>
      ((referenced.val[w]?.map (TargetBits.row w)).getD []).filterMap fun s =>
        (markOf m first_global.val globals.val s).map (DenseRank.before referenced.val s,·) := by
  have wide_ : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  suffices ∀ (n : Nat) (index : Std.Usize) (found found' : alloc.vec.Vec (Std.U32 × Std.U32)), last.val - index.val = n →
      marked_ranks_loop0 m.rows m.filter referenced rank first_global globals last found index = ok found' →
      found'.val.map (fun r => (r.1.val,r.2.val)) = found.val.map (fun r => (r.1.val,r.2.val)) ++
        (List.range' index.val n).flatMap fun w => ((referenced.val[w]?.map (TargetBits.row w)).getD []).filterMap fun s =>
          (markOf m first_global.val globals.val s).map (DenseRank.before referenced.val s,·) by
    simpa using this _ first (alloc.vec.Vec.new _) found rfl run
  intro n
  induction n with
  | zero =>
    intro index found found' left run
    unfold marked_ranks_loop0 at run
    have body : marked_ranks_loop0.body m.rows m.filter referenced rank first_global globals last found index = ok (.done found) := by
      simp only [marked_ranks_loop0.body,UScalar.lt_equiv,show ¬ index.val < last.val by omega,ite_false]
    rw [LoopRounds.last (by exact body)] at run
    rw [← ok_injective run]; simp
  | succ n ih =>
    intro index found found' left run
    unfold marked_ranks_loop0 at run
    obtain ⟨up,plus,wrap,value⟩ := next_ index (by omega)
    rcases round run with ⟨⟨f2,i2⟩,body,rest⟩ | body
    all_goals
      simp only [marked_ranks_loop0.body,UScalar.lt_equiv,show index.val < last.val by omega,ite_true] at body
      obtain ⟨bits,word,body⟩ := split body
      obtain ⟨dense,start,body⟩ := split body
      obtain ⟨f1,scan,body⟩ := split body
      simp only [plus,wrap,lift,bind_ok] at body
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ControlFlow.cont.inj (ok_injective body))
      have word := indexed word
      have start := ranked.2 _ _ (indexed start)
      have most : (TargetBits.row index.val bits).length ≤ 64 := by
        rw [TargetBits.row,List.length_map]; exact Wasm.Marks.capacity _
      have below := DenseRank.before_le referenced.val (64 * index.val)
      have one := word_exact m good first_global globals index (by omega) _ bits dense found f1 rfl (by omega) scan
      rw [start,row_ranks _ _ _ word,List.filterMap_map] at one
      rw [ih up f1 found' (by omega) (by unfold marked_ranks_loop0; exact rest),one,List.range'_succ,List.flatMap_cons,word,value,List.append_assoc]
      rfl
    · cases ok_injective body

#print axioms marked_exact
#print axioms bisect
#print axioms dense_name_exact
#print axioms referring_exact
#print axioms name_exact
end MarkerRefs
