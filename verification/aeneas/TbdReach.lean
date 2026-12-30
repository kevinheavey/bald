import MachoDylib
import ParseRun
import LoopRounds
import PartialLoop
import RustText

/-! **Which libraries a text stub passes on.** The first library names some, and those that the file describes too name others.
`reachable` finds all of them, whatever their order, and those that lie outside of the file. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace TbdReach
open bald_macho_dylib bald_macho_dylib.bald_macho_tbd_policy RustText

/-- What library `i` passes on. -/
def passes (edges : List String) (ranges : List (core.ops.range.Range Std.Usize)) (i : Nat) : List String :=
  match ranges[i]? with
  | some r => (edges.drop r.start.val).take (r.«end».val-r.start.val)
  | none => []

/-- The names that one gets to from the first ones. `find` says which library of the file has a name. -/
inductive Named (root : String) (find : String → Option Nat) (passes : Nat → List String) (first : List String) : String → Prop
  | first {x} : x ∈ first → Named root find passes first x
  | more {x y i} : Named root find passes first y → y ≠ root → find y = some i → x ∈ passes i → Named root find passes first x

theorem Named.mono {root find passes} {a b : List String} (h : ∀ x ∈ a, x ∈ b) {x} (n : Named root find passes a x) : Named root find passes b x := by
  induction n with
  | first m => exact .first (h _ m)
  | more _ r f m ih => exact .more ih r f m

theorem index_ok {α : Type} {v : Slice α} {i : Std.Usize} {x} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e; rw [← ParseRun.same h]; exact e

theorem mut_ok {α : Type} {v : Slice α} {i : Std.Usize} {x back} (h : Slice.index_mut_usize v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold Slice.index_mut_usize at h
  peel h with z hz
  have h := ParseRun.same h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨index_ok hz,fun y => by simp⟩

theorem vec_mut {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x back} (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  unfold alloc.vec.Vec.index_mut at h
  peel h with z hz
  obtain ⟨o,b⟩ := z
  have h : (o,fun o' => (⟨b o'⟩ : alloc.vec.Vec α)) = (x,back) := ParseRun.same h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl,rfl⟩ := h
  exact mut_ok hz

theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  simp only at h
  split at h
  · rw [← ParseRun.same h]; simp
  · simp at h

theorem has_ok {l : alloc.vec.Vec String} {x : String} {b} (h : core.slice.Slice.contains alloc.string.String.Insts.CoreCmpPartialEqString (alloc.vec.Vec.deref l) x = ok b) : b = decide (x ∈ l.val) := by
  unfold core.slice.Slice.contains at h
  have go : ∀ (xs : List String), List.anyM (alloc.string.String.Insts.CoreCmpPartialEqString.eq x) xs = ok (decide (x ∈ xs)) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      rw [List.anyM_cons,ih]
      simp only [alloc.string.String.Insts.CoreCmpPartialEqString.eq,bind_tc_ok]
      by_cases e : x = y <;> simp [e]
      rfl
  have h := (ParseRun.same ((go _).symm.trans h)).symm
  simpa [alloc.vec.Vec.deref] using h

theorem taken {x y z : String} (h : core.mem.take alloc.string.String.Insts.CoreDefaultDefault x = ok (y,z)) : y = x := by
  unfold core.mem.take at h
  peel h with w hw
  have h := ParseRun.same h
  simp only [Prod.mk.injEq] at h
  exact h.1.symm

/-- One more. -/
theorem one {r : Result Std.Usize} {n m : Std.Usize} (e : r = ok m) (lt : n.val+1 ≤ Std.Usize.max)
    (via : r = n + 1#usize ∨ r = lift (Std.Usize.wrapping_add n 1#usize) := by first | exact .inl rfl | exact .inr rfl) : m.val = n.val+1 := by
  obtain ⟨z,z1,z2,z3⟩ := adds n 1#usize (by scalar_tac)
  rcases via with rfl | rfl
  · cases ParseRun.same (z1.symm.trans e); exact z3
  · cases ParseRun.same e; rw [show Std.Usize.wrapping_add n 1#usize = z from z2]; exact z3

/-- What a library passes on moves to the end of the list of names. -/
theorem moves {stop : Std.Usize} : ∀ (n : Nat) (i : Std.Usize) (edges edges' : Slice String) (pending pending' : alloc.vec.Vec String), stop.val-i.val = n →
    graph.reachable_loop0_loop0 ⟨i,stop⟩ edges pending = ok (edges',pending') →
    pending'.val = pending.val++(edges.val.drop i.val).take (stop.val-i.val) ∧ edges'.val.length = edges.val.length ∧ ∀ k, k < i.val ∨ stop.val ≤ k → edges'.val[k]? = edges.val[k]? := by
  intro n
  induction n with
  | zero =>
    intro i edges edges' pending pending' z run
    unfold graph.reachable_loop0_loop0 at run
    rw [loop.eq_1] at run
    peel run with x bx
    unfold graph.reachable_loop0_loop0.body at bx
    peel bx with o ho
    obtain rfl := ParseRun.same ((LoopRounds.noNumber i stop (by omega)).symm.trans ho)
    obtain rfl := ParseRun.same bx
    have run := ParseRun.same run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨by simp [z],rfl,fun _ _ => rfl⟩
  | succ n ih =>
    intro i edges edges' pending pending' z run
    unfold graph.reachable_loop0_loop0 at run
    rw [loop.eq_1] at run
    obtain ⟨j,j1,next⟩ := LoopRounds.number i stop (by omega)
    peel run with x bx
    unfold graph.reachable_loop0_loop0.body at bx
    peel bx with o ho
    obtain rfl := ParseRun.same (next.symm.trans ho)
    peel bx with y hy
    obtain ⟨s,back⟩ := y
    peel bx with w hw
    obtain ⟨s1,s2⟩ := w
    peel bx with p1 hp
    obtain rfl := ParseRun.same bx
    obtain ⟨e1,e2⟩ := mut_ok hy
    obtain rfl := taken hw
    obtain ⟨r1,r2,r3⟩ := ih j (back s2) edges' p1 pending' (by omega) run
    obtain ⟨lt,e1⟩ := List.getElem?_eq_some_iff.mp e1
    refine ⟨?_,by rw [r2,e2,List.length_set],fun k hk => ?_⟩
    · rw [r1,pushed hp,e2,List.drop_set_of_lt (by omega),show stop.val-i.val = (stop.val-j.val)+1 by omega,List.drop_eq_getElem_cons lt,List.take_succ_cons,e1,j1,List.append_assoc]; rfl
    · rw [r3 k (by omega),e2,List.getElem?_set_ne (by omega)]

/-! The whole walk -/

/-- Where the walk stands. `names` are all the names so far, `c` how many of them it has looked at. -/
structure Standing (root : String) (find : String → Option Nat) (next : Nat → List String) (first names : List String) (c : Nat) (kept : List Nat) (external : List String) : Prop where
  named : ∀ x ∈ names, Named root find next first x
  first : ∀ x ∈ first, x ∈ names
  kept_ : ∀ i, i ∈ kept ↔ ∃ x ∈ names.take c, x ≠ root ∧ find x = some i
  external_ : ∀ x, x ∈ external ↔ x ∈ names.take c ∧ x ≠ root ∧ find x = none
  follow : ∀ i ∈ kept, ∀ x ∈ next i, x ∈ names
  once : kept.Nodup ∧ external.Nodup

theorem take_next {l : List String} {c : Nat} {x} (h : l[c]? = some x) {y} : y ∈ l.take (c+1) ↔ y ∈ l.take c ∨ y = x := by
  obtain ⟨lt,h⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem lt,h]; simp

/-- At the end, everything is found. -/
theorem Standing.all {root find next first names c kept external} (s : Standing root find next first names c kept external) (e : names.length ≤ c) {x} (n : Named root find next first x) : x ∈ names := by
  induction n with
  | first m => exact s.first _ m
  | more _ r f m ih => exact s.follow _ ((s.kept_ _).mpr ⟨_,by rw [List.take_of_length_le e]; exact ih,r,f⟩) _ m

theorem Standing.result {root find next first names c kept external} (s : Standing root find next first names c kept external) (e : names.length ≤ c) :
    (∀ i, i ∈ kept ↔ ∃ x, Named root find next first x ∧ x ≠ root ∧ find x = some i) ∧ (∀ x, x ∈ external ↔ Named root find next first x ∧ x ≠ root ∧ find x = none) := by
  have t : names.take c = names := List.take_of_length_le e
  refine ⟨fun i => ?_,fun x => ?_⟩
  · rw [s.kept_,t]
    constructor
    · rintro ⟨x,m,r⟩; exact ⟨x,s.named x m,r⟩
    · rintro ⟨x,m,r⟩; exact ⟨x,s.all e m,r⟩
  · rw [s.external_,t]
    constructor
    · rintro ⟨m,r⟩; exact ⟨s.named x m,r⟩
    · rintro ⟨m,r⟩; exact ⟨s.all e m,r⟩

/-- One more name that leads nowhere new. -/
theorem Standing.pass {root find next first names c kept external} (s : Standing root find next first names c kept external) {x} (h : names[c]? = some x)
    (old : x = root ∨ ∃ i ∈ kept, find x = some i) : Standing root find next first names (c+1) kept external := by
  refine ⟨s.named,s.first,fun i => ?_,fun y => ?_,s.follow,s.once⟩
  · rw [s.kept_]
    constructor
    · rintro ⟨y,m,r⟩; exact ⟨y,(take_next h).mpr (.inl m),r⟩
    · rintro ⟨y,m,r,f⟩
      rcases (take_next h).mp m with m | rfl
      · exact ⟨y,m,r,f⟩
      · rcases old with o | ⟨j,mj,fj⟩
        · exact absurd o r
        · rw [f] at fj; cases fj; exact (s.kept_ i).mp mj
  · rw [s.external_,take_next h]
    constructor
    · rintro ⟨m,r⟩; exact ⟨.inl m,r⟩
    · rintro ⟨m | rfl,r,f⟩
      · exact ⟨m,r,f⟩
      · rcases old with o | ⟨j,mj,fj⟩
        · exact absurd o r
        · rw [f] at fj; cases fj

/-- One more name of a library outside of the file. -/
theorem Standing.outside {root find next first names c kept external} (s : Standing root find next first names c kept external) {x} (h : names[c]? = some x) (r : x ≠ root) (f : find x = none) :
    Standing root find next first names (c+1) kept (if x ∈ external then external else external++[x]) := by
  refine ⟨s.named,s.first,fun i => ?_,fun y => ?_,s.follow,s.once.1,?_⟩
  · rw [s.kept_]
    constructor
    · rintro ⟨y,m,r⟩; exact ⟨y,(take_next h).mpr (.inl m),r⟩
    · rintro ⟨y,m,r,f'⟩
      rcases (take_next h).mp m with m | rfl
      · exact ⟨y,m,r,f'⟩
      · rw [f] at f'; cases f'
  · have : y ∈ (if x ∈ external then external else external++[x]) ↔ y ∈ external ∨ y = x := by
      split
      · rename_i m; constructor
        · exact .inl
        · rintro (m' | rfl); exact m'; exact m
      · simp
    rw [this,s.external_,take_next h]
    constructor
    · rintro (⟨m,r'⟩ | rfl)
      · exact ⟨.inl m,r'⟩
      · exact ⟨.inr rfl,r,f⟩
    · rintro ⟨m | rfl,r'⟩
      · exact .inl ⟨m,r'⟩
      · exact .inr rfl
  · split
    · exact s.once.2
    · rename_i n
      rw [List.nodup_append]
      exact ⟨s.once.2,by simp,fun a m b m' => by rw [List.mem_singleton.mp m']; rintro rfl; exact n m⟩

/-- One more library of the file. -/
theorem Standing.inside {root find next first names c kept external} (s : Standing root find next first names c kept external) {x} (h : names[c]? = some x) (r : x ≠ root) {i} (f : find x = some i)
    (n : i ∉ kept) : Standing root find next first (names++next i) (c+1) (kept++[i]) external := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  have t : (names++next i).take (c+1) = names.take (c+1) := List.take_append_of_le_length lt
  have nx : Named root find next first x := s.named x (List.mem_of_getElem? h)
  refine ⟨fun y m => ?_,fun y m => List.mem_append.mpr (.inl (s.first y m)),fun j => ?_,fun y => ?_,fun j m y my => ?_,?_,s.once.2⟩
  · rcases List.mem_append.mp m with m | m
    · exact s.named y m
    · exact .more nx r f m
  · rw [List.mem_append,List.mem_singleton,s.kept_,t]
    constructor
    · rintro (⟨y,m,r⟩ | rfl)
      · exact ⟨y,(take_next h).mpr (.inl m),r⟩
      · exact ⟨x,(take_next h).mpr (.inr rfl),r,f⟩
    · rintro ⟨y,m,r',f'⟩
      rcases (take_next h).mp m with m | rfl
      · exact .inl ⟨y,m,r',f'⟩
      · rw [f] at f'; cases f'; exact .inr rfl
  · rw [s.external_,t,take_next h]
    constructor
    · rintro ⟨m,r'⟩; exact ⟨.inl m,r'⟩
    · rintro ⟨m | rfl,r',f'⟩
      · exact ⟨m,r',f'⟩
      · rw [f] at f'; cases f'
  · rcases List.mem_append.mp m with m | m
    · exact List.mem_append.mpr (.inl (s.follow j m y my))
    · rw [List.mem_singleton.mp m] at my; exact List.mem_append.mpr (.inr my)
  · rw [List.nodup_append]
    exact ⟨s.once.1,by simp,fun a m b m' => by rw [List.mem_singleton.mp m']; rintro rfl; exact n m⟩

/-! Bald's walk -/

/-- No two libraries share a place for what they pass on. -/
def Apart (ranges : List (core.ops.range.Range Std.Usize)) : Prop :=
  ∀ (i j : Nat) (r q : core.ops.range.Range Std.Usize), i ≠ j → ranges[i]? = some r → ranges[j]? = some q → ∀ k, r.start.val ≤ k → k < r.«end».val → ¬ (q.start.val ≤ k ∧ k < q.«end».val)

/-- What the walk has in its lists stands for this. -/
structure Walking (root : String) (find : String → Option Nat) (edges0 : List String) (ranges : List (core.ops.range.Range Std.Usize)) (first : List String)
    (edges : List String) (pending : List String) (seen : List Bool) (kept : List Nat) (external : List String) (c : Nat) (names : List String) : Prop where
  standing : Standing root find (passes edges0 ranges) first names c kept external
  size : names.length = pending.length
  same : ∀ k : Nat, c ≤ k → pending[k]? = names[k]?
  seen_ : ∀ i : Nat, seen[i]? = some true ↔ i ∈ kept
  rest : ∀ i : Nat, i ∉ kept → passes edges ranges i = passes edges0 ranges i

theorem passes_same {a b : List String} {ranges i} (h : ∀ r, ranges[i]? = some r → ∀ k : Nat, r.start.val ≤ k → k < r.«end».val → a[k]? = b[k]?) : passes a ranges i = passes b ranges i := by
  unfold passes
  cases e : ranges[i]? with
  | none => rfl
  | some r =>
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take,List.getElem?_drop]
    split
    · exact h r e _ (by omega) (by omega)
    · rfl

/-- **Bald keeps the libraries of the file that the first one passes on, directly or through others, and lists those outside of it.** -/
theorem reach_ok {F : Type} {inst : core.ops.function.Fn F Str (Option Std.Usize)} {find : F} {spec : String → Option Nat} {root : Str} {name_ : String} (named : alloc.string.String.bytes name_ = root.val)
    (finds : ∀ n s o, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref n = ok s → inst.call find s = ok o → o.map (·.val) = spec n) {count : Std.Usize} {edges : Slice String}
    {ranges : Slice (core.ops.range.Range Std.Usize)} (apart : Apart ranges.val) {pending : alloc.vec.Vec String} {kept external edges'}
    (run : graph.reachable inst root count find edges ranges pending = ok ((kept,external),edges')) :
    (∀ i, i ∈ kept.val.map (·.val) ↔ ∃ x, Named name_ spec (passes edges.val ranges.val) pending.val x ∧ x ≠ name_ ∧ spec x = some i) ∧
      (∀ x, x ∈ external.val ↔ Named name_ spec (passes edges.val ranges.val) pending.val x ∧ x ≠ name_ ∧ spec x = none) ∧ (kept.val.map (·.val)).Nodup ∧ external.val.Nodup := by
  unfold graph.reachable at run
  peel run with seen hs
  peel run with x hx
  obtain ⟨e1,k1,x1⟩ := x
  have run := ParseRun.same run
  simp only [Prod.mk.injEq] at run
  obtain ⟨⟨rfl,rfl⟩,rfl⟩ := run
  unfold graph.reachable_loop0 at hx
  have seen0 : ∀ i : Nat, seen.val[i]? ≠ some true := by
    have := alloc.vec.from_elem_spec core.clone.CloneBool false count rfl
    unfold alloc.vec.from_elem_global at hs
    rw [hs] at this
    simp only [WP.spec_ok] at this
    intro i e
    rw [this.1,List.getElem?_replicate] at e
    split at e <;> simp at e
  refine PartialLoop.returns_any (fun x => ∃ names, Walking name_ spec edges.val ranges.val pending.val x.1.val x.2.1.val x.2.2.1.val (x.2.2.2.1.val.map (·.val)) x.2.2.2.2.1.val x.2.2.2.2.2.val names)
    (fun y => (∀ i, i ∈ y.2.1.val.map (·.val) ↔ ∃ x, Named name_ spec (passes edges.val ranges.val) pending.val x ∧ x ≠ name_ ∧ spec x = some i) ∧
      (∀ x, x ∈ y.2.2.val ↔ Named name_ spec (passes edges.val ranges.val) pending.val x ∧ x ≠ name_ ∧ spec x = none) ∧ (y.2.1.val.map (·.val)).Nodup ∧ y.2.2.val.Nodup) ?_ ⟨pending.val,?_⟩ hx
  rotate_left
  · refine ⟨⟨fun x m => .first m,fun x m => m,fun i => ?_,fun x => ?_,fun i m => by simp [alloc.vec.Vec.new] at m,?_⟩,rfl,fun _ _ => rfl,fun i => ?_,fun _ _ => rfl⟩
    all_goals simp [alloc.vec.Vec.new,seen0]
  rintro ⟨edges1,pending1,seen1,kept1,external1,c⟩ r ⟨names,w⟩ body
  have w : Walking name_ spec edges.val ranges.val pending.val edges1.val pending1.val seen1.val (kept1.val.map (·.val)) external1.val c.val names := w
  unfold graph.reachable_loop0.body at body
  have len : (alloc.vec.Vec.len pending1).val = pending1.val.length := by simp [alloc.vec.Vec.len]
  rcases ParseRun.tested body with ⟨lt,body⟩ | ⟨ge,body⟩
  rotate_left
  · obtain rfl := ParseRun.same body
    have ge : ¬ c.val < (alloc.vec.Vec.len pending1).val := ge
    obtain ⟨a,b⟩ := w.standing.result (by rw [w.size]; omega)
    exact ⟨a,b,w.standing.once⟩
  have lt : c.val < (alloc.vec.Vec.len pending1).val := lt
  have room : c.val+1 ≤ Std.Usize.max := by have := pending1.slice.property; scalar_tac
  peel body with x hx
  have x1 : pending1.val[c.val]? = some x := index_ok hx
  have x2 : names[c.val]? = some x := by rw [← w.same _ (Nat.le_refl _)]; exact x1
  peel body with b hb
  have b_ : b = !decide (x = name_) := by
    simp only [core.cmp.impls.PartialEqShared.ne,alloc.string.String.Insts.CoreCmpPartialEqStr.ne,alloc.string.String.Insts.CoreCmpPartialEqStr.eq] at hb
    peel hb with v hv
    rw [← ParseRun.same hb,← ParseRun.same hv,← named]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h => bytes_inj h,fun h => by rw [h]⟩
  rcases ParseRun.tested body with ⟨nr,body⟩ | ⟨isr,body⟩
  rotate_left
  · peel body with c1 hc
    obtain rfl := ParseRun.same body
    have := one hc room
    refine ⟨names,?_⟩
    simp only [this]
    exact ⟨w.standing.pass x2 (.inl (by rw [b_] at isr; simpa using isr)),w.size,fun k h => w.same k (by omega),w.seen_,w.rest⟩
  have nr : x ≠ name_ := by rw [b_] at nr; simpa using nr
  peel body with s hs1
  peel body with o ho
  have spec_ := finds _ _ _ hs1 ho
  cases o with
  | none =>
    have f : spec x = none := spec_.symm
    have st := w.standing.outside x2 nr f
    simp only at body
    peel body with b1 hb1
    have b1_ : b1 = decide (x ∈ external1.val) := has_ok hb1
    peel body with y hy
    obtain ⟨p1,ex1⟩ := y
    peel body with c1 hc
    obtain rfl := ParseRun.same body
    have c1_ := one hc room
    rcases ParseRun.tested hy with ⟨m,hy⟩ | ⟨m,hy⟩
    · have hy := ParseRun.same hy
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl,rfl⟩ := hy
      have m : x ∈ external1.val := by rw [b1_] at m; simpa using m
      rw [ite_eq_left m] at st
      refine ⟨names,?_⟩
      simp only [c1_]
      exact ⟨st,w.size,fun k h => w.same k (by omega),w.seen_,w.rest⟩
    · have m : x ∉ external1.val := by rw [b1_] at m; simpa using m
      rw [ite_eq_right m] at st
      peel hy with z hz
      obtain ⟨s2,back⟩ := z
      peel hy with z ht
      obtain ⟨s3,s4⟩ := z
      peel hy with ex2 hp
      have hy := ParseRun.same hy
      simp only [Prod.mk.injEq] at hy
      obtain ⟨rfl,rfl⟩ := hy
      obtain ⟨g1,g2⟩ := vec_mut hz
      obtain rfl := Option.some.inj (g1.symm.trans x1)
      obtain rfl := taken ht
      refine ⟨names,?_⟩
      simp only [c1_,g2,pushed hp]
      exact ⟨st,by rw [w.size,List.length_set],fun k h => by rw [List.getElem?_set_ne (by omega)]; exact w.same k (by omega),w.seen_,w.rest⟩
  | some i =>
    have f : spec x = some i.val := spec_.symm
    simp only at body
    peel body with y hy
    obtain ⟨b1,back⟩ := y
    obtain ⟨g1,g2⟩ := vec_mut hy
    simp only [core.mem.replace] at body
    have il := (List.getElem?_eq_some_iff.mp g1).1
    rcases ParseRun.tested body with ⟨old,body⟩ | ⟨new_,body⟩
    · peel body with c1 hc
      obtain rfl := ParseRun.same body
      have c1_ := one hc room
      have m : i.val ∈ kept1.val.map (·.val) := (w.seen_ _).mp (by rw [g1,old])
      refine ⟨names,?_⟩
      simp only [c1_,g2]
      refine ⟨w.standing.pass x2 (.inr ⟨_,m,f⟩),w.size,fun k h => w.same k (by omega),fun j => ?_,w.rest⟩
      rw [← w.seen_]
      by_cases e : i.val = j
      · subst e; rw [List.getElem?_set_self il,g1,old]
      · rw [List.getElem?_set_ne e]
    have n : i.val ∉ kept1.val.map (·.val) := fun m => by
      have := (w.seen_ _).mpr m
      rw [g1] at this
      exact new_ (Option.some.inj this)
    have st := w.standing.inside x2 nr f n
    have seen2 : ∀ j : Nat, (seen1.val.set i.val true)[j]? = some true ↔ j ∈ kept1.val.map (·.val)++[i.val] := by
      intro j
      rw [List.mem_append,List.mem_singleton,← w.seen_]
      by_cases e : i.val = j
      · subst e; rw [List.getElem?_set_self il]; simp
      · rw [List.getElem?_set_ne e]; simp [Ne.symm e]
    peel body with k2 hk
    have k2_ : k2.val.map (·.val) = kept1.val.map (·.val)++[i.val] := by rw [pushed hk]; simp
    peel body with o1 ho1
    have o1_ : ranges.val[i.val]? = o1 := by
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,ok.injEq] at ho1; exact ho1
    cases o1 with
    | none =>
      simp only at body
      peel body with c1 hc
      obtain rfl := ParseRun.same body
      have c1_ := one hc room
      have no : passes edges.val ranges.val i.val = [] := by unfold passes; rw [o1_]
      rw [no,List.append_nil] at st
      refine ⟨names,?_⟩
      simp only [c1_,g2,k2_]
      exact ⟨st,w.size,fun k h => w.same k (by omega),seen2,fun j m => w.rest j fun h => m (List.mem_append.mpr (.inl h))⟩
    | some range =>
      simp only at body
      peel body with y hy2
      obtain ⟨edges2,pending2⟩ := y
      peel body with c1 hc
      obtain rfl := ParseRun.same body
      have c1_ := one hc room
      obtain ⟨m1,m2,m3⟩ := moves _ range.start edges1 edges2 pending1 pending2 rfl hy2
      have p_ : (edges1.val.drop range.start.val).take (range.«end».val-range.start.val) = passes edges.val ranges.val i.val := by
        rw [← w.rest _ n]; unfold passes; rw [o1_]
      rw [p_] at m1
      refine ⟨names++passes edges.val ranges.val i.val,?_⟩
      simp only [c1_,g2,k2_,m1]
      refine ⟨st,by rw [List.length_append,List.length_append,w.size],fun k h => ?_,seen2,fun j m => ?_⟩
      · rcases Nat.lt_or_ge k pending1.val.length with l | l
        · rw [List.getElem?_append_left l,List.getElem?_append_left (by rw [w.size]; exact l)]; exact w.same k (by omega)
        · rw [List.getElem?_append_right l,List.getElem?_append_right (by rw [w.size]; exact l),w.size]
      · rw [← w.rest j fun h => m (List.mem_append.mpr (.inl h))]
        refine passes_same fun q hq k a b => m3 k ?_
        have ne : i.val ≠ j := by rintro rfl; exact m (List.mem_append.mpr (.inr (by simp)))
        have := apart j i.val q range (Ne.symm ne) hq o1_ k a b
        omega
#print axioms reach_ok
end TbdReach
