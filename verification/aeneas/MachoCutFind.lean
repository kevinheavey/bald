import MachoCutLoops

/-! Finding the piece of a section that has a given offset. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut ParseRun
open MachoLink.Bald (Follow Around)
namespace MachoCut
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A piece as Bald has it. -/
abbrev Cell := Std.U64 × Std.U64 × Std.Usize

/-- The same in plain numbers. -/
def cell (x : Cell) : MachoLink.Bald.Piece := (x.1.val,x.2.1.val,x.2.2.val)

theorem follow_low {size : Nat} : ∀ {ps : List MachoLink.Bald.Piece} {p : Nat}, Follow size p ps → p ≤ size ∧ ∀ q ∈ ps, p ≤ q.1 ∧ q.1 ≤ q.2.1 ∧ q.2.1 ≤ size
  | [], p, h => ⟨Nat.le_of_eq h,by simp⟩
  | (a,b,n) :: ps, p, ⟨start,le,more⟩ => by
    obtain ⟨le2,all⟩ := follow_low more
    subst start
    refine ⟨by omega,fun q m => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨Nat.le_refl _,le,le2⟩
    · have := all q m; omega

/-- The last piece that starts at or before `off`. -/
theorem follow_at {size off : Nat} : ∀ {ps : List MachoLink.Bald.Piece} {p : Nat}, Follow size p ps → p ≤ off → ps ≠ [] →
    ∃ c x, ps[c]? = some x ∧ (∀ i y, ps[i]? = some y → (y.1 ≤ off ↔ i < c+1)) ∧ (off < x.2.1 ∨ ps.getLast? = some x)
  | [], _, _, _, no => absurd rfl no
  | [(a,b,n)], p, ⟨start,_,_⟩, le, _ => ⟨0,_,rfl,fun i y e => by
      cases i with
      | zero => cases e; simp only [show a = p from start]; omega
      | succ i => simp at e,.inr rfl⟩
  | (a,b,n) :: q :: ps, p, ⟨start,_,more⟩, le, _ => by
    subst start
    by_cases past : off < b
    · refine ⟨0,_,rfl,fun i y e => ?_,.inl past⟩
      cases i with
      | zero => cases e; simp only; omega
      | succ i =>
        have := (follow_low more).2 y (List.mem_of_getElem? (by simpa using e))
        omega
    · obtain ⟨c,x,hx,all,end_⟩ := follow_at more (Nat.le_of_not_lt past) (by simp)
      refine ⟨c+1,x,by simpa using hx,fun i y e => ?_,end_.imp_right fun e => by simpa using e⟩
      cases i with
      | zero => cases e; simp only; omega
      | succ i => rw [all i y (by simpa using e)]; omega

/-- Only one piece has a byte. -/
theorem follow_one {size off : Nat} : ∀ {ps : List MachoLink.Bald.Piece} {p : Nat}, Follow size p ps → ∀ {x y}, x ∈ ps → y ∈ ps →
    x.1 ≤ off → off < x.2.1 → y.1 ≤ off → off < y.2.1 → x = y
  | [], _, _, _, _, m, _, _, _, _, _ => by cases m
  | (a,b,n) :: ps, p, ⟨_,_,more⟩, x, y, mx, my, x1, x2, y1, y2 => by
    have low := (follow_low more).2
    rcases List.mem_cons.mp mx with rfl | mx <;> rcases List.mem_cons.mp my with rfl | my
    · rfl
    · have := low y my; simp only at x2; omega
    · have := low x mx; simp only at y2; omega
    · exact follow_one more mx my x1 x2 y1 y2

theorem filtered {x : Cell} {off : Std.U64} {r} (h : core.option.Option.filter
    bald_macho_atom_pieces.find_piece_near.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1TupleU64U64UsizeBool (some x) off = ok r) :
    r = if off.val < x.2.1.val then some x else none := by
  unfold core.option.Option.filter at h
  dsimp only at h
  peel h with b test
  have test : ok (decide (off < x.2.1)) = ok b := test
  cases same test
  rw [← same h]
  by_cases c : off.val < x.2.1.val
  · rw [ite_eq_left (by simpa using c),ite_eq_left c]
  · rw [ite_eq_right (by simpa using c),ite_eq_right c]

section
variable {ps : Slice Cell} {off : Std.U64} {size : Nat} (follow : Follow size 0 (ps.val.map cell))
include follow

/-- The library's binary search returns the number of pieces that start at or before the offset. -/
theorem searched {pred : core.ops.function.FnMut Std.U64 Cell Bool} (test : ∀ x : Cell, pred.call_mut off x = ok (decide (x.1.val ≤ off.val),off))
    (some_ : ps.val ≠ []) {i} (h : core.slice.Slice.partition_point pred ps off = ok i) :
    ∃ x, 0 < i.val ∧ ps.val[i.val-1]? = some x ∧ x.1.val ≤ off.val ∧ (off.val < x.2.1.val ∨ ps.val.getLast? = some x) := by
  obtain ⟨c,x,hx,all,end_⟩ := follow_at follow (Nat.zero_le off.val) (by simpa using some_)
  obtain ⟨z,hz,rfl⟩ : ∃ z, ps.val[c]? = some z ∧ cell z = x := by simpa [Option.map_eq_some_iff] using hx
  have lt := (List.getElem?_eq_some_iff.mp hz).1
  have spec := core.slice.Slice.partition_point.spec pred ps off (c+1) lt fun i hi => by
    rw [test]
    have := all i _ (by rw [List.getElem?_map,List.getElem?_eq_getElem hi]; rfl)
    simp only [cell] at this
    simp only [this]
  rw [h] at spec
  simp only [WP.spec_ok] at spec
  refine ⟨z,by omega,by rw [spec]; exact hz,(all c _ hx).mpr (by omega),end_.imp_right fun e => ?_⟩
  rw [List.getLast?_map] at e
  obtain ⟨w,hw,ew⟩ := Option.map_eq_some_iff.mp e
  rw [hw]
  have : w = z := by
    simp only [cell,Prod.mk.injEq] at ew
    exact Prod.ext (UScalar.eq_of_val_eq ew.1) (Prod.ext (UScalar.eq_of_val_eq ew.2.1) (UScalar.eq_of_val_eq ew.2.2))
  rw [this]

theorem nothing_there {x : Cell} (last : ps.val.getLast? = some x) (past : x.2.1.val ≤ off.val) : ∀ q ∈ ps.val, ¬(q.1.val ≤ off.val ∧ off.val < q.2.1.val) := by
  intro q m
  have low := (follow_low follow).2 (cell q) (List.mem_map_of_mem m)
  have : x.2.1.val = size := by
    have : ∀ {l : List MachoLink.Bald.Piece} {p : Nat} {x}, Follow size p l → l.getLast? = some x → x.2.1 = size := by
      intro l
      induction l with
      | nil => intro p x _ e; simp at e
      | cons a l ih =>
        intro p x f e
        obtain ⟨_,_,more⟩ := f
        cases l with
        | nil => cases e; exact more
        | cons b l => exact ih more (by simpa using e)
    exact this (x := cell x) follow (by rw [List.getLast?_map,last]; rfl)
  simp only [cell] at low
  omega

/-- What `find_piece` finds. -/
theorem find_ok {r} (h : bald_macho_atom_pieces.find_piece ps off = ok r) :
    match r with
    | some x => x ∈ ps.val ∧ x.1.val ≤ off.val ∧ off.val < x.2.1.val
    | none => ∀ q ∈ ps.val, ¬(q.1.val ≤ off.val ∧ off.val < q.2.1.val) := by
  unfold bald_macho_atom_pieces.find_piece at h
  dsimp only at h
  have both {x : Cell} {r} (h : (do
      let b : Bool ← if off >= x.1 then ok (off < x.2.1) else ok false
      core.bool.Bool.then_some b x) = ok r) : (r = some x ∧ x.1.val ≤ off.val ∧ off.val < x.2.1.val) ∨ (r = none ∧ ¬(x.1.val ≤ off.val ∧ off.val < x.2.1.val)) := by
    peel h with b test
    have b_ : b = decide (x.1.val ≤ off.val ∧ off.val < x.2.1.val) := by
      rcases tested test with ⟨a,e⟩ | ⟨a,e⟩ <;> cases same e
      · have a : x.1.val ≤ off.val := a
        simp only [a,true_and]; rfl
      · have a : ¬x.1.val ≤ off.val := a
        simp only [a,false_and,decide_false]
    subst b_
    cases same h
    by_cases c : x.1.val ≤ off.val ∧ off.val < x.2.1.val
    · exact .inl ⟨by simp [c],c⟩
    · exact .inr ⟨by simp only [c]; rfl,c⟩
  rcases tested h with ⟨one,h⟩ | ⟨_,h⟩
  · peel h with x at_
    have at_ := entry at_
    have all : ps.val = [x] := by
      have len : ps.val.length = 1 := congrArg UScalar.val one
      obtain ⟨y,e⟩ := List.length_eq_one_iff.mp len
      rw [e] at at_ ⊢
      cases at_; rfl
    rcases both h with ⟨rfl,yes⟩ | ⟨rfl,no⟩
    · exact ⟨by simp [all],yes⟩
    · intro q m
      rw [all,List.mem_singleton] at m
      rw [m]; exact no
  · peel h with i cut
    by_cases some_ : ps.val = []
    · have none_ : r = none := by
        peel h with o sub
        peel h with cf go
        rcases one_less sub with ⟨rfl,_⟩ | ⟨b,rfl,_⟩ <;> cases same go
        · exact (same h).symm
        · dsimp only at h
          peel h with o1 get
          have get := got get
          rw [some_] at get
          simp only [List.getElem?_nil] at get
          subst get
          peel h with cf go
          cases same go
          exact (same h).symm
      subst none_
      simp [some_]
    · obtain ⟨x,pos,at_,low,high⟩ := searched follow (fun _ => rfl) some_ cut
      peel h with o sub
      peel h with cf go
      rcases one_less sub with ⟨_,no⟩ | ⟨b,rfl,_,less⟩
      · omega
      cases same go
      dsimp only at h
      peel h with o1 get
      have get := got get
      rw [less,at_] at get
      subst get
      peel h with cf go
      cases same go
      dsimp only at h
      rcases both h with ⟨rfl,yes⟩ | ⟨rfl,no⟩
      · exact ⟨List.mem_of_getElem? at_,yes⟩
      · rcases high with high | high
        · exact absurd ⟨low,high⟩ no
        · exact nothing_there follow high (by omega)

/-- The search from `near` finds the piece around an offset, whatever `near` is. -/
theorem near_ok {near r} (h : bald_macho_atom_pieces.find_piece_near ps off near = ok r) :
    match r.1 with
    | some x => x ∈ ps.val ∧ x.1.val ≤ off.val ∧ off.val < x.2.1.val
    | none => ps.val = [] ∨ ∃ x, ps.val.getLast? = some x ∧ x.1.val ≤ off.val := by
  unfold bald_macho_atom_pieces.find_piece_near at h
  have held {i : Std.Usize} {b} (h : bald_macho_atom_pieces.holds ps i off = ok b) (yes : b = true) {o r} (get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Cell) ps i = ok o)
      (keep : core.option.Option.filter
        bald_macho_atom_pieces.find_piece_near.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared3Shared1TupleU64U64UsizeBool o off = ok r) :
      ∃ x, r = some x ∧ x ∈ ps.val ∧ x.1.val ≤ off.val ∧ off.val < x.2.1.val := by
    subst yes
    unfold bald_macho_atom_pieces.holds at h
    rw [get] at h
    peel h with o1 is
    cases same is
    have at_ := got get
    cases o with
    | none => cases same h
    | some x =>
      have test : x.1.val ≤ off.val ∧ off.val < x.2.1.val := by
        rcases tested (show (if off ≥ x.1 then ok (decide (off < x.2.1)) else ok false) = ok true from h) with ⟨a,e⟩ | ⟨a,e⟩
        · exact ⟨a,by simpa using same e⟩
        · cases same e
      have keep := filtered keep
      rw [ite_eq_left test.2] at keep
      exact ⟨x,keep,List.mem_of_getElem? at_,test⟩
  peel h with b first
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · peel h with o get
    peel h with o1 keep
    cases same h
    obtain ⟨x,rfl,all⟩ := held first yes get keep
    exact all
  peel h with i next_
  peel h with b second
  rcases tested h with ⟨yes,h⟩ | ⟨_,h⟩
  · try (peel h with j again; cases same (next_.symm.trans again))
    peel h with o get
    peel h with o1 keep
    cases same h
    obtain ⟨x,rfl,all⟩ := held second yes get keep
    exact all
  peel h with i cut
  peel h with o sub
  peel h with cf go
  by_cases some_ : ps.val = []
  · rcases one_less sub with ⟨rfl,_⟩ | ⟨b,rfl,_⟩ <;> cases same go
    · dsimp only at h
      peel h with o go
      cases same go
      cases same h; exact .inl some_
    · dsimp only at h
      peel h with o get
      have get := got get
      rw [some_] at get
      simp only [List.getElem?_nil] at get
      subst get
      peel h with o keep
      cases same keep
      cases same h; exact .inl some_
  · obtain ⟨x,pos,at_,low,high⟩ := searched follow (fun _ => rfl) some_ cut
    rcases one_less sub with ⟨_,no⟩ | ⟨b,rfl,_,less⟩
    · omega
    cases same go
    dsimp only at h
    peel h with o get
    have get := got get
    rw [less,at_] at get
    subst get
    peel h with o keep
    have keep := filtered keep
    cases same h
    by_cases c : off.val < x.2.1.val
    · rw [ite_eq_left c] at keep
      subst keep
      exact ⟨List.mem_of_getElem? at_,low,c⟩
    · rw [ite_eq_right c] at keep
      subst keep
      exact .inr ⟨x,high.resolve_left c,low⟩

theorem piece_at_ok {near r} (h : piece_at ps off near = ok r) (some_ : ps.val ≠ []) : Around (ps.val.map cell) off.val r.1.val := by
  unfold piece_at at h
  peel h with f run
  have found := near_ok follow run
  obtain ⟨found_,near1⟩ := f
  dsimp only at found h
  peel h with o which
  peel h with i take
  cases same h
  have around {x : Cell} (m : x ∈ ps.val) (low : x.1.val ≤ off.val) (high : off.val < x.2.1.val ∨ ps.val.getLast? = some x) (is : o = some x) :
      Around (ps.val.map cell) off.val i.val := by
    subst is
    cases same take
    exact ⟨_,_,List.mem_map_of_mem m,low,high.imp_right fun e => by rw [List.getLast?_map,e]; rfl⟩
  cases found_ with
  | some x =>
    exact around found.1 found.2.1 (.inl found.2.2) (same which).symm
  | none =>
    obtain ⟨x,last,low⟩ := found.resolve_left some_
    refine around (List.mem_of_getLast? last) low (.inr last) ?_
    have which : core.slice.Slice.last ps = ok o := which
    have := same which
    rw [← this,← last]
end

#print axioms piece_at_ok

end MachoCut
