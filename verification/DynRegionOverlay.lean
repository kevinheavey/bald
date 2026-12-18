import DynRegion

/-! Select MEMORY banks, assign an aligned starting address and spend
overlay groups. A packet can have an arbitrary number of overlay members.
The proposed load address precedes any PT_LOAD AT override. -/
namespace Relr.Dynamic.Region
open Place.Mir

structure Attr where
  write : Bool
  alloc : Bool
  exec : Bool
  init : Bool

def bit (x : Attr) (lld : Bool) (c : Char) : Option Bool :=
  match c.toLower with
  | 'r' => some (!x.write)
  | 'w' => some (if lld then x.write else !x.exec && (x.write || x.init))
  | 'x' => some x.exec
  | 'i' | 'l' => some x.init
  | 'a' => some x.alloc
  | _ => none

def filterAux (x : Attr) (lld : Bool) : List Char → Bool → Bool → Bool → Option Bool
  | [],_,yes,no => some (yes && !no)
  | c::cs,inv,yes,no =>
    if c == '!' then filterAux x lld cs (!lld || !inv) yes no
    else do
      let hit ← bit x lld c
      filterAux x lld cs inv (yes || (!inv && hit)) (no || (inv && hit))

def accepts (x : Attr) (lld : Bool) (s : String) :=
  if s.isEmpty || (!lld && s.toList.all (· == '!')) then none
  else filterAux x lld s.toList false false false

def pick (x : Attr) (lld : Bool) (bs : List (String × Bank)) :=
  bs.find? (fun b => accepts x lld b.1 == some true)

theorem first {x : Attr} {lld : Bool} {bs : List (String × Bank)} {b : String × Bank}
    (h : pick x lld bs = some b) :
    accepts x lld b.1 = some true ∧ ∃ pre post, bs = pre ++ b :: post ∧
      ∀ y ∈ pre, accepts x lld y.1 ≠ some true := by
  simpa [pick] using (List.find?_eq_some.mp h)

/-- A checked cursor is the least aligned address at or beyond the
current position. The region end itself can exceed the address width. -/
def allocate (b : Bank) (cursor align size : Nat) :=
  let a := up cursor align
  if 0 < align ∧ a+size ≤ min b.stop high then some a else none

theorem least (b : Bank) (cursor align size : Nat) :
    (∃ a, allocate b cursor align size = some a) ↔
    0 < align ∧ ∃ a, cursor ≤ a ∧ a % align = 0 ∧ a+size ≤ min b.stop high := by
  unfold allocate
  dsimp only
  constructor
  · rintro ⟨_,h⟩
    split at h
    · rename_i ok
      obtain ⟨a,m,_⟩ := Place.aligned cursor align ok.1
      exact ⟨ok.1,_,a,m,ok.2⟩
    · contradiction
  · rintro ⟨pos,a,lo,m,le⟩
    have k := (Place.aligned cursor align pos).2.2 a lo m
    exact ⟨_,if_pos ⟨pos,by omega⟩⟩

def peak : List Nat → Nat
  | [] => 0
  | n::ns => max n (peak ns)

def total : List Nat → Nat
  | [] => 0
  | n::ns => n + total ns

theorem exactPeak (ns : List Nat) (n : Nat) :
    peak ns ≤ n ↔ ∀ x ∈ ns, x ≤ n := by
  induction ns <;> simp [peak,Nat.max_le, *]

theorem peakTotal (ns : List Nat) : peak ns ≤ total ns := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => simp only [peak,total]; omega

def endV (v : Nat) (sizes : List Nat) := v + peak sizes

def overlay (v : Nat) : Nat → List Nat → List Place.Row
  | _,[] => []
  | l,n::ns => ⟨v,0,l⟩ :: overlay v (l+n) ns

theorem plus (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs <;> simp [total,Nat.add_assoc, *]

theorem member (v l : Nat) (xs ys : List Nat) (n : Nat) :
    (overlay v l (xs ++ n :: ys))[xs.length]? = some ⟨v,0,l+total xs⟩ ∧
    v+n ≤ endV v (xs ++ n :: ys) ∧
    l+total xs+n+total ys = l+total (xs ++ n :: ys) := by
  have le := (exactPeak (xs ++ n :: ys) _).mp (Nat.le_refl _) n (by simp)
  refine ⟨?_,Nat.add_le_add_left le v,by rw [plus,total]; omega⟩
  clear le
  induction xs generalizing l with
  | nil => simp [overlay,total]
  | cons a as ih => simp [overlay,total,ih,Nat.add_assoc]

theorem separated (v l n m : Nat) (xs mid ys : List Nat) :
    let rows := overlay v l (xs ++ n :: mid ++ m :: ys)
    ∃ first second, rows[xs.length]? = some first ∧
      rows[(xs ++ n :: mid).length]? = some second ∧
      first.v = second.v ∧ first.lma + n ≤ second.lma := by
  refine ⟨⟨v,0,l+total xs⟩,⟨v,0,l+total (xs ++ n :: mid)⟩,?_,
    (member v l (xs ++ n :: mid) ys m).1,rfl,?_⟩
  · simpa only [List.append_assoc,List.cons_append] using (member v l xs (mid ++ m :: ys) n).1
  · dsimp only; rw [plus,total]; omega

def visits (v : Nat) (lld : Bool) (ns : List Nat) :=
  ns.map (fun n => Visit.mk v n true true lld)

theorem spent {b : Bank} {v : Nat} (lld : Bool) (ns : List Nat) (cur : Nat)
    (lo : b.origin ≤ v) (prior : v ≤ cur) (room : cur ≤ b.stop)
    (upper : endV v ns ≤ min b.stop high) :
    walk b cur false (visits v lld ns) = some (max cur (endV v ns),false) := by
  unfold endV at *
  induction ns generalizing cur with
  | nil => simp [visits,walk,peak,Nat.max_eq_left prior]
  | cons x xs ih =>
    rw [peak] at upper ⊢
    have hh : move b cur ⟨v,x,true,true,lld⟩ = some (max (v+x) cur) := by
      have within : v ≤ sat b.stop := by unfold sat; omega
      simp [move,update,Visit.below,Visit.inside,lo,within,Nat.not_lt_of_ge lo]
      rw [show sat (v+x) = v+x by unfold sat; omega]
    change walk b cur false (⟨v,x,true,true,lld⟩::visits v lld xs) = _
    rw [walk,hh]
    have step := ih (max (v+x) cur) (by omega) (by omega) (by omega)
    have valid : decide (b.stop < max (v+x) cur) = false := by simp; omega
    simp only [bind,Option.bind,valid,Bool.false_or]
    simpa only [show max (max (v+x) cur) (v+peak xs) = max cur (v + max x (peak xs)) by omega]
      using step

theorem packed {b : Bank} {v : Nat} (lld : Bool) (ns : List Nat)
    (lo : b.origin ≤ v) (upper : endV v ns ≤ min b.stop high) :
    walk b v false (visits v lld ns) = some (endV v ns,false) := by
  have t := spent lld ns v lo (by omega) (by unfold endV at *; omega) upper
  rw [Nat.max_eq_right (by unfold endV; omega : v ≤ endV v ns)] at t
  exact t

def loadCursor (lld shared named advances : Bool) (cur padding align lma size : Nat) :=
  let first := if lld && !shared then
      up (sat (cur + (if named then 0 else padding))) (max align 1)
    else lma
  sat (first + if advances then size else 0)

theorem independent (named advances : Bool) (cur pad align a b size : Nat) :
    loadCursor true false named advances cur pad align a size =
    loadCursor true false named advances cur pad align b size := rfl

theorem loadEnd (cur pad align lma size : Nat)
    (fit : up (cur+pad) (max align 1) + size ≤ high) :
    loadCursor true false false true cur pad align lma size =
      up (cur+pad) (max align 1) + size := by
  have le := (Place.aligned (cur+pad) (max align 1) (by omega)).1
  simp [loadCursor,sat,Nat.min_eq_right fit,Nat.min_eq_right (show cur+pad ≤ high by omega)]

end Relr.Dynamic.Region
