import LinkNativeAlign

/-! Compute the placement offsets of a whole output section, advancing
the cursor after each initialized or zero-fill input. Script advances
are supplied by the reference plan. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkReference.Packing Relr.Dynamic.Place
namespace LinkReference.Native
set_option maxHeartbeats 2000000

structure Entry where
  id : Nat
  output : Nat
  offset : Nat

def describe (base index : Nat) (piece : Piece) : Entry :=
  ⟨piece.part.block.id,index,piece.addr - base⟩

def group (base index : Nat) : Nat → List Part → List Nat → Result (List Entry × Nat)
  | cursor, [], ds => ok ([],base + cursor + ds.headD 0)
  | cursor, p :: ps, ds => do
    let (off,next) ← advance (cursor + ds.headD 0) (max 1 p.alignment) p.size
    let (rest,stop) ← group base index next.val ps ds.tail
    ok (⟨p.block.id,index,off.val⟩ :: rest,stop)

private theorem group_ok (base index cursor : Nat) (ps : List Part) (ds : List Nat)
    (aligned : ∀ p ∈ ps, max 1 p.alignment ∣ maxAlignment ∧ max 1 p.alignment ∣ base)
    (fit : finish (base+cursor) ps ds < bound) :
    group base index cursor ps ds =
      ok ((place (base+cursor) ps ds).map (describe base index),finish (base+cursor) ps ds) := by
  induction ps generalizing cursor ds with
  | nil => rfl
  | cons p ps ih =>
    rw [finish] at fit
    let n := base + cursor + ds.headD 0
    have room : start p n + p.size < bound := lt_of_le_of_lt (advances ..) fit
    obtain ⟨dvd,multiple⟩ := aligned p List.mem_cons_self
    obtain ⟨off,next,step,addr,endPos⟩ :=
      advance_ok (show base ≤ n by unfold n; omega) dvd multiple room
    rw [show n-base = cursor + ds.headD 0 by unfold n; omega] at step
    change base + off.val = start p n at addr
    change base + next.val = start p n + p.size at endPos
    have run := ih next.val ds.tail (fun q m => aligned q (List.mem_cons_of_mem _ m))
      (by rw [endPos]; exact fit)
    rw [endPos] at run
    have offset : start p n - base = off.val := by omega
    rw [group,step,bind_ok]
    simp [n] at run offset
    simp [run,place,finish,describe,offset]

private theorem strongest (ps : List Part)
    (all : ∀ p ∈ ps, max 1 p.alignment ∣ maxAlignment) :
    ps.foldr (fun p a => max p.alignment a) 1 ∣ maxAlignment := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have tail := ih (fun q m => all q (List.mem_cons_of_mem _ m))
    rw [List.foldr_cons]
    by_cases le : p.alignment ≤ ps.foldr (fun p a => max p.alignment a) 1
    · rwa [Nat.max_eq_right le]
    rw [Nat.max_eq_left (Nat.le_of_not_ge le)]
    have one : 1 ≤ ps.foldr (fun p a => max p.alignment a) 1 := by
      generalize ps = xs
      induction xs with
      | nil => simp
      | cons x xs h => rw [List.foldr_cons]; omega
    simpa [Nat.max_eq_right (by omega : 1 ≤ p.alignment)] using all p List.mem_cons_self

structure Eligible (s : Placed) : Prop where
  fits : s.stop < bound
  aligned : s.group.align ∣ s.addr
  parts : ∀ p ∈ s.group.parts, max 1 p.alignment ∣ maxAlignment

theorem eligible {j : Job} (scope : Supported j) {s : Packing.OutputSection}
    (mem : s ∈ outputs j) : Eligible s.placed := by
  obtain ⟨region,sectionMem⟩ := output_mem mem
  have start := Nat.dvd_of_mod_eq_zero (begins sectionMem).2
  have fits : s.placed.stop < bound := by
    have upper : s.region.stop ≤ endAt j := (bounds region).2.2.1
    exact lt_of_le_of_lt (Region.spans sectionMem).2.1
      (lt_of_le_of_lt upper (lt_trans scope.1 (by decide)))
  have valid (p) (m : p ∈ s.placed.group.parts) : max 1 p.alignment ∣ maxAlignment := by
    have inside : p ∈ j.parts := by
      rw [← (design j).perm.mem_iff,← output_groups,List.flatMap_map]
      exact List.mem_flatMap.mpr ⟨s,mem,m⟩
    exact (scope.2.2.2.1 p inside).2
  exact ⟨fits,start,valid⟩

theorem Eligible.power {s : Placed} (h : Eligible s) : s.group.align ∣ maxAlignment :=
  strongest _ h.parts

theorem section_ok {s : Placed} (h : Eligible s) (index : Nat) :
    group s.addr index 0 s.group.parts s.group.padding =
      ok (s.pieces.map (describe s.addr index),s.stop) := by
  apply group_ok s.addr index 0 _ _ _ h.fits
  intro p hit
  refine ⟨h.parts p hit,Nat.dvd_trans ?_ h.aligned⟩
  have le := Group.alignment hit
  obtain ⟨i,small⟩ := alignment_power (n := 46) (h.parts p hit)
  obtain ⟨k,big⟩ := alignment_power (n := 46) h.power
  change s.group.align = 2^k at big
  rw [small,big] at le ⊢
  exact (Nat.pow_dvd_pow_iff_pow_le_pow (by decide : 0 < 2)).mpr le

end LinkReference.Native
