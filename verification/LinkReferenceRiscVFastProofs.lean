import LinkReferenceRiscVFast
import LinkReferenceRiscVProgress

/-! The widening pass stops at a genuine fixed point. Its measure
does not count padding, which can grow as instructions shrink. -/
namespace LinkReference.RiscV.Fast
open Arch LinkObjects LinkPlan Relr.Elf

theorem settled {j rs es final} (positive : Saves es) (ok : widenAll j rs es = .ok final) :
    Saves final ∧ saving final ≤ saving es ∧
    ∃ edits placed, padding j rs final = .ok edits ∧ resize edits j = .ok placed ∧
      step j placed edits final = final := by
  induction es using widenAll.induct j with
  | case1 es ih =>
    rw [widenAll] at ok
    obtain ⟨edits,pads,ok⟩ := bind_read ok
    obtain ⟨placed,placedOK,ok⟩ := bind_read ok
    obtain ⟨pos,stable⟩ := progress j placed edits positive
    dsimp only at ok
    split at ok
    · rename_i lt
      obtain ⟨good,size,done⟩ := ih edits placed lt pos ok
      exact ⟨good,Nat.le_trans size (Nat.le_of_lt lt),done⟩
    rename_i stop
    cases ok
    exact ⟨positive,Nat.le_refl _,edits,placed,pads,placedOK,stable.resolve_right stop⟩

/-- No encoding discarded by the final offset check can link. -/
theorem fits_of_solved {align j rs es s} (ok : solve align j rs es = .ok s) :
    fits (windows j rs) (padRows rs) es := by
  obtain ⟨_,edits,_,_,inRange⟩ := solve_result ok
  unfold fits
  rwa [← edits]

/-- The one-path pass uses only the allowed widths. It cannot
return an assignment outside any fixed branch's offset interval. -/
theorem guided_plan {ws pads rows acc es} (ok : guided ws pads rows acc = some es) :
    RelaxSearch.Plan Edit.alternatives rows acc es ∧ fits ws pads es := by
  induction rows generalizing acc with
  | nil =>
    rw [guided] at ok
    split at ok
    · cases ok
      exact ⟨.leaf,by assumption⟩
    contradiction
  | cons e rows ih =>
    rw [guided] at ok
    split at ok
    · contradiction
    rename_i o chosen
    obtain ⟨plan,done⟩ := ih ok
    exact ⟨.step (List.mem_of_find?_eq_some chosen) plan,done⟩

end LinkReference.RiscV.Fast

namespace LinkReference.RiscV
open LinkObjects Packing Relr.Dynamic

/-- A fixed assignment to dot resets the location counter independently
of the sizes of preceding sections in a successful script run. -/
theorem constant_dot {e f : Script.Env} {t n}
    (gnu : e.lld = false) (outside : e.body = none)
    (literal : constantValue t = some n) (ok : Script.assign e "." t = some f) :
    f.dot = n % Relr.Dynamic.Place.bound := by
  unfold constantValue at literal
  split at literal <;> try contradiction
  rename_i s folded
  have notDot : s ≠ "." := by
    rintro rfl
    have no : Script.literal false "." = none := by decide
    rw [no] at literal
    contradiction
  have notHeaders : s ≠ "SIZEOF_HEADERS" := by
    rintro rfl
    have no : Script.literal false "SIZEOF_HEADERS" = none := by decide
    rw [no] at literal
    contradiction
  have value : Script.resolve e t = some (n % Relr.Dynamic.Place.bound,none) := by
    simp [Script.resolve, Script.eval, gnu, folded, Script.evaluate, Script.atom,
      notDot, notHeaders, literal, Script.publish, Script.number, outside, Script.owner]
  unfold Script.assign at ok
  rw [value] at ok
  simp only [Option.bind_eq_bind, Option.bind_some, beq_self_eq_true, ite_true] at ok
  obtain ⟨_,_,ok⟩ := Script.bind_ok.mp ok
  cases ok
  rfl

/-- Holding the contribution order and alignments fixed, decreasing
any sizes and the initial address can only decrease the final cursor.
Ordinary groups have no script advances. -/
theorem packed_bound (ps : List Part) (f g : Part → Nat)
    (smaller : ∀ p, f p ≤ g p) {a b : Nat} (le : a ≤ b) :
    finish a (ps.map fun p => {p with size := f p}) [] ≤
    finish b (ps.map fun p => {p with size := g p}) [] := by
  induction ps generalizing a b with
  | nil => simpa [finish]
  | cons p ps ih =>
    simp only [List.map_cons,finish,List.headD_nil,Nat.add_zero,List.tail_nil]
    apply ih
    apply Nat.add_le_add _ (smaller p)
    apply Nat.mul_le_mul_left
    apply Nat.div_le_div_right
    change a + max 1 p.alignment - 1 ≤ b + max 1 p.alignment - 1
    omega

/-- An interval containing the final displacement cannot suppress an
encodable C.J or JAL. Includes both signed boundaries. -/
theorem widthFloor_valid {lo delta hi : Int} (low : lo ≤ delta) (high : delta ≤ hi) :
    (near delta → widthFloor lo hi ≤ 2) ∧ (reachable delta → widthFloor lo hi ≤ 4) := by
  simp only [near,reachable,decide_eq_true_eq,Bool.or_eq_true,widthFloor]
  split
  · omega
  split <;> omega

/-- Bound the displacement even when packing moves both bases and
the two offsets move independently. Within an input both base bounds
can be replaced by zero. -/
theorem displacement_interval (delta : Int) {src dst srcCap dstCap a b aLo aHi bLo bHi : Nat}
    (s : src ≤ srcCap) (t : dst ≤ dstCap)
    (aa : aLo ≤ a ∧ a ≤ aHi) (bb : bLo ≤ b ∧ b ≤ bHi) :
    let lo := delta + bLo - dstCap - aHi
    let hi := delta + bHi + srcCap - aLo
    let d := delta + b - dst - a + src
    (near d → widthFloor lo hi ≤ 2) ∧ (reachable d → widthFloor lo hi ≤ 4) := by
  dsimp
  apply widthFloor_valid <;> omega

end LinkReference.RiscV
