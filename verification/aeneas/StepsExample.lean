import RunForward
import MoveExample
import PeSteps

/-! Each thing that Bald does to placements, done to the object of `MoveExample`: sections 0 and 64 are at bytes 4 and 20 of output section 1, and section 2 at byte 8 of section 2.
Each has 4 bytes. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_placements PartialLoop RunForward
open PeMoves PeSpots PeWritten PeSteps MoveExample
open PeLink.Meaning (Key Need Packed)
open PeLink.Meaning.Packed (Step Steps)
namespace StepsExample

def need (_ : Key) : Need := ⟨4,4,true⟩
def outs : List (Nat × Nat) := [(0,4),(24,4),(12,4)]
def after (l : List bald_pe_write_plan.Placement) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Placements := object l h

theorem shifted : before.shift 1#u32 8#u64 32#u64 = ok (.Ok (),after [at_ 1#u32 4#u64,at_ 2#u32 8#u64,at_ 1#u32 52#u64]) := by
  forward [before,after,object,at_]
theorem joined : before.join 2#u32 1#u32 24#u64 = ok (.Ok (),after [at_ 1#u32 4#u64,at_ 1#u32 32#u64,at_ 1#u32 20#u64]) := by
  forward [before,after,object,at_]
theorem spread_ : before.spread 1#u32 (.from [(8#u64,16#u64),(16#u64,20#u64)] (by simp; scalar_tac)) = ok (.Ok (),after [at_ 1#u32 4#u64,at_ 2#u32 8#u64,at_ 1#u32 40#u64]) := by
  forward [before,after,object,at_]
theorem relocated : before.relocate doubled 1#u32 0#u32 () = ok (after [at_ 0#u32 8#u64,at_ 2#u32 8#u64,at_ 0#u32 40#u64]) := by
  forward [before,after,object,at_,doubled,twice]
  rfl
/-- Section 2 goes to byte 24 of section 1. -/
def goes_ : Slice (Std.U32 × Std.U64) := .from [(0#u32,0#u64),(1#u32,0#u64),(1#u32,24#u64)] (by simp; scalar_tac)
theorem sent : before.send goes_ = ok (.Ok (),after [at_ 1#u32 4#u64,at_ 1#u32 32#u64,at_ 1#u32 20#u64]) := by
  forward [before,after,object,at_,goes_]

def role (_ _ : Nat) : Role := .whole
def nothing (_ : Key) : Option (Nat × Nat) := none
noncomputable def was : Packed := layout role [before] outs nothing

private theorem all_of {q : Placements} {op : Placements → Result (core.result.Result Unit bald_failure.Failure × Placements)} (h : op before = ok (.Ok (),q)) : List.Forall₂ (fun p q => op p = ok (.Ok (),q)) [before] [q] := .cons h .nil

/-- There is nothing but the three sections. -/
theorem three_ {k : Key} {i p : Nat} (h : was.spot k = some (i,p)) : i = 1 ∧ (p = 4 ∨ p = 20) ∨ i = 2 ∧ p = 8 := by
  cases k with
  | part o n =>
    cases o with
    | succ o => simp [was,layout,spot,role] at h
    | zero =>
      have h : PeSpots.place before n = some (i,p) := by simpa [was,layout,spot,role] using h
      unfold PeSpots.place before at h
      rw [three] at h
      obtain ⟨j,_,h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
      match j with
      | 0 => cases hx; simp [at_,Kept] at h; omega
      | 1 => cases hx; simp [at_,Kept] at h; omega
      | 2 => cases hx; simp [at_,Kept] at h; omega
      | j+3 => cases hx
  | hidden o n => simp [was,layout,role] at h
  | _ => simp [was,layout,nothing] at h

theorem shift : ∃ z, Step need was z :=
  ⟨_,shift_step (all_of shifted) (own' := nothing) (fun _ => rfl) (n := 24) (g := 4) (n' := 56) (g' := 4) rfl (fun k p h lt => by
    rcases three_ h with ⟨_,rfl | rfl⟩ | ⟨e,_⟩
    · exact .inl (by simp [need])
    · simp at lt
    · simp at e) (by decide) (by decide) (by decide)⟩

theorem join : ∃ z, Step need was z :=
  ⟨_,join_step (all_of joined) (own' := nothing) (fun _ => rfl) (by decide) (o := (0,1)) (n := 12) (g := 4) (m := 24) (f := 4) (n' := 36) (g' := 4) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)⟩

theorem spread : ∃ z, Steps need was z :=
  ⟨_,spread_all (by simp) (all_of spread_) (own' := nothing) (fun _ => rfl) (by simp [Climbs]) (n := 24) (g := 4) rfl (by simp) (fun k p h b m lt => by
    simp only [Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases three_ h with ⟨_,rfl | rfl⟩ | ⟨e,_⟩
    · rcases m with rfl | rfl <;> exact .inl (by simp [need])
    · rcases m with rfl | rfl <;> simp at lt
    · simp at e)⟩

theorem relocate : ∃ z, Step need was z := by
  refine ⟨_,relocate_step (to_ := twice) (fun _ => rfl) (.cons relocated .nil) (goes := fun q => if q < 64 then some (2*q) else none) (fun a => ?_) (own' := nothing) (fun _ => rfl) (by decide)
    (fun k p h => ?_) (n := 24) (g := 4) (m := 0) (f' := 4) (n' := 44) (g' := 4) (o := (0,1)) rfl rfl (fun k p b h hb => ?_) (by decide) (by decide) fun k k' p p' b b' h h' hb hb' _ _ le => ?_⟩
  · unfold twice
    split
    · change some (BitVec.ofNat 64 (2*a.val)).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    · rfl
  · rcases three_ h with ⟨_,rfl | rfl⟩ | ⟨e,_⟩
    · rfl
    · rfl
    · simp at e
  · rcases three_ h with ⟨_,rfl | rfl⟩ | ⟨e,_⟩
    · cases hb; simp [need]
    · cases hb; simp [need]
    · simp at e
  · split at hb <;> cases hb
    split at hb' <;> cases hb'
    simp only [need] at le ⊢
    omega

/-- `/merge` of section 2 into 1, once as a step and once by `send`. -/
theorem merges : ∃ z, Step need was z ∧ layout role [after [at_ 1#u32 4#u64,at_ 1#u32 32#u64,at_ 1#u32 20#u64]] z.outs z.spot = z := by
  obtain ⟨z,step,_,follows⟩ := (Follows.start [none,none,none] (by simp) was).merge (need := need) (s := 2#u32) (d := 1#u32) (by_ := 24#u64) (o := (0,1)) rfl rfl (by decide)
    (n := 12) (g := 4) (m := 24) (f := 4) (n' := 36) (g' := 4) rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨z,step,follows.send (moved := goes_) (fun o t h => ?_) (all_of sent) fun _ _ => rfl⟩
  have cases_ : (o = 0#u32 ∧ t = (0#u32,0#u64)) ∨ (o = 1#u32 ∧ t = (1#u32,0#u64)) ∨ (o = 2#u32 ∧ t = (1#u32,24#u64)) := by
    simp only [goes_,Slice.from_val] at h
    rcases Nat.lt_or_ge o.val 3 with lt | ge
    · rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2) with e | e | e <;> rw [e] at h <;> cases h
      · exact .inl ⟨UScalar.eq_of_val_eq e,rfl⟩
      · exact .inr (.inl ⟨UScalar.eq_of_val_eq e,rfl⟩)
      · exact .inr (.inr ⟨UScalar.eq_of_val_eq e,rfl⟩)
    · rw [List.getElem?_eq_none (by simpa using ge)] at h; cases h
  rcases cases_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact show Trail [none,none,some (1#u32,24#u64)] 0#u32 0#u32 0 from .stays rfl
  · exact show Trail [none,none,some (1#u32,24#u64)] 1#u32 1#u32 0 from .stays rfl
  · exact show Trail [none,none,some (1#u32,24#u64)] 2#u32 1#u32 ((24#u64 : Std.U64).val+0) from .goes rfl (.stays rfl)

/-- Section 2 is equal to section 0. -/
theorem fold : ∃ z, Steps need (layout (fun _ n => if n = 2 then .absent else .whole) [copied_] outs nothing) z := by
  have here : spot [copied_] (0,0) = some (1,32) := by
    change PeSpots.place copied_ 0 = _
    unfold PeSpots.place copied_
    rw [three]
    simp [object,at_,List.idxOf?,List.findIdx?,List.findIdx?.go,Kept]
  refine ⟨_,fold_steps (rows := [((0,2),(0,0))]) (by simp) (by simp) (fun r m => ?_) (by simp [need])⟩
  cases List.mem_singleton.mp m
  exact ⟨rfl,by rw [here]; rfl,ends.2.trans here.symm⟩

#print axioms shift
#print axioms join
#print axioms spread
#print axioms relocate
#print axioms merges
#print axioms fold
end StepsExample
