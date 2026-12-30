import PeSpots
import PeWritten

/-! Sections 0, 2 and 64 of an object, the second of which is in another output section. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_placements PartialLoop
open bald_pe_write_plan (Placement)
open PeMoves PeStays PeSpots PeWritten
namespace MoveExample

def at_ (out : Std.U32) (off : Std.U64) : Placement := ⟨0#u32,out,off,.Retained,false,false⟩
def object (stored : List Placement) (h : stored.length ≤ Std.Usize.max) : Placements :=
  ⟨⟨.from [(5#u64,0#u32),(1#u64,2#u32)] (by simp; scalar_tac),66#usize⟩,.from stored h,alloc.vec.Vec.new _⟩
def before : Placements := object [at_ 1#u32 4#u64,at_ 2#u32 8#u64,at_ 1#u32 20#u64] (by simp; scalar_tac)

/-- Output section 2 is at byte 8 of section 1. -/
def moves : List (Option (Std.U32 × Std.U64)) := [none,none,some (1#u32,8#u64)]

theorem trail : Trail moves 2#u32 1#u32 ((8#u64 : Std.U64).val+0) := .goes rfl (.stays rfl)

/-- Section 1 goes to byte 16 of section 0, and so section 2 to byte 24. -/
theorem merged : Trail (moves.set 1 (some (0#u32,16#u64))) 2#u32 0#u32 ((16#u64 : Std.U64).val+((8#u64 : Std.U64).val+0)) := by
  have := trail.merge (s := 1#u32) (d := 0#u32) (by_ := 16#u64) rfl rfl (by decide)
  rwa [ite_eq_left rfl] at this

def moved : Slice (Std.U32 × Std.U64) := .from [(0#u32,0#u64),(1#u32,0#u64),(1#u32,8#u64)] (by simp; scalar_tac)

theorem sent : Gives (before.send moved) fun r => r.1 = some () → ∀ n o q, place before n = some (o,q) →
    ∃ (a t : Std.U32) (by_ : Nat), a.val = o ∧ Trail moves a t by_ ∧ place r.2 n = some (t.val,q+by_) := by
  refine send_place before moved moves fun o t h => ?_
  have cases_ : (o = 0#u32 ∧ t = (0#u32,0#u64)) ∨ (o = 1#u32 ∧ t = (1#u32,0#u64)) ∨ (o = 2#u32 ∧ t = (1#u32,8#u64)) := by
    simp only [moved,Slice.from_val] at h
    rcases Nat.lt_or_ge o.val 3 with lt | ge
    · rcases (by omega : o.val = 0 ∨ o.val = 1 ∨ o.val = 2) with e | e | e <;> rw [e] at h <;> cases h
      · exact .inl ⟨UScalar.eq_of_val_eq e,rfl⟩
      · exact .inr (.inl ⟨UScalar.eq_of_val_eq e,rfl⟩)
      · exact .inr (.inr ⟨UScalar.eq_of_val_eq e,rfl⟩)
    · rw [List.getElem?_eq_none (by simpa using ge)] at h; cases h
  rcases cases_ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .stays rfl
  · exact .stays rfl
  · exact trail

/-- What is behind byte 4 of section 1 goes up by 10, and by 20 from byte 16 on. -/
theorem spread_ : Gives (before.spread 1#u32 (.from [(4#u64,10#u64),(16#u64,20#u64)] (by simp; scalar_tac))) fun r => r.1 = some () →
    ∀ n, place r.2 n = (place before n).map fun (o,q) => if o = (1#u32 : Std.U32).val then (o,q+far [(4#u64,10#u64),(16#u64,20#u64)] q) else (o,q) := by
  have h := spread_place before 1#u32 (.from [(4#u64,10#u64),(16#u64,20#u64)] (by simp; scalar_tac)) (by simp)
  simpa only [Slice.from_val] using h

/-- Section 64 stays. -/
def stays (n : Nat) : Bool := decide (n = 64)
def marks : core.ops.function.Fn Unit Std.Usize Bool := ⟨⟨⟨fun _ i => ok (stays i.val)⟩,fun f i => ok (stays i.val,f)⟩,fun _ i => ok (stays i.val)⟩

theorem shifted_but : Gives (before.shift_but marks 1#u32 4#u64 32#u64 ()) fun r => r.1 = some () →
    ∀ n, place r.2 n = (place before n).map fun (o,q) => if o = 1 ∧ 4 ≤ q ∧ stays n = false then (o,q+32) else (o,q) :=
  shift_but_place (fn := marks) (f := ()) (stays := stays) (fun _ => rfl) before 1#u32 4#u64 32#u64 (by simp [before,object]; scalar_tac)

/-- Each offset doubles, but those from 16 on have no new place. -/
def twice (o : Std.U64) : Option Std.U64 := if o.val < 16 then some ⟨BitVec.ofNat 64 (2*o.val)⟩ else none
def doubled : core.ops.function.Fn Unit Std.U64 (Option Std.U64) := ⟨⟨⟨fun _ i => ok (twice i)⟩,fun f i => ok (twice i,f)⟩,fun _ i => ok (twice i)⟩

theorem relocated : Gives (before.relocate doubled 1#u32 0#u32 ()) fun r => ∀ n o q, place before n = some (o,q) →
    ∃ a : Std.U64, a.val = q ∧ place r n = some (if o = 1 then (twice a).elim (o,q) fun b => (0,b.val) else (o,q)) :=
  relocate_place (fn := doubled) (f := ()) (to_ := twice) (fun _ => rfl) before 1#u32 0#u32

/-! ## Threads -/

/-- Sections 0 and 64 get offsets, in another order. Section 2 is a copy of section 0. -/
def placed_ : Placements := object [at_ 1#u32 32#u64,at_ 2#u32 8#u64,at_ 1#u32 0#u64] (by simp; scalar_tac)
def copied_ : Placements := object [at_ 1#u32 32#u64,at_ 1#u32 32#u64,at_ 1#u32 0#u64] (by simp; scalar_tac)

private theorem three (l h) : sections 0 (object l h).slots.blocks.val = [0,2,64] := by
  change sections 0 [(5#u64,0#u32),(1#u64,2#u32)] = _
  decide

private theorem good (l h) : PeWritten.Good (object l h) := by
  refine ⟨fun b x hb => ?_,by rw [three]; simp; scalar_tac⟩
  change [((5#u64 : Std.U64),(0#u32 : Std.U32)),(1#u64,2#u32)][b]? = some x at hb
  match b with
  | 0 | 1 =>
    cases hb
    change _ = (sections 0 (List.take _ [((5#u64 : Std.U64),(0#u32 : Std.U32)),(1#u64,2#u32)])).length
    decide
  | b+2 => cases hb

private theorem sharing (a b h k) : Sharing (.from [shared (object a h) (object b k)] (by simp; scalar_tac)) [object a h] [object b k] := by
  refine ⟨by simp,fun o p q hp hq => ?_,fun p hp => by cases List.mem_singleton.mp hp; exact good _ _⟩
  cases o with
  | zero => cases hp; cases hq; rfl
  | succ o => cases hp

/-- The slot of each section. -/
private theorem slot (l h) (n k : Std.Usize) (is : [0,2,64].idxOf? n.val = some k.val) : (object l h).slots.get n = ok (some k) := by
  obtain ⟨r,run,at_⟩ := PeSlots.get_runs (object l h).slots n (good l h).counted (good l h).whole
  rw [three,is] at at_
  cases r with
  | none => cases at_
  | some r => rw [run,UScalar.eq_of_val_eq (Option.some.inj at_)]

private theorem found (a b h k) (m : Nat) (j : Std.Usize) (lt : j.val < a.length) (n : Std.U32) (c : (UScalar.cast .Usize n : Std.Usize).val = m) (is : [0,2,64].idxOf? m = some j.val) :
    Writers.find (.from [shared (object a h) (object b k)] (by simp; scalar_tac)) ⟨0#u32,n⟩ = ok ((shared (object a h) (object b k)).stored,j) := by
  subst c
  have at_ : (shared (object a h) (object b k)).slots.get (UScalar.cast .Usize n) = ok (some j) := slot a h _ j is
  have zero : (UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by simp)
  have first : (alloc.vec.Vec.from [shared (object a h) (object b k)] (by simp; scalar_tac)).index_usize 0#usize = ok (shared (object a h) (object b k)) := rfl
  have len : (shared (object a h) (object b k)).stored.len = ok ((object a h).stored.slice.len,(shared (object a h) (object b k)).stored) := rfl
  have fits : j.val < (object a h).stored.slice.val.length := by rw [show (object a h).stored.slice.val = a from Slice.from_val a h]; exact lt
  unfold Writers.find
  simp [bald_pe_write_types.InputSectionRef.impl.object,bald_pe_write_types.InputSectionRef.impl.section,bald_pe_write_types.ObjectId.index,bald_pe_write_types.InputSectionId.index,zero,first,at_,
    core.option.Option.expect,len,massert,fits]

private theorem read_ (p q : Placements) (c) (j : Std.Usize) (x : Placement) (is : p.stored.val[j.val]? = some x) : bald_parallel_write.SharedMut.read c (shared p q).stored j = ok x := by
  unfold bald_parallel_write.SharedMut.read
  rw [show (shared p q).stored.1.val[j.val]? = some x from is]

private theorem write_ (p q : Placements) (j : Std.Usize) (x : Placement) (is : q.stored.val[j.val]? = some x) : bald_parallel_write.SharedMut.write (shared p q).stored j x = ok () := by
  unfold bald_parallel_write.SharedMut.write
  simp [shared,is]

private theorem place_ {w : Writers} {i s j x o f} (find : w.find i = ok (s,j)) (read : bald_parallel_write.SharedMut.read Placement.Insts.CoreMarkerCopy s j = ok x)
    (write : bald_parallel_write.SharedMut.write s j {x with out := o, off := f} = ok ()) : w.place i o f = ok () := by
  unfold Writers.place
  simp [find,read,write]

private theorem written_ {w : Writers} {i s j x} (find : w.find i = ok (s,j)) (write : bald_parallel_write.SharedMut.write s j x = ok ()) : w.write i x = ok () := by
  unfold Writers.write
  simp [find,write]

private theorem numbered (n : Std.U32) (m : Nat) (is : (UScalar.cast .Usize n : Std.Usize).val = m) : number ⟨0#u32,n⟩ = (0,m) := by
  unfold number
  simp only [is]
  simp

private theorem in_slot {n j : Nat} (h : [0,2,64].idxOf? n = some j) : [0,2,64][j]? = some n := by
  obtain ⟨lt,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  rw [List.getElem?_eq_getElem lt]
  simpa using is

/-- Section `n`, in slot `j`, stays if the slot does. -/
private theorem others (a b h k) (o n : Nat) (same : o = 0 → ∀ j, [0,2,64].idxOf? n = some j → a[j]? = b[j]?) : spot [object b k] (o,n) = spot [object a h] (o,n) := by
  cases o with
  | succ o => rfl
  | zero =>
    change place (object b k) n = place (object a h) n
    unfold place
    rw [three,three]
    cases e : [0,2,64].idxOf? n with
    | none => rfl
    | some j =>
      have := same rfl j e
      simp [object,this]

theorem placed : Placed [before] [placed_] [(⟨0#u32,64#u32⟩,1#u32,0#u64),(⟨0#u32,0#u32⟩,1#u32,32#u64)] := by
  refine ⟨⟨_,sharing _ _ _ _,fun r hr => ?_⟩,fun ⟨o,n⟩ no => others _ _ _ _ o n fun zero j e => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact place_ (found [at_ 1#u32 4#u64,at_ 2#u32 8#u64,at_ 1#u32 20#u64] _ _ _ 64 2#usize (by decide) 64#u32 (by simp) (by decide)) (read_ _ _ _ _ (at_ 1#u32 20#u64) rfl) (write_ _ _ _ _ rfl)
    · cases List.mem_singleton.mp hr
      exact place_ (found [at_ 1#u32 4#u64,at_ 2#u32 8#u64,at_ 1#u32 20#u64] _ _ _ 0 0#usize (by decide) 0#u32 (by simp) (by decide)) (read_ _ _ _ _ (at_ 1#u32 4#u64) rfl) (write_ _ _ _ _ rfl)
  · subst zero
    have a := no _ (.head _)
    have b := no _ (.tail _ (.head _))
    simp [number] at a b
    match j with
    | 0 => cases in_slot e; simp at a b
    | 1 => rfl
    | 2 => cases in_slot e; simp at a b
    | j+3 => rfl

theorem copied : Copied [placed_] [copied_] [(⟨0#u32,2#u32⟩,at_ 1#u32 32#u64)] := by
  refine ⟨⟨_,sharing _ _ _ _,fun r hr => ?_⟩,fun ⟨o,n⟩ no => others _ _ _ _ o n fun zero j e => ?_⟩
  · cases List.mem_singleton.mp hr
    exact written_ (found [at_ 1#u32 32#u64,at_ 2#u32 8#u64,at_ 1#u32 0#u64] _ _ _ 2 1#usize (by decide) 2#u32 (by simp) (by decide)) (write_ _ _ _ _ rfl)
  · subst zero
    have a := no _ (.head _)
    simp [number] at a
    match j with
    | 0 => rfl
    | 1 => cases in_slot e; simp at a
    | 2 => rfl
    | j+3 => rfl

/-- Section 64 is at the start of output section 1, and section 2 is where section 0 is. -/
theorem ends : spot [placed_] (0,64) = some (1,0) ∧ spot [copied_] (0,2) = some (1,32) := by
  have a := numbered 64#u32 64 (by simp)
  have b := numbered 2#u32 2 (by simp)
  have there : spot [before] (0,64) = some (1,20) := by
    change place before 64 = _
    unfold place before
    rw [three]
    simp [object,at_,List.idxOf?,List.findIdx?,List.findIdx?.go,PeMoves.Kept]
  have one := placed.each (.head _) (by simp only [a,there]; rfl)
  have two := copied.each (.head _) (by simp [PeMoves.Kept,at_])
  simp only [a] at one
  simp only [b] at two
  exact ⟨one,two⟩

#print axioms merged
#print axioms sent
#print axioms spread_
#print axioms shifted_but
#print axioms relocated
#print axioms ends
end MoveExample
