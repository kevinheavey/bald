import IncrementalElfApplyOffset
import IncrementalElfMoveExample

/-! Reuse the moved data owner's geometry. Supply a segment and the
producer inputs instead of Sample.calls or Sample.matched. -/
open Aeneas Aeneas.Std Result bald_elf_replace_placed
namespace IncrementalElf.Apply.Example
set_option maxRecDepth 4096
open Moving (Queue empty noRooms noSegments ordered file)
open Moving.Sample (image gone fresh stays layout stamp copy moves free)

def segment : Segment := ⟨true,0#u64,0x400000#u64,7#u64⟩
def err (_ : Std.U64) := "unmapped"
def lookup (mode : Bool) := resolver mode [segment] err
def oldRow : Freed := (0x400001#u64,2#u64,false)
def data : Plain := ⟨0x400004#u64,some copy,none,false,none⟩
def kind : Kind := fun _ _ => some 3
def batch (mode : Bool) := run (lookup mode) () Mir.body .x86 kind [oldRow] [data]

theorem applied_plan : Moving.Plan (layout fresh) [gone] [fresh] (Mir.trap .x86)
    (fun a n => Mir.clears (kind a n)) image.length :=
  ⟨Moving.Sample.plan.abandoned,by decide,Moving.Sample.plan.padding,
    Moving.Sample.plan.live,Moving.Sample.plan.plain⟩

theorem oldInput (mode : Bool) : Abandons (lookup mode) () [] oldRow gone := by
  refine ⟨rfl,rfl,rfl,?_⟩
  have h := direct (rooms := []) (checked := mode) (err := err) (segments := [segment]) (s := segment) (a := 0x400001#u64) (by simp) rfl (by decide)
  rw [show segment.offset.val + ((0x400001#u64).val - segment.vaddr.val) = 1 by decide] at h
  exact h

theorem newInput (mode : Bool) : Copies (lookup mode) () [] data fresh := by
  refine ⟨rfl,?_,?_⟩
  · have h := direct (rooms := []) (checked := mode) (err := err) (segments := [segment]) (s := segment) (a := 0x400004#u64) (by simp) rfl (by decide)
    rw [show segment.offset.val + ((0x400004#u64).val - segment.vaddr.val) = 4 by decide] at h
    exact h
  · intro b h
    change some copy = some b at h
    cases h
    rfl

theorem succeeds (mode : Bool) : ∃ q, batch mode noRooms empty = ok (.Ok q) := by
  obtain ⟨k,hk,_⟩ := mapped (segments := [segment]) (s := segment) (a := 0x400001#u64)
    (checked := mode) (err := err) rfl (by decide)
  obtain ⟨l,hl,_⟩ := mapped (segments := [segment]) (s := segment) (a := 0x400004#u64)
    (checked := mode) (err := err) rfl (by decide)
  have space : 2 ≤ Std.Usize.max := by scalar_tac

  let zeros := repeated 2 0
  obtain ⟨q,hq,len⟩ := Moving.enqueue empty _ zeros (by simp [zeros,repeated,space])
    (by simp [empty,alloc.vec.Vec.new]; omega) k hk
  obtain ⟨q',hq',_⟩ := Moving.enqueue q _ copy (by simp [copy])
    (by rw [len]; simp [empty,alloc.vec.Vec.new]; omega) l hl
  obtain ⟨result,nil,finished⟩ := Moving.submit (inst := lookup mode) (ctx := ()) [] (by simp) q'
    (by simp)
  cases nil
  refine ⟨q',?_⟩
  change send (lookup mode) () 0x400001#u64 zeros
    (send (lookup mode) () 0x400004#u64 copy done) noRooms empty = _
  simp [send,lookup,hq,hq']
  change (do let final ← finish noSegments q'; ok (core.result.Result.Ok final)) = _
  simp [finished]

theorem applied_move (mode : Bool) :
    ∃ q, batch mode noRooms empty = ok (.Ok q) ∧
      Writes (layout gone) (layout fresh) (file image)
        (Production.publish 0 (some stamp) (file (ordered image q))) := by
  obtain ⟨q,ran⟩ := succeeds mode
  have h := writes (initial := noRooms) moves free (by simp [ReplacedLink.Follows,stays,Moving.Sample.owner])
    applied_plan (by simp [image]; scalar_tac) (by simp [layout,stamp,image])
    ⟨by simp [noRooms],by simp [noRooms]⟩ rfl (by simp [Separate,noRooms])
    (.cons (oldInput mode) .nil) (.cons (newInput mode) .nil) ran .logical
  exact ⟨q,ran,h.2.2.1⟩

theorem boundary (mode : Bool) (next : Stream) :
    release (lookup mode) () Mir.body .x86 kind (0x400007#u64,2#u64,true) next noRooms empty =
      ok (.Err "unmapped") :=
  missing (segments := [segment]) (a := 0x400007#u64) (err := err) (checked := mode) rfl _ _ _ _ _
    (by decide) (by simp; scalar_tac)

theorem denied (mode : Bool) (next : Stream) :
    release (lookup mode) () Mir.body .x86 (fun _ _ => some 5) oldRow next = next := rfl

theorem tooWide (b : UInt8) : (repeated (Std.Usize.max + 1) b).val = [] := by simp [repeated]

/-- Run with four segment rooms, including a destination in the last
room. finish must emit it after the direct fills. -/
def rooms : Slice Room :=
  let r : Room := ⟨0#u64,0#u64,.new _⟩
  .from [r,r,r,⟨0x400004#u64,4#u64,.from [0#u8,0#u8] (by simp; scalar_tac)⟩] (by simp; scalar_tac)

def replay (mode : Bool) (rows : List Freed) (sections : List Plain) :
    Option (Except String (List (Nat × List Nat))) :=
  match (run (lookup mode) () Mir.body .x86 (fun _ n => if n == 1 then some 5 else some 3)
    rows sections rooms empty).match with
  | .ok (.Ok q) => some (.ok (q.bytes.val.map fun w => (w.1.val,w.2.val.map (·.val))))
  | .ok (.Err e) => some (.error e)
  | _ => none

def test (mode : Bool) : Bool :=
  let code : Freed := (0x400000#u64,1#u64,true)
  let skip : Freed := (0x400003#u64,1#u64,false)
  let miss : Freed := (0x400007#u64,1#u64,true)
  let bad := { data with original := none }
  let invalid := { data with executable := true, checkCode := some "bad code" }
  match replay mode [code,oldRow,skip] [data], replay mode [miss] [bad],
      replay mode [] [bad], replay mode [] [invalid], replay mode [] [{data with address := 0x400005#u64}] with
  | some (.ok ws),some (.error "unmapped"),some (.error "a section is malformed"),
      some (.error "bad code"),some (.error "a section overruns its segment") =>
    ws == [(0,[204]),(1,[0,0]),(4,[17,34])]
  | _,_,_,_,_ => false

#guard test true
#guard test false
#print axioms applied_plan
#print axioms oldInput
#print axioms newInput
#print axioms succeeds
#print axioms applied_move
#print axioms boundary
#print axioms denied
#print axioms tooWide
end IncrementalElf.Apply.Example
