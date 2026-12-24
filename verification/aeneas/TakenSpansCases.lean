import ElfReplaceSpans

/-! One or two taken ranges and a question. -/
open Aeneas Aeneas.Std Result bald_elf_replace_spans
namespace TakenSpansCases

private def fresh : Taken := ⟨alloc.vec.Vec.new _,⟨[],false⟩,0#u64,⟨[],false⟩⟩

private def taken : List (Std.U64 × Std.U64) → Result Taken := fun l => l.foldlM Taken.push fresh

/-- The second range ends where the first starts, so they share one address. -/
def TakenJoin : List (Nat × Nat) :=
  match (taken [(4#u64,5#u64),(0#u64,5#u64)]).match with
  | .ok t => t.spans.entries.map fun e => (e.1.val,e.2.val)
  | _ => []

private def asks (l : List (Std.U64 × Std.U64)) (start size : Std.U64) : Option Bool :=
  match (do Taken.meets (← taken l) start size).match with
  | .ok b => some b
  | _ => none

/-- An empty range where the question ends, and a range above a later one. -/
def TakenPoint := asks [(8#u64,0#u64)] 5#u64 3#u64
def TakenTop := asks [(10#u64,5#u64),(0#u64,5#u64)] 12#u64 1#u64

/-- Two ranges of the same one byte. -/
def OverlapEnd : Option Bool :=
  match (ranges_overlap (5#u64,1#u64) (5#u64,1#u64)).match with
  | .ok b => some b
  | _ => none

private def takes : Nat → Result FreeRooms → List (Option Nat)
  | 0, _ => []
  | k+1, f => match (do FreeRooms.take (← f) 32#u64 ⟨⟨16#u64,by decide⟩⟩).match with
    | .ok (o,f) => o.map (·.val) :: takes k (ok f)
    | _ => []

/-- Two sections of 32 bytes share a place of 64. -/
def OwnTail := takes 2 (FreeRooms.give ⟨⟨[],false⟩,none⟩ ⟨64#u64,0#u64⟩)

/-- Where a section of 8 bytes goes at an alignment of 16, if its object had 32 bytes from 0x108. Then whether that place counts
as used. -/
private def settles : Option (Nat × Bool) :=
  match (do
    let rooms ← FreeRooms.give ⟨⟨[],false⟩,none⟩ ⟨32#u64,264#u64⟩
    let (r,_,_,used) ← Own.settle (alloc.vec.Vec.from [rooms] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) (8#u64,16#u64)
      ⟨4096#u64,8192#u64⟩ fresh
    ok (r,← used.meets 272#u64 8#u64)).match with
  | .ok (.Ok p,b) => some (p.val,b)
  | _ => none

def SettleAligned := settles.map (·.1)
def SettleUsed := settles.map (·.2)

end TakenSpansCases
