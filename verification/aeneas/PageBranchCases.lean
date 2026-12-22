import ArmA8

/-! Branches at the ends of their reach, and pieces of code which end a page. -/
open Aeneas Aeneas.Std Result bald_arm_a8
namespace PageBranchCases

def value {α} (r : Result α) : Option α := match r.match with
  | .ok v => some v
  | _ => none

/-- Encode a branch and read it back. -/
def trip (k : Branch) (at_ target : Std.U64) : Option (Option Nat) := value (do
  let r ← encode k at_ target
  match r with
  | none => ok none
  | some (a,b) =>
    let r ← decode ⟨a.bv ++ b.bv⟩ at_
    ok (some (r.elim 0 fun r => r.2.val)))

/-- A visitor which fails at one offset. -/
def alarm (k : Nat) : core.ops.function.FnMut Unit Std.Usize Unit where
  FnOnceInst := { call_once := fun _ i => if i.val = k then fail .panic else ok () }
  call_mut := fun _ i => if i.val = k then fail .panic else ok ((),())

/-- Whether the scan of some halfwords at 0xffa visits offset 4. -/
def visited (halves : List Nat) (stop : Std.Usize) : Bool :=
  let bytes : List Std.U8 := halves.flatMap fun h => [⟨BitVec.ofNat 8 h⟩,⟨BitVec.ofNat 8 (h / 256)⟩]
  if h : bytes.length ≤ Std.Usize.max then
    (value (scan (alarm 4) (.from bytes h) 4090#u64 (0#usize,stop) false ())).isNone
  else false

def A8Sign := trip .B 40958#u64 4096#u64
def A8Cond := trip (.Bcc 12#u32) 40958#u64 4096#u64
def A8Reach := trip (.Bcc 0#u32) 40958#u64 1089538#u64
def A8Edge := visited [0xe800,0xf800,0xf000,0xb800] 8#usize
def A8Prior := visited [0xf000,0xb800,0xf000,0xb800] 8#usize
def ELF10 := trip .B 40958#u64 4235266#u64
def ELF6 := visited [0xe800,0,0xf000,0xb800] 8#usize
def A8Short := visited [0xe800,0xf800,0xf000,0xb800] 7#usize

end PageBranchCases
