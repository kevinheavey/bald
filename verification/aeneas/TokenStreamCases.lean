import JobserverTokens

/-! Three tokens with one returned early and one read late, and a pipe that blocks once. -/
open Aeneas Aeneas.Std Result bald_jobserver_tokens
namespace TokenStreamCases

/-- The early batch, the rest and the peak. -/
def cancelled (idle : Std.Usize) : List Nat × List Nat × Nat :=
  match (do
    let s ← State.record ⟨alloc.vec.Vec.new _,0#usize,false⟩ 1#u8
    let s ← State.record s 2#u8
    let s ← State.record s 4#u8
    let (batch,s) ← State.detach s idle
    let s ← State.record { s with stopped := true } 6#u8
    let (rest,s) ← State.drain s
    ok (batch,rest,s.peak)).match with
  | .ok (batch,rest,peak) => (batch.val.map (·.val),rest.val.map (·.val),peak.val)
  | _ => ([],[],0)

def TokenLate := cancelled 1#usize
def TokenIdle := cancelled 1#usize
def TokenByte := cancelled 1#usize
def TokenPeak := cancelled 2#usize

def pipe : core.ops.function.FnMut (Bool × List Nat) Std.U8 (core.result.Result Unit core.io.error.ErrorKind) where
  FnOnceInst := ⟨fun _ _ => ok (.Ok ())⟩
  call_mut p b := if p.1 then ok (.Err .WouldBlock,(false,p.2)) else ok (.Ok (),(false,p.2 ++ [b.val]))

def waits : core.ops.function.FnMut Nat Unit Unit where
  FnOnceInst := ⟨fun _ _ => ok ()⟩
  call_mut n _ := ok ((),n + 1)

/-- The bytes that went out and the number of waits. -/
def TokenRetry : List Nat × Nat :=
  match (send_tokens pipe waits (.from [5#u8,6#u8] (by simp; scalar_tac)) (true,[]) 0).match with
  | .ok (p,n) => (p.2,n)
  | _ => ([],0)

end TokenStreamCases
