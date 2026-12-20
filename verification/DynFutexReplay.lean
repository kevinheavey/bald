import DynFutex

open Relr.Dynamic.Futex

def main : IO Unit := do
  let input ← IO.getStdin
  let mut blocked := 0
  for i in [:64] do
    let some [mode,old,woken,retries,sleeps,misses,final] :=
      ((← input.getLine).trimAscii.toString.splitOn " ").mapM String.toNat?
        | throw (IO.userError "bad GSCOPE trace")
    unless mode == i%4 && old == (if mode == 0 then 1 else 2) && final == 0 &&
      retries == (if mode == 3 then 3 else 0) && woken == sleeps &&
      sleeps+misses == (if mode == 0 then 0 else 1) && (mode != 1 || misses == 1) do
        throw (IO.userError "bad futex counters")
    let again : List Action := (List.replicate retries [.wait,.spurious,.check]).flatten
    let xs : List Action := if mode == 0 then [.exchange,.mark] else
      [.mark] ++ again ++ (if woken == 1 then [.wait,.exchange,.wake,.check]
        else [.exchange,.wake,.wait,.check])
    unless run start xs == some ⟨.unused,false,.done⟩ do throw (IO.userError "bad waiter schedule")
    blocked := blocked + sleeps
  unless blocked > 0 && (← input.getLine).isEmpty do throw (IO.userError "missing futex coverage")
  IO.println s!"Matched 64 glibc GSCOPE schedules, {blocked} kernel wakeups and {48-blocked} EAGAIN returns"
