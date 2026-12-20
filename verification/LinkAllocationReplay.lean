import LinkAllocation
open LinkAllocation LinkAllocation.Mir

private def nat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s)
  return n

def main : IO Unit := do
  let input ← IO.getStdin
  let empty : Bucket := ⟨[],none⟩
  let mut lanes := [empty,empty]
  let mut cursor : Cursor := ⟨0,0⟩
  let mut rooms := 0
  let mut appends := 0
  let mut declined := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    match line.trimAscii.toString.splitOn " " with
    | ["reset",x,y] =>
      lanes := [empty,empty]
      cursor := ⟨← nat x,← nat y⟩
    | ["give",k,x,n] =>
      let i ← nat k
      let some lane := lanes[i]? | throw (IO.userError line)
      lanes := lanes.set i (give lane ⟨← nat n,← nat x⟩)
    | ["take",rev,bytes,n,a,addr,pos] =>
      let q : Request := ⟨← nat n,max 1 (← nat a)⟩
      let ordered := if rev == "1" then lanes.reverse else lanes
      let (cut,after) := attempt (bytes == "1") q ordered
      let (found,next) := allocate (bytes == "1") q ordered cursor
      unless (found.map toString).getD "-" == addr && next.next == (← nat pos) &&
          next.stop == cursor.stop do
        throw (IO.userError s!"expected {line.trimAscii.toString}, got {found} and {next.next}")
      lanes := if rev == "1" then after.reverse else after
      cursor := next
      if cut.isSome then rooms := rooms + 1
      else if found.isSome then appends := appends + 1
      else declined := declined + 1
    | _ => throw (IO.userError line)
  unless rooms > 0 && appends > 0 && declined > 0 do throw (IO.userError "missing allocation decisions")
  IO.println s!"Matched {rooms} room hits, {appends} cursor reservations and {declined} refusals."
