import LinkPartial

open LinkPartial
open System (FilePath)

private def readAt (b : ByteArray) (p : Nat) : Bytes :=
  fun i => b.get! (i-p)

private def audit (action : String) (limit : Nat) (ok matchesStat : Bool)
    (old new request metadata : ByteArray) : Bool := Id.run do
  if old.size < 200 || old.size != new.size || metadata.size != 40 then return false
  let initial := readAt old 0
  let stat := readAt metadata 120
  let observed := readAt new 0
  let mut expected := initial
  match action with
  | "keys" =>
    if request.size != 0 || ok != decide (limit ≥ 120) then return false
    expected := withdraw initial (min 8 (limit-112)) (min 8 (limit-32))
  | "disown" =>
    if request.size != 80 || ok != decide (limit ≥ 200) then return false
    let marker := readAt request 120
    unless (List.range 8).all (fun i => marker (120+i) == 255) &&
        same marker initial 128 32 && same marker zeros 160 40 do return false
    expected := copy initial marker 120 (min 80 (limit-120))
  | "times" | "restored" =>
    -- commit_null succeeds after a successful touch even when the
    -- optional publication of the stamp itself failed.
    let times := action == "times"
    let (p,n) := if times then (128,16) else (120,80)
    if !ok || request.size != n then return false
    let marker := readAt request p
    unless same marker stat p (if times then 16 else 40) do return false
    expected := copy initial marker p (min n (limit-p))
  | _ => return false
  return same expected observed 0 200 &&
    (old.extract 200 old.size).data == (new.extract 200 new.size).data &&
    ordinary observed stat == matchesStat

def main : IO Unit := do
  let stream ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let [path,action,size,status,identity] := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "bad cache record")
    let some n := size.toNat? | throw (IO.userError "bad limit")
    unless ["0","1"].contains status && ["0","1"].contains identity do
      throw (IO.userError "bad status")
    let root := FilePath.mk path
    let before ← IO.FS.readBinFile (root / "before")
    let after ← IO.FS.readBinFile (root / "after")
    let request ← IO.FS.readBinFile (root / "request")
    let metadata ← IO.FS.readBinFile (root / "stat")
    let check := fun s m a => audit action n s m before a request metadata
    let ok := status == "1"
    let matched := identity == "1"
    unless check ok matched after do throw (IO.userError s!"bad write {line}")
    if check (!ok) matched after || check ok (!matched) after then
      throw (IO.userError "accepted altered status")
    for i in [32,112,120,136,after.size-1] do
      if check ok matched (after.set! i (after.get! i ^^^ 1)) then
        throw (IO.userError s!"accepted changed byte {i}")
    count := count + 1
  unless count == 197 do throw (IO.userError s!"expected 197 trials, saw {count}")
  IO.println s!"Checked {count} synchronized cache histories and rejected {7*count} corruptions"
