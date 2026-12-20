import DynAlloc

open Relr.Dynamic.Alloc

private def row : IO (List Nat) := do
  let line ← (← IO.getStdin).getLine
  let some ns := (line.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError "bad allocation row")
  return ns

def main (args : List String) : IO Unit := do
  let mut rounded := 0
  let mut epoch := 0
  for align in [8,16,32,64,256,4096,65536] do
    epoch := epoch + 1
    let mut heap : Heap := []
    for _ in [:4] do
      let [tp,id,g,a,n,raw,value] ← row | throw (IO.userError "bad native observation")
      let k := (tp,id,g)
      let some (c::cs) := alloc heap k a n raw | throw (IO.userError "invalid TLS allocation")
      unless align == a && g == epoch && n == 8216 && id != 0 && tp != 0 && value == c.value do
        throw (IO.userError "wrong TLS pointer or metadata")
      heap := c::cs
      if (alloc heap (tp+1,id,g) a n raw).isSome || (alloc heap k a n (raw+2^20)).isSome then
        throw (IO.userError "accepted overlapping allocation or duplicate owner")
      if raw != value then
        rounded := rounded + 1
        if (release heap k value).isSome then throw (IO.userError "released interior pointer")
    for c in heap.reverse do
      let some xs := release heap c.owner c.raw | throw (IO.userError "release failed")
      heap := xs
      if (release heap c.owner c.raw).isSome then throw (IO.userError "double release")
    unless heap.isEmpty do throw (IO.userError "stale allocation")
  unless rounded > 0 do throw (IO.userError "no alignment adjustment observed")
  IO.println s!"Matched 28 glibc DTV allocations, including {rounded} adjusted addresses"
  if args == ["source"] then
    for _ in [:288] do
      let [a,n,p,amount,v,r] ← row | throw (IO.userError "bad reference row")
      let c := entry (1,1,1) a n p
      unless (request a n).getD 0 == amount && (c.map Chunk.raw).getD 0 == r &&
        (c.map Chunk.value).getD 0 == v do
        throw (IO.userError s!"glibc allocation disagreement at {a} {n} {p}")
    IO.println "Matched glibc allocate_dtv_entry on 288 inputs including null and overflow"
  unless (← (← IO.getStdin).getLine).isEmpty do throw (IO.userError "trailing observation")
