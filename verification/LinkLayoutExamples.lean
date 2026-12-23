import LinkLayoutThunk

/-! Executable boundary, stale byte and dependent-closure checks. -/
open LinkLayout Relr.Store

private def fixture (file caller target : Nat) : List Field :=
  [⟨.literal,file,caller,0,0xe8⟩,
   ⟨.plt32,file+1,caller+1,target,-4⟩,
   ⟨.abs64,file+5,caller+5,target,0⟩,
   ⟨.pc32,file+13,caller+13,target,0⟩]

private def check (i : Image) (file caller target : Nat) : IO Unit := do
  let fs := fixture file caller target
  let _::call::_::rel::_ := fs | throw (IO.userError "incomplete fixture")
  unless i.fields == fs && decide (Valid i) && i.bytes file == 0xe8 &&
      destination i call == target && Relr.value (read i.bytes (file+5) 8) == target &&
      loaded i rel == target do
    throw (IO.userError "stale call, pointer, offset or opcode")

private def bounds (k : Kind) (lo hi : Int) : IO Unit := do
  for x in [lo-1, lo, hi, hi+1] do
    let r : Field := ⟨k,0,0,0,x⟩
    let data := fresh r.width [r]
    unless data.isSome == decide (lo ≤ x ∧ x ≤ hi) do
      throw (IO.userError s!"wrong decision {repr k} {x}")
    if let some i := data then
      unless loaded i r == x % modulus do throw (IO.userError "wrong sign extension")

private def checkThunk : IO Unit := do
  -- The pointers name the jump as the calls do, or the body.
  for entry in [300,200] do checkPublic entry
where checkPublic (entry : Nat) : IO Unit := do
  let a : Probe := ⟨0,100,5,105,13,113,entry,300,200,40⟩
  let b : Probe := ⟨17,117,22,122,30,130,entry,300,200,40⟩
  let make := fun p : Probe => [p.call,p.ptr,p.relative] ++ p.extra
  let some img := fresh 45 (make a ++ make b).eraseDups | throw (IO.userError "bad thunk fixture")
  unless Coherent img [a,b] do throw (IO.userError "thunk refused")
  unless follow img a == some (200 : Int) && callAt img b.caller b.pc == some (300 : Int) do
    throw (IO.userError "wrong jump or call")
  for n in [0,1,5,13,17,18,22,30,40,41,44] do
    let bad := {img with bytes := fun k => if k == n then (img.bytes k + 1) % 256 else img.bytes k}
    if Coherent bad [a,b] then throw (IO.userError s!"accepted changed byte {n}")
  -- Every field remains individually correct. Only address equality is broken.
  let c := { b with entry := 500-entry }
  let some split := fresh 45 (make a ++ make c).eraseDups | throw (IO.userError "bad split fixture")
  if Coherent split [a,c] then throw (IO.userError "accepted inconsistent public entries")
  -- One caller may name the body while another names the jump, but no pointer a third place.
  let d := { b with entry := 200, callee := 200, jump := 0 }
  let some both := fresh 45 (make {a with entry := 200} ++ make d) | throw (IO.userError "bad mixed fixture")
  unless Coherent both [{a with entry := 200},d] do throw (IO.userError "mixed calls refused")
  let e := { a with entry := 250 }
  let some lost := fresh 45 (make e) | throw (IO.userError "bad pointer fixture")
  if Coherent lost [e] then throw (IO.userError "accepted a pointer to neither place")

private def checkSpans : IO Unit := do
  let literals := (List.range 32768).reverse.map fun i =>
    Field.mk .literal (i+4) (0x400004+i) 0 (i%256)
  let head : Field := ⟨.abs32,0,0x400000,0,0⟩
  let spans := head :: literals
  unless decide (Allowed 32772 spans) do throw (IO.userError "refused adjacent literals")
  for pos in [0,1,4,32764] do
    let clash := {head with file := pos}
    if decide (Allowed 32772 (literals ++ [clash,head])) then
      throw (IO.userError "missed overlapping field")
  if decide (Allowed 32771 spans) then throw (IO.userError "missing file bound")

def main : IO Unit := do
  checkSpans
  checkThunk
  for k in [Kind.pc32, .plt32, .signed32] do bounds k (-(2^31)) (2^31-1)
  bounds .abs32 0 (2^32-1)
  bounds .abs8 (-128) 255
  bounds .abs16 (-32768) 65535
  bounds .pc8 (-128) 127
  bounds .pc16 (-32768) 32767
  bounds .literal 0 255
  let wrap : Field := ⟨.pc32,0,0,2^64-1,-4⟩
  let wide : Field := ⟨.pc64,4,2^64-1,1,0⟩
  let some edge := fresh 12 [wrap,wide] | throw (IO.userError "wrap refused")
  unless destination edge wrap == (2^64-1 : Int) && loaded edge wide == 1 do
    throw (IO.userError "incorrect wrap")
  let some first := fresh 17 (fixture 0 4096 4097) | throw (IO.userError "cold refused")
  check first 0 4096 4097
  -- Unchanged caller, moved target. Both PC-relative fields and the
  -- absolute pointer must change. Missing adoption leaves stale bytes.
  let moved := fixture 0 4096 9000
  let missed := queue first.bytes (writes (fun f => decide (f.kind = .plt32)) moved)
  if Valid ⟨first.size,moved,missed⟩ then throw (IO.userError "lost dependent")
  unless cost (writes (reuse first) moved) == 16 do throw (IO.userError "wrong closure")
  let some second := repair first 17 moved | throw (IO.userError "growth refused")
  check second 0 4096 9000
  -- Equal translation keeps the displacements, while the pointer changes.
  let shift := fixture 0 4097 9001
  unless cost (writes (reuse second) shift) == 8 do throw (IO.userError "missed reuse")
  let some third := repair second 17 shift | throw (IO.userError "translation refused")
  check third 0 4097 9001
  let stale := { third with bytes := fun n => if n == 0 then 0 else third.bytes n }
  unless cost (writes (reuse stale) shift) == 1 do throw (IO.userError "invalid literal reused")
  let some fourth := repair stale 17 shift | throw (IO.userError "stale refused")
  check fourth 0 4097 9001
  let some fifth := repair fourth 20 (fixture 3 10000 8999) | throw (IO.userError "move refused")
  check fifth 3 10000 8999
  let some last := repair fifth 0 [] | throw (IO.userError "delete refused")
  unless last.size == 0 && (writes (reuse fourth) shift).isEmpty do
    throw (IO.userError "wrong deletion or no-op")
  for bad in [wrap::shift, fixture 0 0 (2^40), fixture 4 0 15] do
    if (repair first 17 bad).isSome || (fresh 17 bad).isSome then
      throw (IO.userError "overlap, overflow or truncation accepted")
  IO.println "Checked x86-64 layout moves, E9 forwarders, stale fields, wraparound, narrowing and refusal."
