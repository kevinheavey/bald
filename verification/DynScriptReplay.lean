import IndexedList
import DynScriptClaims
open Relr Relr.Dynamic Relr.Dynamic.Script

private def env (lld body : Bool) : Env :=
  { lld := lld, dot := 0x4068, headers := 456
    body := if body then some ".data" else none
    sections := [(".data",⟨0x4000,0x4000,128,1⟩),(".text",⟨0x2000,0x2000,255,1⟩)]
    symbols := [("foo",0x4017,some ".data"),("bar",0x2033,some ".text"),("constant",14,none)] }

private def expressions (dir : String) : IO Nat := do
  let lines := (← IO.FS.readFile (dir ++ "/expressions")).trimAscii.toString.splitOn "\n"
  for line in lines do
    let lld::body::number::kind::ts := line.splitOn " " | throw (IO.userError line)
    let src := String.intercalate " " ts
    let actual := compute (env (lld == "1") (body == "1")) src
    let expected := if kind == "err" then none else
      some (number.toNat?.getD 0,if kind == "-" then none else some kind)
    unless actual == expected do throw <| IO.userError s!"{line}: {repr actual}"
  return lines.length


private def edit (b : ByteArray) (i : Nat) := b.set! i (b.get! i ^^^ 1)

private def test (dir line : String) : IO (Nat × Nat × Nat) := do
  let [out,mode,obj,script,gc] := line.splitOn " " | throw (IO.userError "syntax")
  let lld := mode == "ld.lld"
  let b ← IO.FS.readBinFile (dir ++ "/" ++ out)
  let src ← IO.FS.readFile (dir ++ "/" ++ script)
  let objs := [← IO.FS.readBinFile (dir ++ "/" ++ obj)]
  let policy := Gc.Policy.mk lld false (["_start","_init","_fini"].map Flow.Input.string) true
  let paths : Origins := #[some {path := obj}]
  let run := fun os src b => if gc == "1" then gcVerify policy os src b paths else verify lld os src b paths
  let some (s,u,table) := run objs src b | do
    let some p := (if gc == "1" then gcPlan policy objs src paths else plan lld objs src paths) | throw (IO.userError s!"planning failed {line}")
    let u ← IO.ofExcept (Gc.readUnit b 0 false)
    let table ← IO.ofExcept (Flow.Input.find u.headers ".symtab" 2)
    for (r,x) in p.rows.zip (allocated u) do
      unless rowAt b r x do IO.println s!"{r.name} expected {r.v} {repr r.data}, got {x.addr} {repr x.name} {repr (Store.read (Elf.bytes b) x.off x.size)}"
    for sym in p.env.symbols do
      unless symbolAt u table sym do IO.println s!"disagrees {repr sym}"
    throw (IO.userError s!"mismatched {line}")
  let hd := Elf.number b 40 8
  let mut edits := []
  for x in allocated u do
    edits := (hd+x.idx*64+16)::(hd+x.idx*64+32)::(hd+x.idx*64+48)::edits
    if x.kind == 1 then edits := x.off::edits
  for sym in s.env.symbols do
    let some (i,_) := u.symbols.indexed.find? (fun x => x.2.name == Flow.Input.string sym.1 && x.2.bind == 1)
      | throw (IO.userError "missing assignment")
    edits := (table.off+i*24+6)::(table.off+i*24+8)::edits
  for off in edits do
    if let .ok v := Gc.readUnit (edit b off) 0 false then
      if acceptsImage s v table then throw (IO.userError s!"accepted change at {off}")
  for changed in [src.replace "end > start" "end < start",src.replace " + 11;" " + 12;",src.replace "ABSOLUTE(end)" "end",
      src.replace "BYTE(0xcd)" "BYTE(0xcc)",src.replace "ABSOLUTE(end)" "ABSOLUTE(end"] do
    if (run objs changed b).isSome then throw (IO.userError "accepted changed script")
  let sub := src.contains "SUBALIGN(8)"
  if sub then
    for changed in [src.replace "SUBALIGN(8)" "SUBALIGN(4)",
        src.replace "=0x00123456" "=0x11223344",src.replace "FILL(0x00ab0012)" "FILL(0xffab0012)"] do
      if changed == src then throw (IO.userError s!"inactive fill or alignment mutation {line}")
      if (run objs changed b).isSome then throw (IO.userError "accepted wrong fill or input alignment")
  let named := src.contains "KEEP(in"
  if named then
    if (scriptFor #[] objs.length src).isSome ||
       (run objs (src.replace "KEEP(in" "KEEP(out") b).isSome then
      throw (IO.userError "accepted missing or changed file qualifier")
  let banked := src.contains "MEMORY"
  if banked then
    for changed in [src.replace "16K" "1",src.replace ">ROM" ">UNKNOWN",src.replace "12K" "4K"] do
      if changed == src then throw (IO.userError s!"inactive memory mutation {line}")
      if (run objs changed b).isSome then throw (IO.userError "accepted invalid memory region")
  if gc == "1" then
    if (run objs (src.replace "KEEP(*(.data))" "*(.data)") b).isSome then
      throw (IO.userError "accepted removed KEEP")
    if (verify lld objs src b paths).isSome then throw (IO.userError "expected a collected section")
    let [o] := objs | throw (IO.userError "object count")
    let input ← IO.ofExcept (Gc.readUnit o 0 true)
    let dead ← IO.ofExcept (Flow.Input.find input.headers ".dead" 1)
    unless (run [edit o dead.off] src b).isSome do throw (IO.userError "used dead section")
  return (s.rows.length,s.env.symbols.length,edits.length + (if sub then 3 else 0) + (if named then 2 else 0) + (if banked then 3 else 0) + if gc == "1" then 7 else 5)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "directory")
  let count ← expressions dir
  let lines := (← IO.FS.readFile (dir ++ "/manifest")).trimAscii.toString.splitOn "\n"
  unless count == 2824 && lines.length == 48 do throw (IO.userError "incomplete matrix")
  let mut rows := 0
  let mut syms := 0
  let mut controls := 0
  for line in lines do
    let (r,s,c) ← test dir line
    rows := rows+r
    syms := syms+s
    controls := controls+c
  IO.println s!"Script text: {count} Rust evaluations, {lines.length} links, {rows} sections, {syms} symbols and {controls} rejections"
