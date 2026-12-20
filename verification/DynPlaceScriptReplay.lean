import IndexedList
import DynPlaceScript
import DynPlaceImage
import DynFlowInput

open Relr Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Place.Script Elf

private def aliases := [".text",".rodata",".data",".bss"]

private def plan (b : ByteArray) (lld : Bool) (k : Nat) : Except String Program := do
  let ss ← Flow.Input.sections b true
  let [text,ro,rw,zero] ← aliases.mapM (fun name => do
    let s ← Flow.Input.find ss name (if name == ".bss" then 8 else 1)
    let ptr := number b 40 8 + 64*s.idx
    return Place.Input.mk s.size (number b (ptr+48) 8) (number b (ptr+8) 8) (s.kind == 8) false false)
    | throw "missing sections"
  let add := Expr.binary 0
  let mul := Expr.binary 2
  let page := fun e => Expr.align e (.num 4096)
  let v := page (add (add (.num 0x400000) .headers)
    (.cond (.binary 15 (.size 1) (.num 15)) (.num 4100) (.num 1)))
  let l := add (.num 0x800000) (mul (.num (k+1)) (.num 4096))
  let cv := page (add (add .dot (.binary 4 (.size 0) (.num 47)))
    (mul (.alignOf 0) (.num (k*128+4))))
  let dv := page (add (add (.addr 1) (.size 1)) (.maximum (.num 17) (.num (k*3000))))
  return ⟨4096,lld,64+3*56,[⟨v,l,5,[text]⟩,
    ⟨cv,add (.load 0) (.num 0x3000),4,[ro]⟩,
    ⟨dv,add (.load 1) (.num 0x10000),6,[rw,zero]⟩]⟩

private def compareLayout (b : ByteArray) (p : Program) (r : Result) :
    Except String (List Nat) := do
  let u := number b
  need (u 32 8 == 64 && u 54 2 == 56 && u 56 2 == 3 && p.headers == 232) "wrong header geometry"
  let mut edits := []
  for (i,l) in r.image.indexed do
    let off := 64 + i*56
    need (Store.read (bytes b) off 56 == loadBytes l p.page)
      s!"bad LOAD {i}, expected {repr l}"
    edits := ([0,4,8,16,24,32,40,48].map (off + ·)) ++ edits
  let ss ← Flow.Input.sections b false
  let alloc := ss.filter fun s => (u (u 40 8 + 64*s.idx + 8) 8).testBit 1
  need (alloc.map Flow.Input.Section.name == aliases.map Flow.Input.string) "wrong script order"
  let sections := r.groups.flatMap Group.sections
  let rows := r.image.flatMap Load.rows
  need (rows.length == alloc.length && sections.length == rows.length) "wrong output count"
  for (s,(x,row)) in alloc.zip (sections.zip rows) do
    let off := u 40 8 + 64*s.idx
    need (s.addr == row.v && s.off == row.f && s.size == x.size && u (off+48) 8 == x.align &&
      s.kind == (if x.nobits then 8 else 1)) "wrong scripted section"
    edits := [off+4,off+16,off+24,off+32] ++ edits
  return edits

private def ensure (x : Bool) (m : String) : IO Unit :=
  unless x do throw (IO.userError m)

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected test directory")
  let lines := (← IO.FS.readFile (dir ++ "/operators")).trimAscii.toString.splitOn "\n"
  ensure (lines.length == 200) "missing arithmetic probes"
  for line in lines do
    let mode::a::b::v::legal::outputs := line.splitOn " " | throw (IO.userError line)
    let lld := mode == "1"
    let some x := a.toNat? | throw (IO.userError line)
    let some y := b.toNat? | throw (IO.userError line)
    ensure (v.toNat? == some (Script.Mir.align x y) &&
      (legal == "1") == Script.Mir.legal lld y && outputs.length == 18) line
    for (i,s) in outputs.indexed do
      let expected := Script.Mir.binary lld x y i
      ensure (s == ((expected.map toString).getD "err")) s!"bad operator {i}: {line}"
  let mut changes := 0
  let mut retries := 0
  let mut images := 0
  for i in [:8] do
    let input ← IO.FS.readBinFile s!"{dir}/{i}.o"
    for k in [:3] do
      for mode in ["ld.bfd","ld.lld"] do
        let path := s!"{dir}/{mode}-{i}-{k}"
        let p ← IO.ofExcept (plan input (mode == "ld.lld") k)
        let some r := settle p Script.Mir.passes [] | throw (IO.userError s!"no convergence {path}")
        ensure (pass p r.values == some r && (settle p 1 []).isNone) "unstable pass"
        let b ← IO.FS.readBinFile path
        let .ok edits := compareLayout b p r
          | throw (IO.userError s!"{path} {repr (compareLayout b p r)}")
        if i > 0 then
          let some first := pass p [] | throw (IO.userError path)
          ensure ((settle p 2 []).isNone && (compareLayout b p first).toOption.isNone)
            "accepted stale forward SIZEOF"
          retries := retries+1
        for pos in edits do
          let bad := b.set! pos (b.get! pos ^^^ 1)
          ensure ((compareLayout bad p r).toOption.isNone) "accepted altered output"
          changes := changes+1
        images := images+1
  IO.println s!"Script: 3600 binary operations, 200 alignments, {images} links, {retries} stale passes and {changes} edits rejected"
