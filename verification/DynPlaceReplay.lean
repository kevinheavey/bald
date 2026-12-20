import IndexedList
import DynPlaceImage
import DynFlowInput

open Relr Relr.Dynamic Relr.Dynamic.Place Elf

private def bit (b : Bool) : Nat := if b then 1 else 0

private def probe (bits k : Nat) : List Nat :=
  let flag := bits.testBit
  let v := if flag 0 then 8192 else 8203
  let f := if flag 1 then 4072 else 4129
  let stop := if flag 3 then v else if flag 4 then 6200 else 0
  let s : State := ⟨v,f,if flag 2 then some 6144 else none,stop,flag 4,flag 5,
      if flag 6 then some 8991 else none⟩
  let c : Config := ⟨4096,4096,0,k == 1 || k == 2⟩
  let flags := bit (flag 7) + 2 + 1024 * bit (flag 8)
  let a := if k == 0 then 1 else if k == 1 then 128 else if k == 2 then 4096
    else if flag 0 then 3 else 8
  let size := if k == 0 && !flag 5 then 0 else if k == 3 then bound-8193 else 73
  let x : Place.Input := ⟨size,a,flags,flag 9,flag 10,flag 11⟩
  match walk c s [x] with
  | some ([r],t) => [1,r.v,r.f,r.lma,t.v,t.f,t.first.getD 0,t.stop,bit t.prev,bit t.wrote,t.tls.getD 0]
  | _ => [0]

private def plans (b : ByteArray) (lld relro : Bool) (policy : Nat) :
    Except String (List Load × List (NameBytes × Place.Input) × Nat) := do
  let ss ← Flow.Input.sections b true
  let read := fun n k => do
    let t ← Flow.Input.find ss n k
    let p := number b 40 8 + 64*t.idx
    return Place.Input.mk t.size (number b (p+48) 8) (number b (p+8) 8) (k == 8)
      (relro && n == ".tdata") false
  let text ← read ".text" 1
  let ro ← read ".rodata" 1
  let tls ← read ".tdata" 1
  let tbss ← read ".tbss" 8
  let data ← read ".data" 1
  let bss ← read ".bss" 8
  let original := tls
  let tls := if lld && policy == 3 then tls else {tls with align := max tls.align tbss.align}
  let got : Place.Input := ⟨24,8,3,false,false,false⟩
  let rw := if !lld then [tls,tbss,data,bss] else if policy == 3 then [tls,tbss,data,got,bss]
    else [tls,tbss,got,data,bss]
  let q := if lld then 0x200000 else 0x400000
  let sharedPage := policy == 1
  let count := if policy == 3 then 3 else
    (if lld then (if sharedPage then 6 else 7) else (if sharedPage then 3 else 5)) + bit relro
  let head := 64 + count * 56
  let groups : List Group := if policy == 3 then
      [⟨.declared 0x404000 0x800000,5,[text,ro]⟩,⟨.declared 0x411000 0x901000,6,rw⟩]
    else if sharedPage then
      if lld then [⟨.headers head,4,[ro]⟩,⟨.after false 1,5,[text]⟩,⟨.after false 1,6,rw⟩]
      else [⟨.headers head,5,[text,ro]⟩,⟨.after false tls.align,6,rw⟩]
    else [⟨.headers head,4,[]⟩,⟨.after true 1,5,[text]⟩,⟨.after true 1,4,[ro]⟩,⟨.after true 1,6,rw⟩]
  let names := (if sharedPage && lld then [".rodata",".text"] else [".text",".rodata"]) ++
    [".tdata",".tbss"] ++ (if !lld then [".data",".bss"] else if policy == 3 then
      [".data",".got.plt",".bss"] else [".got.plt",".data",".bss"])
  let cur : Cursor := if policy == 3 then ⟨0,head⟩ else ⟨q,0⟩
  let some ls := loads 4096 cur groups | throw "plan rejected"
  let ls := if policy == 2 then physical 4096 0x500000 ls else ls
  let fields := (names.map Flow.Input.string).zip (groups.flatMap Group.sections)
  let exported := fields.map fun (n,s) => (n,if lld && n == Flow.Input.string ".tdata" then original else s)
  return (ls,exported,count)

private def matchesPlan (b : ByteArray) (ls : List Load) (xs : List (NameBytes × Place.Input))
    (count : Nat) (lld : Bool) : Except String (List Nat) := do
  let ss ← Flow.Input.sections b false
  let u := number b
  need (u 32 8 == 64 && u 54 2 == 56 && u 56 2 == count) "wrong phdr table"
  let ph := ((List.range count).map fun i => 64+i*56).filter fun p => u p 4 == 1
  need (ph.length == ls.length) "wrong LOAD count"
  let mut edits := []
  for (p,l) in ph.zip ls do
    need (Store.read (Elf.bytes b) p 56 == loadBytes l 4096) "LOAD header differs"
    let got := [u (p+4) 4] ++ ([8,16,24,32,40,48].map fun k => u (p+k) 8)
    let want := [l.flags,l.f,l.v,l.p,l.bytes,l.mem,4096]
    need (got == want) s!"LOAD {got} expected {want}"
    edits := [p+8,p+16,p+24,p+32,p+40] ++ edits
  let rows := ls.flatMap Load.rows
  let tls := ((xs.map Prod.snd).zip rows).map view
  let some h := TlsLayout.Mir.layout lld tls | throw "missing TLS"
  let [header] := ((List.range count).map fun i => 64+i*56).filter fun p => u p 4 == 7
    | throw "wrong TLS count"
  need (Store.read (Elf.bytes b) header 56 == TlsLayout.Mir.programHeader h) "PT_TLS mismatch"
  edits := ([0,4,8,16,24,32,40,48].map (header + ·)) ++ edits
  let tp := TlsLayout.Mir.threadPointer h
  let allocated := ss.filter fun s => (u (u 40 8+64*s.idx+8) 8).testBit 1
  need (rows.length == xs.length && allocated.length == rows.length) "wrong section count"
  for ((name,x),r) in xs.zip rows do
    let [z] := allocated.filter (fun sec => sec.name == name) | throw "section missing"
    let p := u 40 8+64*z.idx
    let want := [r.v,r.f,x.size,x.align,x.flags,if x.nobits then 8 else 1]
    let got := [z.addr,z.off,z.size,u (p+48) 8,u (p+8) 8,z.kind]
    need (got == want) s!"section {name} {got} expected {want}"
    edits := [p+16,p+24,p+32,p+48] ++ edits
    if name == Flow.Input.string ".text" then
      let base := TlsLayout.Mir.dtpBase lld false true tp h.vaddr
      need (u r.f 4 == TlsLayout.Mir.dtpOff h.vaddr 1 base % 2^32) "wrong DTPOFF"
      edits := r.f::edits
    if name == Flow.Input.string ".data" then
      need (u r.f 4 == TlsLayout.Mir.tpOff h.vaddr (bound-1) tp % 2^32) "wrong TPOFF"
      edits := r.f::edits
  return edits

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing fixture directory")
  let lines := (← IO.FS.readFile (dir ++ "/probe")).trimAscii.toString.splitOn "\n"
  if lines.length != 16384 then throw (IO.userError "missing cases")
  for (i,line) in lines.indexed do
    let some (bits::k::result) := (line.splitOn " ").mapM String.toNat?
      | throw (IO.userError "bad result line")
    if bits*4+k != i || k ≥ 4 || result != probe bits k then
      throw (IO.userError s!"place mismatch {bits} {k}: {result} expected {probe bits k}")
  let mut n := 0
  let mut m := 0
  for i in [:4] do
    let b ← IO.FS.readBinFile s!"{dir}/{i}.o"
    for mode in ["ld.bfd","ld.lld"] do
      for policy in [:4] do
        for relro in [false,true] do
          if relro && policy ≥ 2 then continue
          let path := s!"{dir}/{mode}-{i}-{policy}-{bit relro}"
          let (ls,xs,count) ← IO.ofExcept (plans b (mode == "ld.lld") relro policy)
          let image ← IO.FS.readBinFile path
          let .ok edits := matchesPlan image ls xs count (mode == "ld.lld")
            | throw (IO.userError s!"{path} {repr (matchesPlan image ls xs count (mode == "ld.lld"))}")
          for p in edits do
            let bad := image.set! p (image.get! p ^^^ 1)
            if let .ok _ := matchesPlan bad ls xs count (mode == "ld.lld") then throw (IO.userError "accepted edit")
            m := m+1
          n := n+1
  IO.println s!"Matched {lines.length} Rust placements and {n} complete LOAD plans, rejected {m} field edits"
