import DynTlsLayout

/-! Read ELF64 section and program headers directly from Bald's output.
The output-section VMAs, alignments and offsets are the placement inputs.
The program header and applied relocation fields are observations. -/
open Relr Relr.Dynamic Relr.Dynamic.TlsLayout Mir Elf

private def sh (b : ByteArray) (i : Nat) := number b 40 8 + 64*i

private def sectionAt (b : ByteArray) (i : Nat) : Section :=
  let p := sh b i
  let v := number b (p+16) 8
  ⟨number b (p+8) 8,v,v,number b (p+24) 8,number b (p+32) 8,number b (p+48) 8,
    number b (p+4) 4 == 8,true⟩

private def find (b : ByteArray) (name : String) : Option Section := do
  let base := (sectionAt b (number b 62 2)).offset
  let want := name.toUTF8.data.toList.map UInt8.toNat ++ [0]
  let i ← (List.range (number b 60 2)).find? fun j =>
    Store.read (bytes b) (base + number b (sh b j) 4) want.length == want
  return sectionAt b i

private def matchesBytes (b : ByteArray) (sec : Section) (bs : List Nat) :=
  sec.size == bs.length && sec.offset+sec.size ≤ b.size &&
    Store.read (bytes b) sec.offset sec.size == bs

private def verify (b : ByteArray) (lld scriptedFixture noTls : Bool) :
    Except String (List Nat) := do
  need (number b 0 4 == 0x464c457f && number b 4 2 == 0x102 &&
    number b 18 2 == 62 && number b 54 2 == 56 && number b 58 2 == 64) "wrong ELF"
  let xs := (List.range (number b 60 2)).map (sectionAt b)
  let rows := (List.range (number b 56 2)).map fun i => number b 32 8 + i*56
  let tls := rows.filter (fun p => number b p 4 == 7)
  if noTls then
    need (tls.isEmpty && !(xs.any (reserves lld)) && (layout lld xs).isNone) "unexpected TLS"
    return []
  let [pos] := tls | throw "expected one PT_TLS"
  need (xs.any (reserves lld)) "missing header reservation"
  let some h := layout lld xs | throw "empty TLS envelope"
  let selected := xs.filter (chosen lld)
  let some last := xs.reverse.find? (chosen lld) | throw "missing TLS"
  let h := if lld && scriptedFixture then
      let throughLast := (xs.takeWhile (· != last)) ++ [last]
      {h with filesz := scriptSize h.vaddr (h.vaddr+h.memsz) h.offset throughLast}
    else h
  need (Store.read (bytes b) pos 56 == programHeader h) s!"PT_TLS mismatch {repr h}"
  need (h.filesz ≤ h.memsz && h.offset+h.filesz ≤ b.size &&
    h.align == 2^h.align.log2 && h.vaddr+h.memsz+h.align-1 < limit) "bad dimensions"
  let some data := find b ".data" | throw "no data"
  let some text := find b ".text" | throw "no code"
  let [s] := selected.take 1 | throw "missing section"
  let symbol := s.addr+8
  let tp := threadPointer h
  let start := h.vaddr
  let codeBase := dtpBase lld false true tp start
  let dataBase := dtpBase lld false false tp start
  let codeWords := octets 4 (dtpOff symbol 1 codeBase) ++ octets 8 (dtpOff symbol 2 codeBase)
  let dataWords := octets 8 (tpOff symbol (limit-1) tp) ++ octets 4 (tpOff symbol 3 tp) ++
    octets 8 (dtpOff symbol 4 dataBase) ++ octets 4 (dtpOff symbol (limit-2) dataBase)
  need (matchesBytes b text codeWords && matchesBytes b data dataWords) "offset relocation mismatch"
  let init := if s.nobits then [] else octets 8 19 ++ octets 8 0x9988
  need (h.filesz == init.length && Tls.template b (segment h) ==
    init ++ List.replicate (h.memsz-h.filesz) 0) "bad template"
  return ([0,4,8,16,24,32,40,48].map (pos+·)) ++ [text.offset,text.offset+4] ++
    ([0,8,12,20].map (data.offset+·)) ++ (if s.nobits then [] else [s.offset,s.offset+8])

def main (args : List String) : IO Unit := do
  unless args.length == 16 do throw (IO.userError "expected 16 outputs")
  let mut count := 0
  for name in args do
    let file : System.FilePath := name
    let some label := file.fileName | throw (IO.userError "missing fixture")
    let b ← IO.FS.readBinFile file
    let inspect := fun x => verify x (label.startsWith "ld.lld") (label.endsWith "-7")
      (label.endsWith "-0")
    let .ok sites := inspect b | throw (IO.userError s!"{label}: {repr (inspect b)}")
    for p in sites do
      if hi : p < b.size then
        let bad := b.set ⟨p,hi⟩ (b[p] ^^^ 1)
        if let .ok _ := inspect bad then throw (IO.userError s!"accepted mutated {label} at {p}")
        count := count+1
      else throw (IO.userError "control outside output")
  IO.println s!"PT_TLS and x86-64 TLS offsets matched 16 Bald outputs, rejected {count} mutations"
