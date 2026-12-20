import DynSpecialGroup

open Relr Relr.Dynamic Relr.Dynamic.Portable Relr.Dynamic.Special Relr.Elf Relr.Store

private def check (root lib : Source) (machine : Nat) : Except String Unit := do
  for live in [false,true] do
    let [(o,m),(provider,src)] ← Special.load root [lib] live | throw "unexpected group"
    let [row] := o.plt | throw "expected one special PLT entry"
    let [sym] := provider.exports | throw "expected one provider"
    let some plt := o.hdr.dir.ts.lookup 3 | throw "missing PLT"
    need (o.hdr.machine == machine && !o.hdr.arch.wordJump && row.raw == 21 &&
      row.explicitAddend == 0 && sym.name == "external".toUTF8.data.toList.map UInt8.toNat)
      "special entry ABI"
    if machine == 21 then
      let d := sym.addr - lib.bias
      let [entry,toc,aux] := fetch src d 8 3 | throw "short descriptor"
      let [ld,ret] := fetch src (entry-lib.bias) 4 2 | throw "short ELFv1 function"
      let disp := ld % 65536
      let atByte := toc-lib.bias+disp-(if disp ≥ 32768 then 65536 else 0)
      need (row.site == plt+24 && provider.rows.length == 2 && aux == 0x123456780000abcd &&
        ld/65536 == 0xe862 && ld%4 == 0 && ret == 0x4e800020 && fetch src atByte 8 1 == [71] &&
        entry ≥ lib.bias && toc ≥ lib.bias && fetch m row.site 8 3 == [entry,toc,aux])
        "ELFv1 descriptor not relocated"
      need (fetch (ppc m row.site 0 99) row.site 8 3 == [0,0,0]) "null descriptor"
      let tmp := queue m (writes 8 8 [modulus-1,19,3])
      need (fetch (ppc tmp row.site 8 32) row.site 8 3 == [31,51,35])
        "pending descriptor bias"
    else
      let site := root.bias+row.site
      let (pc,code) := patch site sym.addr live
      need (row.site == plt+128 && sym.addr ≥ lib.bias &&
        transfer pc (fetch m (pc-root.bias) 4 code.length) == some sym.addr &&
        fetch m (row.site+28) 4 1 == [0x01000000]) "bound SPARC instruction"
      for (address,size) in [(site-4,1),(site+0x100000,1),(site+0x800000,2),
          (0x100000004,3),(0x40012345678,5),(0x40112345678,6)] do
        let start := if size == 3 then 0x100f00000 else site
        let (atPc,words) := patch start address live
        let out := small o.mem start address live
        need (words.length == size && atPc == start + (if live && size > 1 then 4 else 0) &&
          transfer atPc (fetch out atPc 4 size) == some address) "SPARC patch variant"
    let some base := o.hdr.dir.ts.lookup 23 | throw "missing JMPREL"
    let some off := Mapping.mapRange o.hdr.dir.ss root.bytes.size base 24 | throw "bad row"
    for byte in [7,15,23] do
      let bad := root.bytes.set! (off+byte) (root.bytes[off+byte]! ^^^ 1)
      need ((Special.load {root with bytes := bad} [lib] live).toOption.isNone)
        "malformed PLT record accepted"
  need ((Special.load root [] false).toOption.isNone) "missing provider accepted"

private def mapped (s : Source) (h : Header) (tag n : Nat) : Except String Nat := do
  let some p := h.dir.ts.lookup tag | throw "missing large-table tag"
  let some off := Mapping.mapRange h.dir.ss s.bytes.size p n | throw "unmapped large-table bytes"
  return off

/-- Follow the provider's big-endian SysV bucket directly. This keeps
the 32,925-symbol stress case independent of quadratic group checks. -/
private def lookup (lib : Source) (h : Header) (name : NameBytes) : Except String Nat := do
  let u := uint lib.bytes true
  let off ← mapped lib h 4 8
  let n := u off 4
  let count := u (off+4) 4
  need (n > 0 && count == 32926) "unexpected provider hash shape"
  let base ← mapped lib h 4 (8+4*(n+count))
  let syms ← mapped lib h 6 (24*count)
  let mut i := u (base+8+4*(HashIndex.sysvHash name % n)) 4
  for _ in [0:count] do
    need (i > 0 && i < count) "missing provider symbol"
    let p := syms+24*i
    if (← Dir.nameAt lib.bytes h.dir.strs (u p 4)) == name then
      need (u (p+4) 2 == 0x1200 && u (p+6) 2 != 0) "expected public function"
      return lib.bias + u (p+8) 8
    i := u (base+8+4*(n+i)) 4
  throw "cyclic provider hash"

private def large (s lib : Source) : Except String Unit := do
  let h ← header s
  let some plt := h.dir.ts.lookup 3 | throw "missing SPARC PLT"
  let some base := h.dir.ts.lookup 23 | throw "missing JMPREL"
  let count := 32764+161
  let provider ← header lib
  need (h.dir.needed == [provider.dir.soname] && provider.machine == 43) "wrong provider"
  let syms ← mapped s h 6 (24*(count+1))
  need (h.machine == 43 && h.dir.ts.lookup 2 == some (count*24) &&
    h.dir.ts.lookup 20 == some 7) "large table size or form"
  let some off := Mapping.mapRange h.dir.ss s.bytes.size base (count*24) | throw "truncated table"
  let m := memory s h.dir
  let u := uint s.bytes true
  for i in [32763:count] do
    let p := off+i*24
    let site := u p 8
    let info := u (p+8) 8
    let a := u (p+16) 8
    need (info % 0x100000000 == 21 && info / 0x100000000 == i+1) "wrong JMP_SLOT"
    let idx := syms+24*(i+1)
    let name ← Dir.nameAt s.bytes h.dir.strs (u idx 4)
    need (name == s!"ext{i}".toUTF8.data.toList.map UInt8.toNat &&
      u (idx+4) 4 == 0x12000000) "wrong big import"
    let target ← lookup lib provider name
    let increment := if i == 32763 then 5 else if i == 32764 then 13
                     else if i == 32923 then 22 else if i == 32924 then 31 else 0
    need (fetch (memory lib provider.dir) (target-lib.bias) 4 2 ==
      [0x81c3e008,0x90022000+increment]) "wrong SPARC provider function"
    if i == 32763 then
      need (site == plt+0x100000-32 && a == 0 && smallStub m site plt) "small boundary"
    else
      let k := i-32764
      let block := plt+0x100000+(k/160)*5120
      let call := block+(k%160)*24+4
      let data := block+(if k < 160 then 160 else 1)*24+(k%160)*8
      need (site == data && a == modulus-call && bigStub m site plt call &&
        !bigStub m site plt (call+4)) "large stub or addend"
      let [d] := fetch (high m site target s.bias a) site 8 1 | throw "large PLT slot"
      need ((call+s.bias+d) % modulus == target) "wrong indirect destination"

private def source (dir : System.FilePath) (name : String) (bias : Nat) : IO Source := do
  return ⟨← IO.FS.readBinFile (dir / name),bias,none⟩

private def oracle (b : ByteArray) : Except String Unit := do
  let u := uint b true
  let shoff := u 40 8
  let n := u 60 2
  need (u 18 2 == 43 && u 58 2 == 64 && shoff+n*64 ≤ b.size) "invalid instruction oracle"
  let sections := (List.range n).map fun i => shoff+i*64
  let [text] := sections.filter (fun p => u (p+4) 4 == 1 && (u (p+8) 8).testBit 2)
    | throw "expected one executable oracle section"
  let start := u (text+24) 8
  need (u (text+32) 8 == 72 && start+72 ≤ b.size &&
    !(sections.any fun p => u (p+4) 4 == 4)) "unresolved oracle instructions"
  for live in [false,true] do
    let callSite := if live then 0x100effffc else 0x100f00000
    let cases := [(0x100000,0xffffc),(0x100000,0x200000),(0,0x1804080),
      (callSite,0x100000008),(0,0x40012345678),(0,0x40112345678)]
    let emitted := cases.flatMap fun (site,target) => (patch site target live).2
    need (emitted == fetch (bytes b) start 4 18) "SPARC patch differs from llvm-mc"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let dir := System.FilePath.mk root
  if let .error msg := oracle (← IO.FS.readBinFile (dir / "patch.o")) then throw (IO.userError msg)
  for (name,machine) in [("ppc",21),("sparc",43)] do
    let r ← source dir (name ++ ".so") 0x1000000
    for bias in [0x2000000,0x123456780000] do
      let lib ← source dir (name ++ "lib.so") bias
      if let .error msg := check r lib machine then throw (IO.userError s!"{name} {msg}")
  let big ← source dir "big.so" 0x80000000
  let provider ← source dir "biglib.so" 0x123456780000
  if let .error msg := large big provider then throw (IO.userError msg)
  IO.println "Verified ELFv1 function descriptors and SPARC V9 executable and indirect PLT entries"
