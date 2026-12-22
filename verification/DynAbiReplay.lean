import DynAbi

/-! The fixtures contain exactly one relative word and one imported
address. Read their sites from the exported symbol, independently of
the relocation table. Check the sentinel following both words. -/
open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Elf Relr.Mapping Relr.Store

private def get (ts : Tags) (k : Nat) : Except String Nat := do
  let some n := ts.lookup k | throw s!"missing dynamic tag {k}"
  return n

private def offset (b : ByteArray) (ss : List Segment) (p n : Nat) : Except String Nat := do
  let some off := mapRange ss b.size p n | throw "unmapped ABI fixture data"
  return off

private def unpack (b : ByteArray) (be : Bool) (p n : Nat) :=
  value (order be (read (bytes b) p n))

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def checkFile (b : ByteArray) (probe : List Nat) : Except String Unit := do
  let [machine,w,big,flags,rel,r,a,g,j] := probe | throw "malformed Rust probe"
  let be := big == 1
  let some t := target machine w be flags | throw "unknown production target"
  need (t.width == w && t.be == be && t.rel == (rel == 1) &&
    [t.relative,t.absolute,t.glob,t.jump] == [r,a,g,j]) "production ABI mismatch"
  need (classify t g == some (if g == a then .absolute else .glob) &&
    classify t j == (if t.wordJump then some .jump else none) &&
    classify t 0 == none) "unexpected GOT or PLT class"
  let u := unpack b be
  let small := w == 4
  let eh := if small then 52 else 64
  let ph := if small then 32 else 56
  need (b.size ≥ eh && number b 0 4 == 0x464c457f && bytes b 4 == w/4 &&
    bytes b 5 == big+1 && u 16 2 == 3 && u 18 2 == machine &&
    target machine w be (u (eh-16) 4) == some t) "output ELF identity"
  let start := u (24+w) w
  let count := u (eh-8) 2
  need (u (eh-10) 2 == ph && start+ph*count ≤ b.size) "invalid program headers"
  let ss : List Segment := (List.range count).map fun i =>
    let p := start+i*ph
    ⟨u p 4,u (p+w) w,u (p+2*w) w,u (p+4*w) w,u (p+5*w) w⟩
  need (layoutOk ss b.size) "bad load layout"
  let [d] := ss.filter (·.kind == 2) | throw "expected PT_DYNAMIC"
  need ((← offset b ss d.vaddr d.filesz) == d.offset) "invalid dynamic mapping"
  let ts := ((List.range (d.filesz / (2*w))).map fun i =>
    (u (d.offset+2*w*i) w, u (d.offset+2*w*i+w) w)).takeWhile (·.1 != 0)
  let stride := if small then 16 else 24
  need ((← get ts 11) == stride) "bad DT_SYMENT"
  let syms ← offset b ss (← get ts 6) (3*stride)
  let len ← get ts 10
  let strs ← offset b ss (← get ts 5) len
  let importName := u (syms+stride) 4
  let slotsName := u (syms+2*stride) 4
  need (importName+9 ≤ len && slotsName+6 ≤ len &&
    read (bytes b) (strs+importName) 9 == chars "external" ++ [0] &&
    read (bytes b) (strs+slotsName) 6 == chars "slots" ++ [0]) "wrong dynamic name"
  let site := u (syms+2*stride+w) w
  let _ ← offset b ss site (3*w)
  let mem : File := fun p => (loadedByte ss (bytes b) p).getD 0
  let tag := if t.rel then 17 else 7
  let size := if t.rel then 2*w else 3*w
  need ((← get ts (tag+2)) == size && (← get ts (tag+1)) == 2*size)
    "expected two ordinary relocations"
  let base ← offset b ss (← get ts tag) (2*size)
  let unit := if small then 256 else 2^32
  let ext : Symbol :=
    {owner := [1], name := chars "external", addr := 0, defined := false, weak := false,
     visibility := 0, versionName := none, hiddenVersion := false, noVersions := true}
  let rows := (List.range 2).map fun i =>
    let p := base+i*size
    let info := u (p+w) w
    (info / unit, Row.mk (u p w) (info % unit) (if i == 0 then none else some ext)
      (if t.rel then 0 else u (p+2*w) w))
  let [(0,left),(1,right)] := rows | throw "invalid relocation symbol"
  need (left.site == site && right.site == site+w &&
    classify t left.raw == some .relative && classify t right.raw == some .absolute &&
    input t mem left == site+2*w+3 && input t mem right == limit t-7)
    "bad ABI type, site or addend"
  need ((applyRow t false [] 0 mem right).isNone) "missing strong import accepted"
  for (bias,s) in [(0,0),(0x12345678,0x9abcdef0),(limit t-1,limit t-1)] do
    let scope := [{ext with addr := s, defined := true, owner := [2]}]
    -- Synthetic GOT and jump-slot rows complement the two records
    -- emitted by the linker. An aliasing absolute opcode uses A=0.
    for raw in [t.glob,t.jump] do
      let slot := Row.mk site raw (some ext) 0
      match applyRow t false scope bias mem slot with
      | none => need (raw == t.jump && !t.wordJump) "unexpected slot refusal"
      | some out =>
        need ((raw != t.jump || t.wordJump) && word t out site == s) "wrong GOT or PLT word"
      if !t.rel && raw != t.absolute then
        need ((applyRow t false scope bias mem {slot with explicitAddend := 1}).isNone)
          "nonzero slot addend"
    for pair in [[left,right],[right,left]] do
      let some out := pair.foldlM (applyRow t false scope bias) mem | throw "row application"
      need (word t out site == (bias+site+2*w+3) % limit t &&
        word t out (site+w) == (s+limit t-7) % limit t &&
        word t out (site+2*w) == 0x12345678) "incorrect loaded word"
  return ()

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let records := (← IO.FS.readFile (System.FilePath.mk root / "records")).trimAscii.toString.splitOn "\n"
  unless records.length == 21 do throw (IO.userError "incomplete architecture matrix")
  for line in records do
    let name :: values := line.splitOn " " | throw (IO.userError "missing architecture")
    let some ns := values.mapM String.toNat? | throw (IO.userError "invalid ABI probe")
    let b ← IO.FS.readBinFile (System.FilePath.mk root / (name ++ ".so"))
    if let .error why := checkFile b ns then throw (IO.userError s!"{name}: {why}")
  IO.println "Checked 21 Bald targets with REL and RELA, 32/64-bit words and both byte orders"
