import DynPortable

open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Dynamic.Portable Relr.Elf Relr.Store

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def address (o : Image) (name : String) (ver : Option String := none) :
    Except String Nat := do
  let [s] := o.exports.filter (fun s => s.name == chars name && s.versionName == ver.map chars)
    | throw s!"missing or duplicate export {name}"
  return s.addr

private def check (style : String) (probe : List Nat) (order : List String) (root a b leaf : Source) :
    Except String Unit := do
  let [machine,w,big,flags,_,_,_,_,_] := probe | throw "invalid probe"
  let some t := target machine w (big == 1) flags | throw "unsupported ABI"
  let graph ← load root [leaf,b,a]
  need (graph.map (fun p => p.1.node.soname) == order.map chars) "dependency order"
  let [(r,rout),(p,pout),(q,qout),(l,lout)] := graph | throw "expected four images"
  need (r.hdr.machine == machine && r.hdr.arch == t) "wrong ELF target"
  let leafAddr ← address l "leaf"
  need (l.rows.isEmpty && word t lout (leafAddr-l.src.bias) == 55) "leaf value"
  for (obj,mem) in [(p,pout),(q,qout)] do
    let first := (← address obj "item" (some "V1")) - obj.src.bias
    let second := (← address obj "item" (some "V2")) - obj.src.bias
    let payload := if obj.node.soname == chars "a.so" then 11 else 33
    need (second == first+w && obj.rows.length == 1 &&
      word t mem first == payload && word t mem second == payload+11 &&
      word t mem (second+w) == leafAddr+3) "transitive relocation or sentinel"
    need ((obj.exports.any fun s => s.versionName == some (chars "V1") && s.hiddenVersion) &&
      (obj.exports.any fun s => s.versionName == some (chars "V2") && !s.hiddenVersion))
      "version alias visibility"
  let slots := (← address r "slots") - r.src.bias
  need (r.rows.length == 2 && word t rout slots == 77 &&
    word t rout (slots+w) == (← address p "item" (some "V1")) - 7 &&
    word t rout (slots+2*w) == (← address p "item" (some "V2")) + 5)
    "incorrect versioned or preempted word"
  need ((load root [a,b]).toOption.isNone) "missing indirect provider accepted"
  need ((load root [a,a,b,leaf]).toOption.isNone) "duplicate provider accepted"
  need ((load root [a,b,{leaf with bias := a.bias}]).toOption.isNone) "overlap accepted"
  let some v := r.hdr.dir.ts.lookup 0x6ffffffe | throw "expected DT_VERNEED"
  let some off := Mapping.mapRange r.hdr.dir.ss root.bytes.size v 32 | throw "bad DT_VERNEED"
  let hash := off + uint root.bytes t.be (off+8) 4
  let invalid := root.bytes.set! hash (root.bytes[hash]! ^^^ 1)
  need ((parse {root with bytes := invalid}).toOption.isNone) "bad version hash accepted"
  -- Change the requirement itself and give it the correct new hash.
  -- Both providers remain reachable and neither defines the new version.
  let name := r.hdr.dir.strs.offset + uint root.bytes t.be (hash+8) 4
  let old := bytes root.bytes (name+1)
  need (bytes root.bytes name == 86 && (old == 49 || old == 50)) "expected V1 or V2"
  let low := if t.be then hash+3 else hash
  let changed := (root.bytes.set! (name+1) 51).set! low (root.bytes[low]! + (51-old).toUInt8)
  let broken := {root with bytes := changed}
  need ((parse broken).toOption.isSome && (load broken [a,b,leaf]).toOption.isNone)
    "unprovided version accepted"
  let gnu := r.hdr.dir.ts.lookup 0x6ffffef5
  let sysv := r.hdr.dir.ts.lookup 4
  need (gnu.isSome == (style != "sysv") && sysv.isSome == (style != "gnu")) "hash style"
  if let some addr := gnu then
    let some bloom := Mapping.mapRange r.hdr.dir.ss root.bytes.size (addr+16) w
      | throw "unmapped bloom"
    let zero := (List.range w).foldl (fun data i => data.set! (bloom+i) 0) root.bytes
    need ((parse {root with bytes := zero}).toOption.isNone) "missing bloom bit accepted"
  if let some addr := sysv then
    let size := if machine == 22 then 8 else 4
    let some base := Mapping.mapRange r.hdr.dir.ss root.bytes.size addr (2*size)
      | throw "unmapped SysV index"
    let buckets := uint root.bytes t.be base size
    let zero := (List.range (buckets*size)).foldl
      (fun data i => data.set! (base+2*size+i) 0) root.bytes
    need ((parse {root with bytes := zero}).toOption.isNone) "missing bucket accepted"
  return ()

private def source (dir : System.FilePath) (name : String) (bias : Nat) : IO Source := do
  return ⟨← IO.FS.readBinFile (dir / name),bias,none⟩

def main (args : List String) : IO Unit := do
  let [root,style] := args | throw (IO.userError "expected graph directory")
  let records := (← IO.FS.readFile (System.FilePath.mk root / "records")).trimAscii.toString.splitOn "\n"
  unless records.length == 21 do throw (IO.userError "incomplete architecture matrix")
  for line in records do
    let name :: values := line.splitOn " " | throw (IO.userError "missing architecture")
    let some ns := values.mapM String.toNat? | throw (IO.userError "invalid ABI probe")
    let dir := System.FilePath.mk root / name
    let a ← source dir "a.so" 0x2000000
    let b ← source dir "b.so" 0x3000000
    let leaf ← source dir "leaf.so" 0x4000000
    for (file,x,y) in [("ab.so","a.so","b.so"),("ba.so","b.so","a.so")] do
      let r ← source dir file 0x1000000
      if let .error msg := check style ns [file,x,y,"leaf.so"] r a b leaf then
        throw (IO.userError s!"{name}/{file} {msg}")
  IO.println s!"verified 42 {style} versioned DSO diamonds on 21 ELF targets"
