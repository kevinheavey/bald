import DynParityProof
open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Dynamic.Parity Relr.Elf Relr.Store

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def sym (o : Portable.Image) (n : String) : Except String Symbol := do
  let [s] := o.exports.filter (fun x => x.name == chars n) | throw s!"missing {n}"
  return s

private def simulate (probe : List Nat) (exe lib : Source) : Except String Unit := do
  let [machine,w,big,flags,rel,relative,absolute,glob,jump,copy,ir,tp,desc,md,dt,bias] := probe | throw "bad probe"
  let some t := target machine w (big == 1) flags | throw "bad ABI"
  let provider ← parseObject lib
  let hook ← sym provider "hook"
  let resolver ← sym provider "choose"
  let item ← sym provider "item"
  let addr := if ir == 0 then resolver.addr else hook.addr
  let block := if [3,62,22,43].contains machine then 0x50000000-4*w
    else if [20,21,4].contains machine then 0x50000000-0x7000 else 0x50000000+64
  let placement := fun n => if n == chars "provider.so" then some ⟨5,block⟩ else none
  let returns := fun _ p => if p == resolver.addr then hook.addr else 0
  let cfg : Config := ⟨.lazy,returns,0x50000000,placement,0x70000000,false⟩
  let ready ← prepare cfg exe [lib]
  let g := ready.graph
  need (g.names == [chars "main",chars "provider.so"] && t == g.root.hdr.arch &&
    machine == g.root.hdr.machine && t.rel == (rel == 1) &&
    t.relative == relative && t.absolute == absolute && t.glob == glob && t.jump == jump &&
    codes g.root.hdr == some ⟨copy,ir,tp,desc,md,dt,bias⟩) "production ABI mismatch"
  let initial := ready.initial
  let [rows,support] := initial.jobs | throw "wrong group length"
  let [c] := rows.filter (·.source.row.raw == copy) | throw "missing COPY"
  let [q] := rows.filter (·.source.row.raw == tp) | throw "missing TPOFF"
  let [j] := rows.filter (·.source.row.raw == t.jump) | throw "missing jump"
  let cp := c.cell.site
  let site := j.cell.site
  let target := word t initial.mem
  let copySym ← sym g.root "item"
  need (copySym.addr == cp && copySym.versionName == some (chars "PARITY") &&
    target cp == cp && target (cp+w) == 98765 && target item.addr == cp)
    "copy or provider preemption"
  let [(_,mod)] := g.ts.reduceOption | throw "TLS module count"
  need (mod.fileSize == 2*w && mod.size == 4*w) "TLS template length"
  let tls := word t (tlsMemory initial)
  need ((cfg.tp+target q.cell.site) % limit t == block+w &&
    tls block == cp && tls (block+w) == 3456 && tls (block+2*w) == 0 && tls (block+3*w) == 0)
    "relocated TLS pointer or displacement"
  if ir != 0 then
    let scalar := if machine == 21 then 248 else ir
    let [rel] := support.filter (·.source.row.raw == scalar) | throw "missing IRELATIVE"
    need (target rel.cell.site == hook.addr) "bad indirect resolver"
    if ir == 247 then
      let [jmp] := support.filter (·.source.row.raw == 247) | throw "missing JMP_IREL"
      let code ← sym provider "hook_code"
      need (Special.fetch initial.mem jmp.cell.site 8 3 == [code.addr,cp,44]) "bad JMP_IREL"
  let [mid] := support.filter (·.source.row.raw == md) | throw "missing DTPMOD"
  let [dtp] := support.filter (·.source.row.raw == dt) | throw "missing DTPOFF"
  need (target mid.cell.site == 5 && mid.cell.site+w == dtp.cell.site &&
    (target dtp.cell.site+bias) % limit t == w) "dynamic TLS pair"
  if desc != 0 then
    let [td] := support.filter (·.source.row.raw == desc) | throw "missing TLSDESC"
    let entry := if machine == 40 then td.cell.site+w else td.cell.site
    let arg := if machine == 40 then td.cell.site else td.cell.site+w
    need (target entry == cfg.descriptor && target arg == target q.cell.site) "descriptor"
  let [d,e] := ready.events.items | throw "callback count"
  need (d.node == provider.node && e.node == g.root.node &&
    d.hooks.init == [hook.addr] && d.hooks.fini == [hook.addr]) "callback order"
  let [pre] := e.hooks.pre | throw "preinitialization array"
  let entry := if ir == 247 then target pre else pre
  need (entry == Portable.uint exe.bytes t.be 24 w &&
    Lifecycle.run ready.events [.acquire,.acquire,.release,.release] 0 ==
      some (0,[pre,hook.addr,hook.addr])) "startup or teardown"
  let first := Runtime.Call.mk site returns
  let next := Runtime.Call.mk site (fun _ _ => 0)
  need ((invoke initial ⟨cp,returns⟩).toOption.isNone) "accepted call to COPY site"
  let (v,bound) ← invoke initial first
  let (v',final) ← invoke bound next
  need (v == addr && v' == addr) "lost cached response"
  let now ← load {cfg with policy := .now} exe [lib]
  let early ← snapshot now []
  let unbound ← load {cfg with policy := .noCache} exe [lib]
  let pending ← snapshot unbound []
  let (a,seen) ← invoke pending first
  let (b,again) ← invoke seen next
  need (a == addr && b == (if ir == 0 then addr else 0)) "lost uncached response"
  need (word t again.mem site == target site && word t final.mem cp == cp &&
    word t final.mem q.cell.site == target q.cell.site) "lazy interference"
  if t.wordJump then
    let expected ← trampoline g.root j.source
    need (target site == expected && target site != addr &&
      word t final.mem site == addr && word t early.mem site == addr) "jump binding"
  else if machine == 21 then
    let code ← sym provider "hook_code"
    let descriptor := [code.addr,cp,44]
    need (target site == (← trampoline g.root j.source) &&
      Special.fetch final.mem site 8 3 == descriptor &&
      Special.fetch early.mem site 8 3 == descriptor) "PowerPC descriptor"
  else
    for (live,mem) in [(true,final.mem),(false,early.mem)] do
      let (p,xs) := Special.patch site addr live
      need (Special.fetch mem p 4 xs.length == xs &&
        read initial.mem site 32 != read mem site 32) "SPARC instructions"
  let main ← Portable.span exe g.root.hdr false
  let plt ← Portable.span exe g.root.hdr true
  let broken := fun p =>
    let changed := (List.range w).foldl (fun b i => b.set! (p+w+i) 0) exe.bytes
    {exe with bytes := changed}
  for p in [main.base,main.base+Portable.stride t,plt.base] do
    let bad ← load cfg (broken p) [lib]
    need ((snapshot bad []).toOption.isNone) "accepted missing relocation"
  need ((load {cfg with tls := fun _ => none} exe [lib]).toOption.isNone)
    "accepted missing TLS placement"
  let overlap := fun _ => some (Placement.mk 5 (item.addr - item.addr%w))
  need ((load {cfg with tls := overlap} exe [lib]).toOption.isNone)
    "accepted TLS placement inside a mapped object"
  if desc != 0 then
    need ((prepare {cfg with descriptor := 0} exe [lib]).toOption.isNone)
      "accepted absent TLS descriptor resolver"
  let some a := g.root.hdr.dir.ts.lookup 32 | throw "missing preinit tag"
  let some p := Mapping.mapRange g.root.hdr.dir.ss exe.bytes.size a w | throw "missing preinit"
  let invalid := (List.range w).foldl (fun b i => b.set! (p+i) 0) exe.bytes
  need ((prepare cfg {exe with bytes := invalid} [lib]).toOption.isNone)
    "accepted callback through unmapped address"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected fixture directory")
  let path := System.FilePath.mk root
  let records := (← IO.FS.readFile (path / "records")).trimAscii.toString.splitOn "\n"
  unless records.length == 21 && (records.map (·.splitOn " " |>.head!)).eraseDups.length == 21 do throw (IO.userError "incomplete mixed ABI matrix")
  for line in records do
    let name :: raw := line.splitOn " " | throw (IO.userError "missing target")
    let some probe := raw.mapM String.toNat? | throw (IO.userError "invalid ABI")
    let exe := Source.mk (← IO.FS.readBinFile (path / name / "exe")) 0 (some (chars "main"))
    let lib := Source.mk (← IO.FS.readBinFile (path / name / "provider.so")) 0x30000000 none
    if let .error e := simulate probe exe lib then throw (IO.userError s!"{name} {e}")
  IO.println "Checked 21 mixed Bald ABI pairs with COPY, IE/GD TLS, lazy/eager PLT and callbacks"
  IO.println "Includes 18 IFUNC/IRELATIVE and 12 TLSDESC pairs"
