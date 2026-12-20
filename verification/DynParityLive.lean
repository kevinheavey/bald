import DynParityProof

/-! Compare each glibc observation against the graph decoded from that
same executable and provider. Bias, TP, TLS placement and the descriptor
entry address come from the loader. IFUNC answers use the implementation
symbol in the provider. -/
open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Dynamic.Parity Relr.Elf Relr.Store

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def sym (o : Portable.Image) (n : String) : Except String Symbol := do
  let [s] := o.exports.filter (fun x => x.name == chars n) | throw s!"missing {n}"
  need (s.versionName == some (chars "PARITY")) "unversioned symbol"
  return s

private def compareRun (probe obs : List Nat) (exe lib : Source) (policy : Mixed.Policy) :
    Except String Unit := do
  let [machine,w,big,flags,_,_,_,_,_,copy,ir,tp,desc,md,dt,dtv] := probe | throw "bad probe"
  let [bias,cp,a,b,addr,init,thread,site,x,y,z,u,first,p,q,r,v,second,modId,dynOff] := obs
    | throw "incomplete mixed report"
  let some t := target machine w (big == 1) flags | throw "bad ABI"
  let lib := {lib with bias}
  let d ← parseObject lib
  let hook ← sym d "hook"
  let resolver ← sym d "choose"
  let impl ← sym d "implementation"
  let dest := if ir == 0 then resolver.addr else impl.addr
  let answers := fun _ a => if a == resolver.addr then impl.addr else 0
  let block := addr-w
  let tls := fun name => if name == d.node.soname then some ⟨1,block⟩ else none
  let hasDesc := desc != 0 && machine != 243
  let entry := if !hasDesc then 0 else if machine == 40 then u else z
  let cfg : Config := ⟨policy,answers,thread,tls,entry,false⟩
  let ready ← prepare cfg exe [lib]
  let s := ready.initial
  let root := ready.graph.root
  need (root.hdr.machine == machine && root.hdr.arch == t) "wrong ABI"
  let [rows,support] := s.jobs | throw "wrong scope"
  let [c] := rows.filter (·.source.row.raw == copy) | throw "missing COPY"
  let [i] := rows.filter (·.source.row.raw == tp) | throw "missing TPOFF"
  let [j] := rows.filter (·.source.row.raw == t.jump) | throw "missing PLT"
  let item ← sym root "item"
  need (item.addr == cp && cp == c.cell.site && [a,b] == [891,678] &&
    [a,b] == [word t s.mem cp,word t s.mem (cp+w)]) "COPY mismatch"
  let [(_,m)] := ready.graph.ts.reduceOption | throw "TLS module count"
  need (m.fileSize == 2*w && (thread + word t s.mem i.cell.site) % limit t == addr &&
    word t (tlsMemory s) block == 98765 && word t (tlsMemory s) addr == init &&
    init == 3456) "TLS mismatch"
  let [mid] := support.filter (·.source.row.raw == md) | throw "missing DTPMOD"
  let [dtp] := support.filter (·.source.row.raw == dt) | throw "missing DTPOFF"
  need (word t s.mem mid.cell.site == modId && word t s.mem dtp.cell.site == dynOff &&
    (dynOff + dtv) % limit t == w && dtp.cell.site == mid.cell.site+w) "GD pair mismatch"
  if hasDesc then
    let [td] := support.filter (·.source.row.raw == desc) | throw "missing TLSDESC"
    let pair := [word t s.mem td.cell.site,word t s.mem (td.cell.site+w)]
    need (entry != 0 && pair == [z,u]) "TLSDESC mismatch"
  let .call (some plan) := j.intent | throw "unresolved named function"
  let expected : Ifunc.Route := if ir == 0 then .direct resolver.addr else .invoke resolver.addr
  need (plan.route == expected) "wrong PLT resolution mode"
  let once := if ir == 0 then 0 else 1024
  let twice := if policy == .noCache then once*2 else once
  need (ready.events.start == [hook.addr] && first == 117+once && second == 119+twice)
    "constructor, copy preemption or function result"
  let (one,bound) ← invoke s ⟨site,answers⟩
  let (two,_) ← invoke bound ⟨site,answers⟩
  let n := if t.wordJump then 1 else if machine == 21 then 3 else 4
  let words := fun m => (List.range n).map fun i => word t m (site+i*w)
  need (j.cell.site == site && one == dest && two == dest) "call dispatch"
  need (words s.mem == [x,y,z,u].take n) s!"initial PLT {words s.mem} vs {[x,y,z,u].take n}"
  need (words bound.mem == [p,q,r,v].take n) s!"bound PLT {words bound.mem} vs {[p,q,r,v].take n}"

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected live fixture root")
  let path := System.FilePath.mk root
  let records := (← IO.FS.readFile (path / "records")).trimAscii.toString.splitOn "\n"
  unless [13,18].contains records.length &&
      (records.map (·.splitOn " " |>.head!)).eraseDups.length == records.length do
    throw (IO.userError "missing or duplicate glibc guest")
  for line in records do
    let name :: raw := line.splitOn " " | throw (IO.userError "missing target")
    let some probe := raw.mapM String.toNat? | throw (IO.userError "invalid ABI")
    let exe := Source.mk (← IO.FS.readBinFile (path / name / "driver")) 0 (some (chars "main"))
    let lib := Source.mk (← IO.FS.readBinFile (path / name / "provider.so")) 0 none
    for mode in ["lazy","now","uncached"] do
      let report ← IO.FS.readFile (path / name / (mode ++ ".live"))
      let some obs := (report.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError "bad word")
      let policy : Mixed.Policy := match mode with
        | "now" => .now
        | "lazy" => .lazy
        | _ => .noCache
      if let .error e := compareRun probe obs exe lib policy then
        throw (IO.userError s!"{name} {mode} {e}")
  IO.println s!"Mixed startup, TLS and calls matched {records.length} glibc loaders in lazy, now and uncached modes"
