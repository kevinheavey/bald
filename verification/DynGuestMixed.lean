import DynParityProof

/-! Compare bare-metal execution with the mixed group semantics. Only the DSO
bias, thread pointer, TLS placement and descriptor entry come from the guest.
All ELF locations, symbol addresses and slot transitions come from Lean. -/
open Relr Relr.Dynamic Relr.Dynamic.Abi Relr.Dynamic.Parity Relr.Elf Relr.Store

private def chars (s : String) := s.toUTF8.data.toList.map UInt8.toNat

private def symbol (o : Portable.Image) (name : String) : Except String Nat := do
  let [s] := o.exports.filter (fun x => x.name == chars name) | throw s!"missing {name}"
  need (s.versionName == some (chars "PARITY")) "unversioned export"
  return s.addr

private def compareGuest (probe obs : List Nat) (exe dso : Source) (policy : Mixed.Policy) :
    Except String Unit := do
  let [machine,w,big,flags,_,_,_,_,_,copy,ir,tprel,desc,mid,dtp,bias] := probe
    | throw "invalid ABI record"
  let some t := target machine w (big == 1) flags | throw "unknown ABI"
  let base :: tp :: block :: gate :: live := obs | throw "truncated report"
  let lib := {dso with bias := base}
  let provider ← parseObject lib
  let resolver ← symbol provider "choose"
  let hook ← symbol provider "hook"
  let item ← symbol provider "item"
  let placement := fun n => if n == provider.node.soname then some ⟨5,block⟩ else none
  let answers := fun _ q => if q == resolver then hook else 0
  let cfg : Config := ⟨policy,answers,tp,placement,gate,false⟩
  let ready ← prepare cfg exe [lib]
  let g := ready.graph
  let s := ready.initial
  need (g.root.hdr.arch == t && g.root.hdr.machine == machine && t.wordJump &&
    codes g.root.hdr == some ⟨copy,ir,tprel,desc,mid,dtp,bias⟩) "architecture mismatch"
  let [root,libJobs] := s.jobs | throw "wrong group size"
  let [c] := root.filter (·.source.row.raw == copy) | throw "missing COPY"
  let [ie] := root.filter (·.source.row.raw == tprel) | throw "missing TPOFF"
  let [j] := root.filter (·.source.row.raw == t.jump) | throw "missing JUMP_SLOT"
  let [irel] := libJobs.filter (·.source.row.raw == ir) | throw "missing IRELATIVE"
  let [gd] := libJobs.filter (·.source.row.raw == mid) | throw "missing DTPMOD"
  let [off] := libJobs.filter (·.source.row.raw == dtp) | throw "missing DTPOFF"
  let [td] := libJobs.filter (·.source.row.raw == desc) | throw "missing TLSDESC"
  let mem := word t s.mem
  let tls := word t (tlsMemory s)
  let cp := c.cell.site
  let site := j.cell.site
  let pair := gd.cell.site
  let arg := td.cell.site
  let gdPtr := (block + mem (pair+w) + bias) % limit t
  let descPtr := (tp + mem (arg+w)) % limit t
  let preVal := tls ((tp + mem ie.cell.site) % limit t)
  let [pre,init] := ready.events.start | throw "missing preinit or init"
  let [fini] := ready.events.stop | throw "missing fini"
  let [(_,m)] := g.ts.reduceOption | throw "missing TLS module"
  need (cp == (← symbol g.root "item") && mem cp == cp && mem item == cp &&
    mem (cp+w) == 98765 && mem irel.cell.site == hook && hook == init && hook == fini)
    "preemption, indirect result or hooks"
  need (m.fileSize == 2*w && m.size == 4*w && tls block == cp && preVal == 3456 &&
    pair+w == off.cell.site && mem arg == gate && mem pair == 5 &&
    gdPtr == block+w && descPtr == gdPtr) "TLS access mismatch"
  let (v,one) ← invoke s ⟨site,answers⟩
  let (v',two) ← invoke one ⟨site,answers⟩
  need (v == hook && v' == hook) "wrong IFUNC target"
  let a := if policy == .now then 1 else 0
  let b := if policy == .noCache then 2 else 1
  -- preinit returns the IE TLS payload. Each of init, both resolved calls
  -- and fini executes the same add-seven instruction in the live provider.
  let expected := [cp,mem cp,mem (cp+w),item,mem item,
    tls block,tls (block+w),tls (block+2*w),tls (block+3*w),mem ie.cell.site,
    pair,mem pair,mem (pair+w),gdPtr,tls gdPtr,descPtr,tls descPtr,
    irel.cell.site,mem irel.cell.site,pre,init,fini,preVal,preVal+7,
    site,mem site,a,preVal+14,word t one.mem site,1,
    preVal+21,word t two.mem site,b,preVal+28,hook,resolver]
  need (live == expected) s!"guest {live} Lean {expected}"

def main (args : List String) : IO Unit := do
  let [root,style] := args | throw (IO.userError "expected guest path and hash style")
  let path := System.FilePath.mk root
  let records := (← IO.FS.readFile (path / "records")).trimAscii.toString.splitOn "\n"
  let names := records.map (fun r => (r.splitOn " ").head!)
  unless names.length == 5 &&
      ["LoongArch32","Riscv32Be","Riscv64Be","Riscv32","Riscv64"].all names.contains do
    throw (IO.userError "incomplete bare-metal group")
  for line in records do
    let name :: raw := line.splitOn " " | throw (IO.userError "missing guest name")
    let some probe := raw.mapM String.toNat? | throw (IO.userError "bad probe")
    let dir := path / name
    let exe := Source.mk (← IO.FS.readBinFile (dir / "exe")) 0 (some (chars "main"))
    let dso := Source.mk (← IO.FS.readBinFile (dir / "provider.so")) 0 none
    for (mode,p) in [("lazy",Mixed.Policy.lazy),("now",.now),("nocache",.noCache)] do
      let report ← IO.FS.readFile (dir / (mode ++ ".live"))
      let some obs := (report.trimAscii.toString.splitOn " ").mapM String.toNat? | throw (IO.userError "bad word")
      if let .error e := compareGuest probe obs exe dso p then
        throw (IO.userError s!"{name}/{mode} {e}")
  IO.println s!"Lean and bare-metal mixed loaders agree on 15 {style} guest runs across 5 targets"
