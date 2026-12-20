import DynVariantTls
import DynPltX86Image

namespace Relr.Dynamic.Variant
open Flow Flow.Input Flow.Input.Repeated Elf Store PltX86

structure Maps where
  base : Layout
  code : Section
  gotPlt : Section
  relPlt : Section
  dynAddr : Nat

def Maps.chosen (l : Maps) (m : Mode) (desc : Bool) :=
  if desc then {l.base with got := (if m.lazy then l.gotPlt else l.base.got), rela := l.relPlt, first := m.jumps} else l.base

def stubOff (m : Mode) := 16+16*m.jumps

def checkLayout (input disk : ByteArray) (o : Object) (m : Mode) (us : List Use) :
    Except String Maps := do
  let p := pass us
  let ss ← sections disk false
  let text ← find ss ".text" 1
  let gp ← find ss ".got.plt" 1
  let got ← find ss ".got" 1
  let rp ← find ss ".rela.plt" 4
  let dyn ← find ss ".dynamic" 6
  let imports ← find ss ".dynsym" 11
  let strings ← find ss ".dynstr" 3
  let ins ← sections input true
  let dataIn ← find ins ".data" 1
  let first := if dataIn.size == 0 then 0 else 1
  let empty := fun n => {text with size := 0,off := n,addr := n}
  let dataSec ← if first == 0 then pure (empty (gp.off+gp.size)) else find ss ".data" 1
  if first == 1 then
    let dr ← find ins ".rela.data" 4
    let r := relAt input dr 0
    let a := o.syms.off + r.sym*24
    need (dr.link == o.syms.idx && dr.info == dataIn.idx && dr.size == 24 &&
      dr.stride == 24 && r.offset == 0 && r.kind == 1 && r.addend == 0 &&
      (r.sym+1)*24 ≤ o.syms.size && number input (a+4) 1 == 3 &&
      number input (a+6) 2 == dataIn.idx && number input (a+8) 8 == 0 &&
      dataIn.size == 8 && number input dataIn.off 8 == 0 && dataSec.size == 8)
      "expected self-relative pointer"
  let mainSize := 24*(first+(lane us false).length)
  let descSize := 24*(m.jumps+(lane us true).length)
  let off := (strings.off+strings.size+7)/8*8
  let rela ← if mainSize == 0 then pure (empty off) else find ss ".rela.dyn" 4
  need (number disk 16 2 == 3 && imports.stride == 24 && imports.link == strings.idx &&
    imports.size ≥ 24*(p.imports.length+1+m.jumps) && strings.size ≥ (names (symList p)).length &&
    imports.off+imports.size == strings.off && !(lane us true).isEmpty &&
    (if mainSize == 0 then !(ss.any fun s => s.name == string ".rela.dyn")
     else rela.link == imports.idx && rela.stride == 24) &&
    rela.size == mainSize && rela.off == off && rela.addr == off &&
    rp.link == imports.idx && rp.info == gp.idx && rp.stride == 24 && rp.size == descSize &&
    rp.off == off+mainSize && rp.addr == rp.off) "unexpected dynamic relocation layout"
  let codeOff := align (rp.off+descSize)
  let noCode := !m.lazy && m.jumps == 0
  let code ← if noCode then pure (empty codeOff) else find ss ".plt" 1
  let codeSize := if noCode then 0 else stubOff m + if m.lazy then 16 else 0
  let gotOff := dyn.off+dyn.size
  let gpOff := if m.lazy then align (gotOff+got.size+24)-24 else gotOff+got.size
  need (code.size == codeSize && code.off == codeOff && code.addr == codeOff &&
    text.addr == codeOff+codeSize && text.off == text.addr && text.size == o.text.size+5*m.jumps &&
    dyn.off == align (text.off+text.size) && dyn.addr == dyn.off &&
    got.off == gotOff && got.addr == gotOff && got.size == total (cells m us false)+(if m.lazy then 8 else 0) &&
    gp.addr == gpOff && gp.off == gpOff &&
    gp.size == 24+8*m.jumps+(if m.lazy then total (cells m us true) else 0) &&
    dataSec.off ≥ gp.off+gp.size && dataSec.addr == dataSec.off) "wrong GNU TLS geometry"
  let d ← readDir disk
  need (d.ts.lookup 0x6ffffef6 == (if m.lazy then some (codeOff+stubOff m) else none) &&
    d.ts.lookup 0x6ffffef7 == (if m.lazy then some (gotOff+total (cells m us false)) else none))
    "wrong resolver tags"
  return ⟨⟨{text with size := o.text.size},got,rela,dataSec,{imports with size := 24*(p.imports.length+1)},
    {strings with size := (names (symList p)).length},true,first⟩,code,gp,rp,dyn.addr⟩

def blocks (l : Maps) := areas l.base ++ [l.gotPlt,l.relPlt,l.code]

def stubs (m : Mode) (us : List Use) (l : Maps) : List Write :=
  let v : Bases := ⟨l.code.addr,l.code.addr,l.gotPlt.addr,l.relPlt.addr⟩
  let f : Bases := ⟨l.code.off,l.code.off,l.gotPlt.off,l.relPlt.off⟩
  let js := (List.range m.jumps).map (fun i => (pass us).imports.length+1+i)
  let code := if l.code.size == 0 then [Write.mk f.got (octets 8 l.dynAddr)] else
    program v f l.dynAddr false false js
  let slot := l.base.got.addr + total (cells m us false)
  let stub := PltExtra.descriptor (v.plt+stubOff m) v.got slot
  [Write.mk f.got (List.replicate l.gotPlt.size 0)] ++ code ++
    (if m.lazy then [Write.mk (f.plt+stubOff m) stub] else [])

def rebuild (m : Mode) (us : List Use) (l : Maps) (o : Object) (input : ByteArray) :=
  let syms := symList (pass us)
  let erased := (blocks l).map fun s => Write.mk s.off (List.replicate s.size 165)
  let patches := us.flatMap fun u =>
    let x := assign m us (resolved us u)
    patch x.desc l.base.text (l.chosen m x.desc).got {x with use := u}
  erased ++ [Write.mk l.base.imports.off (dynsyms syms),Write.mk l.base.strings.off (names syms)] ++
    writes input o l.base [] ++ patches ++ stubs m us l

def rawJob (m : Mode) (us : List Use) (l : Maps) (disk : ByteArray) (desc : Bool) : Job :=
  let b := l.chosen m desc
  ⟨⟨disk,0,none⟩,[],[],policy b.got.addr desc,false,8,b.rela.off+24*b.first,b.first,entries m us⟩

/-- Build both runs, putting the other table in the same file before checking
the current table's physical publication. The two runs occupy disjoint ranges. -/
def job (m : Mode) (us : List Use) (l : Maps) (o : Object) (input disk : ByteArray)
    (desc : Bool) : Job :=
  let other := rawJob m us l disk (!desc)
  {rawJob m us l disk desc with before := rebuild m us l o input ++ other.ops}

def atInstruction (m : Mode) (us : List Use) (l : Maps) (img : Mixed.Image) (u : Use) :=
  let x := assign m us (resolved us u)
  matchesSite img (l.chosen m x.desc) {x with use := u}

structure Result (cfg : Runtime.Config) where
  obj : Object
  uses : List Use
  maps : Maps
  file : CheckedFile cfg

def verify (m : Mode) (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source)
    (desc : Bool) : Except String (Result cfg) := do
  let o ← Flow.Input.readObject input
  let us ← Repeated.uses input o
  let l ← checkLayout input disk o m us
  let file ← certifyFile (job m us l o input disk desc) disk cfg libs
  need (us.all (atInstruction m us l file.root)) "incorrect instruction or slot"
  return ⟨o,us,l,file⟩

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem verified {m : Mode} {input disk : ByteArray} {cfg : Runtime.Config} {libs : List Source}
    {desc : Bool} {r : Result cfg} (ok : verify m input disk cfg libs desc = .ok r) :
    Flow.Input.readObject input = .ok r.obj ∧ Repeated.uses input r.obj = .ok r.uses ∧
    checkLayout input disk r.obj m r.uses = .ok r.maps ∧
    certifyFile (job m r.uses r.maps r.obj input disk desc) disk cfg libs = .ok r.file ∧
    ∀ u ∈ r.uses, atInstruction m r.uses r.maps r.file.root u := by
  unfold verify at ok
  obtain ⟨o,ho,ok⟩ := Dir.bound ok
  obtain ⟨us,hu,ok⟩ := Dir.bound ok
  obtain ⟨l,hl,ok⟩ := Dir.bound ok
  obtain ⟨f,hf,ok⟩ := Dir.bound ok
  obtain ⟨_,test,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨ho,hu,hl,hf,List.all_eq_true.mp (passed test)⟩

open Relr.Dynamic.Runtime Emit

/-- Both mapped tables are reconstructed, and every source use in the
selected lane has the correct dynamic index, PC-relative encoding and
lowered runtime cell, also after a sequence of lazy bindings. -/
theorem publication {m : Mode} {input disk : ByteArray} {cfg : Runtime.Config} {libs : List Source}
    {desc : Bool} {r : Result cfg} (ok : verify m input disk cfg libs desc = .ok r) :
    (List.range (r.obj.rela.size/24)).map (relAt input r.obj.rela) =
        r.uses.flatMap Use.records ∧
    r.file.root.src.bytes = disk ∧
    ∃ (base : Nat) (cs : List Cell), cs ∈ r.file.group.batches ∧
      ∀ u ∈ r.uses, (resolved r.uses u).2 = desc →
        let k := resolved r.uses u
        let x := assign m r.uses k
        let l := r.maps.chosen m desc
        let pc := l.text.addr + u.field - 3
        let addr := l.got.addr + x.slot
        tlsIndex r.file.root u.name = some ((pass r.uses).imports.idxOf u.name+1) ∧
        (u.desc → number disk (l.text.off+u.field+8) 2 = (if desc then 0x10ff else 0x9066)) ∧
        (∃ p, Mapping.offsetOf r.file.root.dir.ss pc = some p ∧
          addr = ripTarget pc (number disk (p+3) 4) ∧
          number disk p 3 = (if desc then 0x058d48 else 0x058b48)) ∧
        ∃ cell, cs[base+(lane r.uses desc).idxOf k]? = some cell ∧
          lower cfg r.file.group.os r.file.group.tlsRows.reduceOption r.file.root
            (requested (x.request l.got.addr) desc) = .ok cell.action ∧
          cell.site = r.file.root.src.bias + addr ∧
          ∀ h, read (r.file.group.mem h) cell.site cell.size =
            content (relocated (mapped r.file.group.os) r.file.group.batches.flatten)
              (if cfg.policy == .noCache then [] else h) cell := by
  obtain ⟨_,decoded,_,file,all⟩ := verified ok
  obtain ⟨same,base,cs,member,lookup⟩ := certifiedFile _ _ _ _ _ file
  refine ⟨Repeated.exactInput _ _ _ decoded,same,base,cs,member,?_⟩
  intro u hit hk k x l pc addr
  have he : x.desc = desc := hk
  have mbr := (allocated m r.uses u hit).1
  change (lane r.uses (resolved r.uses u).2)[(lane r.uses (resolved r.uses u).2).idxOf k]? = some k at mbr
  rw [hk] at mbr
  have h := all u hit
  change matchesSite r.file.root (r.maps.chosen m x.desc) {x with use := u} at h
  rw [he] at h
  obtain ⟨site,call⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨index,p,hp,target,kind⟩ := actualReference _ _ _ site
  rw [same] at target kind call
  refine ⟨index,?_,⟨p,hp,target,kind⟩,?_⟩
  · intro d
    simpa [l,he,d] using call
  unfold agrees at site
  simp only [Bool.and_eq_true,decide_eq_true_eq] at site
  have safe : l.got.addr + x.slot < 2^64 := site.1.2
  have location : (expected (x.request l.got.addr)).site = addr := by
    unfold Binding.request
    split <;> simp [expected,Nat.mod_eq_of_lt safe,addr]
  obtain ⟨cell,mem,lowered,placed,eff⟩ :=
    lookup ((lane r.uses desc).idxOf k) (x.request l.got.addr) (by
      simp only [Job.rows,job,rawJob,selected,List.getElem?_map,k,mbr]
      rfl)
  rw [location] at placed
  exact ⟨cell,mem,lowered,placed,eff⟩

end Relr.Dynamic.Variant
