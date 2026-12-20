import IndexedList
import DynFlowFile

/-! ELF64 input relocations, layout of imported TLS slots, signed RIP
displacements and descriptor relaxation. The checker runs before any
inspection of the emitted TLS relocations or instructions. -/
namespace Relr.Dynamic.Flow.Input
open Elf Store

structure Section where
  idx : Nat
  kind : Nat
  addr : Nat
  off : Nat
  size : Nat
  link : Nat
  info : Nat
  stride : Nat
  name : NameBytes

def Section.table (s : Section) : Table := ⟨s.addr,s.off,s.size⟩

def string (s : String) := s.toUTF8.data.toList.map UInt8.toNat

def sectionAt (b : ByteArray) (strs : Table) (i : Nat) : Except String Section := do
  let p := number b 40 8 + i*64
  let u := number b
  let name ← Dir.nameAt b strs (u p 4)
  need (u (p+4) 4 == 8 || u (p+24) 8 + u (p+32) 8 ≤ b.size) "section outside file"
  return ⟨i,u (p+4) 4,u (p+16) 8,u (p+24) 8,u (p+32) 8,u (p+40) 4,u (p+44) 4,u (p+56) 8,name⟩

def sections (b : ByteArray) (rel : Bool) : Except String (List Section) := do
  let u := number b
  let n := u 60 2
  let idx := u 62 2
  need (b.size ≥ 64 && u 0 4 == 0x464c457f && u 4 3 == 0x010102 &&
    u 18 2 == 62 && u 20 4 == 1 && u 52 2 == 64 && u 58 2 == 64 &&
    (if rel then u 16 2 == 1 else [2,3].contains (u 16 2)) &&
    idx > 0 && idx < n && u 40 8 ≥ 64 && u 40 8 + n*64 ≤ b.size) "invalid ELF section table"
  let p := u 40 8 + idx*64
  let strs : Table := ⟨0,u (p+24) 8,u (p+32) 8⟩
  need (u (p+4) 4 == 3 && strs.offset + strs.size ≤ b.size) "invalid section names"
  (List.range n).mapM (sectionAt b strs)

def find (ss : List Section) (name : String) (kind : Nat) : Except String Section := do
  let [s] := ss.filter fun s => s.name == string name | throw s!"expected unique {name}"
  need (s.kind == kind) s!"wrong type for {name}"
  return s

structure Object where
  text : Section
  rela : Section
  syms : Section
  names : Section

def readObject (b : ByteArray) : Except String Object := do
  let ss ← sections b true
  let text ← find ss ".text" 1
  let rela ← find ss ".rela.text" 4
  let syms ← find ss ".symtab" 2
  let names ← find ss ".strtab" 3
  need (rela.link == syms.idx && rela.info == text.idx && syms.link == names.idx &&
    rela.stride == 24 && syms.stride == 24 && rela.size%24 == 0 && syms.size%24 == 0)
    "invalid ET_REL linkage"
  return ⟨text,rela,syms,names⟩

structure Rel where
  offset : Nat
  kind : Nat
  sym : Nat
  addend : Nat
  deriving DecidableEq

def relAt (b : ByteArray) (s : Section) (i : Nat) : Rel :=
  let p := s.off + i*24
  ⟨number b p 8,number b (p+8) 4,number b (p+12) 4,number b (p+16) 8⟩

structure Use where
  field : Nat
  index : Nat
  name : NameBytes
  desc : Bool

def Use.records (u : Use) : List Rel :=
  let r : Rel := ⟨u.field,if u.desc then 34 else 22,u.index,2^64-4⟩
  if u.desc then [r,⟨u.field+8,35,u.index,0⟩] else [r]

def decode (b : ByteArray) (o : Object) (r : Rel) : Except String Use := do
  let sym := o.syms.off + r.sym*24
  let p := o.text.off + r.offset
  let desc := r.kind == 34
  need (r.sym > 0 && (r.sym+1)*24 ≤ o.syms.size && number b (sym+4) 1 == 22 &&
    number b (sym+5) 1 == 0 && number b (sym+6) 2 == 0 && number b (sym+8) 8 == 0)
    "expected imported global TLS symbol"
  need (r.offset ≥ 3 && r.offset+4 ≤ o.text.size && number b p 4 == 0 &&
    number b (p-3) 3 == (if desc then 0x058d48 else 0x058b48) &&
    (!desc || (r.offset+10 ≤ o.text.size && number b (p+8) 2 == 0x10ff)))
    "unexpected TLS instruction"
  let name ← Dir.nameAt b o.names.table (number b sym 4)
  need (!name.isEmpty) "empty TLS name"
  return ⟨r.offset,r.sym,name,desc⟩

def uses (b : ByteArray) (o : Object) : Except String (List Use) := do
  let rs := (List.range (o.rela.size/24)).map (relAt b o.rela)
  let us ← (rs.filter fun r => r.kind != 35).mapM (decode b o)
  need (rs == us.flatMap Use.records) "wrong TLS kind, addend or descriptor call pairing"
  need (decide (us.map Use.name).Nodup && !us.isEmpty) "expected one use per TLS name"
  return us

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem symbolInput (b : ByteArray) (o : Object) (r : Rel) (u : Use)
    (ok : decode b o r = .ok u) :
    u.field = r.offset ∧ u.index = r.sym ∧ u.desc = (r.kind == 34) ∧
    let p := o.syms.off + u.index*24
    (u.index+1)*24 ≤ o.syms.size ∧ number b (p+4) 1 = 22 ∧ number b (p+6) 2 = 0 ∧
    Dir.StringAt b o.names.table (number b p 4) u.name ∧
    3 ≤ u.field ∧ u.field+4 ≤ o.text.size ∧
    number b (o.text.off+u.field-3) 3 = (if u.desc then 0x058d48 else 0x058b48) := by
  unfold decode at ok
  obtain ⟨_,hs,ok⟩ := Dir.bound ok
  obtain ⟨_,hp,ok⟩ := Dir.bound ok
  obtain ⟨name,hn,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  have a := passed hs
  have c := passed hp
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a c
  exact ⟨rfl,rfl,rfl,a.1.1.1.1.2,a.1.1.1.2,a.1.2,Dir.name_sound hn,
    c.1.1.1.1,c.1.1.1.2,by simpa using c.1.2⟩

theorem exactInput (b : ByteArray) (o : Object) (us : List Use) (ok : uses b o = .ok us) :
    (List.range (o.rela.size/24)).map (relAt b o.rela) = us.flatMap Use.records ∧
    (us.map Use.name).Nodup := by
  unfold uses at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,records,ok⟩ := Dir.bound ok
  obtain ⟨_,names,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨eq_of_beq (passed records),of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (passed names)).1⟩

def width (shared : Bool) (u : Use) := if shared && u.desc then 16 else 8

def extent (shared : Bool) : List Use → Nat
  | [] => 0
  | u :: us => width shared u + extent shared us

structure Binding where
  use : Use
  slot : Nat
  sym : Nat
  desc : Bool

def assign (shared : Bool) (us : List Use) : List Binding :=
  us.indexed.map fun (i,u) => ⟨u,extent shared (us.take i),i+1,shared && u.desc⟩

theorem allocated (shared : Bool) (us : List Use) (i : Nat) (u : Use)
    (h : us[i]? = some u) :
    (assign shared us)[i]? =
      some ⟨u,extent shared (us.take i),i+1,shared && u.desc⟩ := by
  simp [assign,List.indexed, List.getElem?_indexedFrom, Nat.zero_add,h]

theorem bounded (shared : Bool) (us : List Use) (i : Nat) (u : Use)
    (h : us[i]? = some u) :
    extent shared (us.take i) + width shared u ≤ extent shared us := by
  induction us generalizing i with
  | nil => simp at h
  | cons v vs ih =>
    cases i with
    | zero => simp at h; subst u; simp [extent]
    | succ i =>
      have tail := ih i (by simpa using h)
      simp only [List.take_succ_cons,extent]
      omega

def Binding.entry (a : Binding) : Entry :=
  ⟨if a.desc then .desc else .tp,a.slot,true,1,a.sym,0,0,false,false⟩

def Binding.request (a : Binding) (got : Nat) : Emit.Request :=
  if a.desc then .desc got a.slot a.sym else .tp got a.slot a.sym 0

def config (got : Nat) (shared : Bool) : Cfg := ⟨got,0,false,true,shared,false,false⟩

theorem chosen (shared : Bool) (got : Nat) (xs : List Binding) :
    plan (config got shared) (xs.map Binding.entry) =
      ⟨xs.map (fun a => a.request got),false⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have head : spec (config got shared) x.entry = one (x.request got) := by
      cases h : x.desc <;> simp [config,spec,Binding.entry,Binding.request,h,external]
    simp [plan,head,one,ih]

def patch (shared : Bool) (text got : Section) (a : Binding) : List Write :=
  let f := a.use.field
  let displacement := got.addr + a.slot - (text.addr+f+4)
  let disp := Write.mk (text.off+f) (octets 4 displacement)
  if !shared && a.use.desc then
    [⟨text.off+f-2,[0x8b]⟩,disp,⟨text.off+f+8,[0x66,0x90]⟩]
  else [disp]

/-- In this layout the GOT follows the references. Its distance is a
positive signed 32-bit displacement from the next instruction. -/
theorem displacement (text got slot field : Nat)
    (start : 3 ≤ field) (order : text+field+4 ≤ got+slot)
    (reach : got+slot < text+field+4 + 2^31) (endAddr : got+slot < 2^64) :
    let d := got+slot - (text+field+4)
    d < 2^31 ∧ readWords 4 false 1 (octets 4 d) = [d] ∧
    ripTarget (text+field-3) d = got+slot := by
  dsimp only
  refine ⟨by omega,?_,?_⟩
  · simpa [serialize,Relr.order] using
      (readSerialized 4 false [got+slot-(text+field+4)] (by simp; omega))
  · unfold ripTarget
    rw [ite_eq_left (by omega),show text+field-3+7+(got+slot-(text+field+4)) + 2^64 - 0 =
      (got+slot) + 2^64 by omega,Nat.add_mod_right,Nat.mod_eq_of_lt endAddr]

def names (us : List Use) : List Nat := 0 :: us.flatMap fun u => u.name ++ [0]

def symBytes (p : Nat) : List Use → List Nat
  | [] => []
  | u :: us => octets 4 p ++ (22 :: List.replicate 19 0) ++ symBytes (p+u.name.length+1) us

def dynsyms (us : List Use) : List Nat := List.replicate 24 0 ++ symBytes 1 us

theorem dynsymSize (us : List Use) : (dynsyms us).length = 24*(us.length+1) := by
  have width (p : Nat) : (symBytes p us).length = 24*us.length := by
    induction us generalizing p with
    | nil => rfl
    | cons u us ih =>
      have four : (octets 4 p).length = 4 := by simp [octets]
      simp [symBytes,four,ih]
      omega
  simp [dynsyms,width]
  omega

structure Layout where
  text : Section
  got : Section
  rela : Section
  dataSec : Section
  imports : Section
  strings : Section
  shared : Bool
  first : Nat

def align (n : Nat) := (n+4095)/4096*4096

def layOut (input disk : ByteArray) (o : Object) (us : List Use) : Except String Layout := do
  let ss ← sections disk false
  let text ← find ss ".text" 1
  let got ← find ss ".got" 1
  let rela ← find ss ".rela.dyn" 4
  let dyn ← find ss ".dynamic" 6
  let dataSec ← find ss ".data" 1
  let imports ← find ss ".dynsym" 11
  let strings ← find ss ".dynstr" 3
  let shared := number disk 16 2 == 3
  let base := if shared then 0 else 0x200000
  let ins ← sections input true
  let dataIn ← find ins ".data" 1
  let first := if dataIn.size == 0 then 0 else 1
  if first == 1 then
    let dr ← find ins ".rela.data" 4
    let r := relAt input dr 0
    let p := o.syms.off + r.sym*24
    need (shared && dr.link == o.syms.idx && dr.info == dataIn.idx && dr.size == 24 &&
      dr.stride == 24 && r.offset == 0 && r.kind == 1 && r.addend == 0 &&
      (r.sym+1)*24 ≤ o.syms.size && number input (p+4) 1 == 3 &&
      number input (p+6) 2 == dataIn.idx && number input (p+8) 8 == 0 &&
      dataIn.size == 8 && number input dataIn.off 8 == 0) "expected self-relative pointer"
  let relaOff := (strings.off + strings.size + 7)/8 * 8
  need (imports.stride == 24 && imports.link == strings.idx && rela.link == imports.idx &&
    imports.size ≥ 24*(us.length+1) && strings.size ≥ (names us).length &&
    imports.off + imports.size == strings.off && rela.off == relaOff)
    "wrong imported symbol layout"
  let textOff := align (relaOff + 24*(us.length+first))
  let dynOff := align (textOff + o.text.size)
  let gotOff := dynOff + dyn.size
  need (text.off == textOff && text.addr == base+textOff && text.size == o.text.size &&
    dyn.off == dynOff && dyn.addr == base+dynOff &&
    got.off == gotOff && got.addr == base+gotOff && got.size == extent shared us &&
    dataIn.size == dataSec.size && got.off+got.size ≤ dataSec.off &&
    rela.size == 24*(first+us.length) && rela.stride == 24 && rela.addr == base+rela.off)
    "wrong TLS section layout"
  return ⟨text,got,rela,dataSec,{imports with size := 24*(us.length+1)},
    {strings with size := (names us).length},shared,first⟩

def writes (input : ByteArray) (o : Object) (l : Layout) (xs : List Binding) : List Write :=
  let code := Write.mk l.text.off (read (bytes input) o.text.off o.text.size)
  let zero := Write.mk l.got.off (List.replicate l.got.size 0)
  let pre := if l.first == 1 then
    [Write.mk l.rela.off (serialize 8 false [l.dataSec.addr,8,l.dataSec.addr]),
      Write.mk l.dataSec.off (octets 8 l.dataSec.addr)] else []
  [zero,code] ++ xs.flatMap (patch l.shared l.text l.got) ++ pre

def job (input disk : ByteArray) (o : Object) (l : Layout) (us : List Use) : Job :=
  let xs := assign l.shared us
  let erase := [l.text,l.rela,l.got,l.dataSec,l.imports,l.strings].map fun s => Write.mk s.off (List.replicate s.size 165)
  let src : Source := ⟨disk,0,if l.shared then none else some [1]⟩
  let symbols := [Write.mk l.imports.off (dynsyms us),Write.mk l.strings.off (names us)]
  ⟨src,erase ++ (symbols ++ writes input o l xs),[],config l.got.addr l.shared,false,8,
    l.rela.off+24*l.first,l.first,xs.map Binding.entry⟩

def agrees (img : Mixed.Image) (l : Layout) (x : Binding) : Bool :=
  let next := l.text.addr + x.use.field + 4
  let target := l.got.addr + x.slot
  let pc := l.text.addr + x.use.field - 3
  next ≤ target && target < next + 2^31 && target < 2^64 &&
    (reference img l.got.addr pc x.use.name).any fun e =>
      e.sym == x.sym && e.kind == x.entry.kind && e.slot == x.slot

structure Result (cfg : Runtime.Config) where
  source : Object
  layout : Layout
  inputUses : List Use
  file : CheckedFile cfg

def verify (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source) :
    Except String (Result cfg) := do
  let o ← readObject input
  let us ← uses input o
  let l ← layOut input disk o us
  let f ← certifyFile (job input disk o l us) disk cfg libs
  need ((assign l.shared us).all (agrees f.root l)) "mismatched linked instruction or symbol"
  return ⟨o,l,us,f⟩

theorem verified (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source)
    (r : Result cfg) (ok : verify input disk cfg libs = .ok r) :
    readObject input = .ok r.source ∧ uses input r.source = .ok r.inputUses ∧
    layOut input disk r.source r.inputUses = .ok r.layout ∧
    certifyFile (job input disk r.source r.layout r.inputUses) disk cfg libs = .ok r.file ∧
    ∀ x ∈ assign r.layout.shared r.inputUses, agrees r.file.root r.layout x := by
  unfold verify at ok
  obtain ⟨o,ho,ok⟩ := Dir.bound ok
  obtain ⟨us,hu,ok⟩ := Dir.bound ok
  obtain ⟨l,hl,ok⟩ := Dir.bound ok
  obtain ⟨f,hf,ok⟩ := Dir.bound ok
  obtain ⟨_,test,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨ho,hu,hl,hf,List.all_eq_true.mp (passed test)⟩

theorem actualReference (img : Mixed.Image) (l : Layout) (x : Binding) (ok : agrees img l x) :
    let pc := l.text.addr + x.use.field - 3
    tlsIndex img x.use.name = some x.sym ∧
    ∃ p, Mapping.offsetOf img.dir.ss pc = some p ∧
      l.got.addr + x.slot = ripTarget pc (number img.src.bytes (p+3) 4) ∧
      number img.src.bytes p 3 = (if x.desc then 0x058d48 else 0x058b48) := by
  unfold agrees at ok
  dsimp only at ok
  have someRef := (Bool.and_eq_true _ _ |>.mp ok).2
  cases hr : reference img l.got.addr (l.text.addr+x.use.field-3) x.use.name with
  | none => simp [hr] at someRef
  | some e =>
    simp [hr] at someRef
    obtain ⟨⟨sym,k⟩,slot⟩ := someRef
    obtain ⟨index,_,p,loc,_,_,target,kind⟩ := referenceSound _ _ _ _ _ hr
    rw [sym] at index
    rw [slot] at target
    refine ⟨index,p,loc,target,?_⟩
    cases hx : x.desc <;> simp [Binding.entry,hx] at k <;> simp [k] at kind <;> exact kind

open Relr.Dynamic.Runtime Emit in
/-- One accepted consumer gives an exact input relocation stream, a
byte-identical output and the action and effect of every assigned slot. -/
theorem publication (input disk : ByteArray) (cfg : Config) (libs : List Source)
    (r : Result cfg) (ok : verify input disk cfg libs = .ok r) :
    (List.range (r.source.rela.size/24)).map (relAt input r.source.rela) =
        r.inputUses.flatMap Use.records ∧
    r.file.root.src.bytes = disk ∧
    ∃ (base : Nat) (cs : List Cell), cs ∈ r.file.group.batches ∧
      ∀ (i : Nat) (u : Use), r.inputUses[i]? = some u →
        let slot := extent r.layout.shared (r.inputUses.take i)
        let x : Binding := ⟨u,slot,i+1,r.layout.shared && u.desc⟩
        let req := x.request r.layout.got.addr
        ∃ cell, cs[base+i]? = some cell ∧
          lower cfg r.file.group.os r.file.group.tlsRows.reduceOption r.file.root
            (requested req false) = .ok cell.action ∧
          cell.site = r.file.root.src.bias + (expected req).site ∧
          ∀ h, read (r.file.group.mem h) cell.site cell.size =
            content (relocated (mapped r.file.group.os) r.file.group.batches.flatten)
              (if cfg.policy == .noCache then [] else h) cell := by
  obtain ⟨_,decoded,_,file,_⟩ := verified _ _ _ _ _ ok
  obtain ⟨same,base,cs,member,lookup⟩ := certifiedFile _ _ _ _ _ file
  refine ⟨(exactInput _ _ _ decoded).1,same,base,cs,member,?_⟩
  intro i u hit
  dsimp only
  apply lookup
  simp only [Job.rows,job,chosen,List.getElem?_map,allocated _ _ _ _ hit]
  rfl


private theorem origin (b : ByteArray) (o : Object) (us : List Use)
    (ok : uses b o = .ok us) (i : Nat) (u : Use) (hit : us[i]? = some u) :
    ∃ k, k < o.rela.size/24 ∧ decode b o (relAt b o.rela k) = .ok u := by
  unfold uses at ok
  obtain ⟨xs,mapped,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  let rs := ((List.range (o.rela.size/24)).map (relAt b o.rela)).filter fun r => r.kind != 35
  obtain ⟨len,each⟩ := Dir.mapped mapped
  have h : i < rs.length := len ▸ (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨y,hy,f⟩ := each i _ (List.getElem?_eq_getElem h)
  rw [hit] at hy
  cases hy
  have hx : rs[i] ∈ rs := List.getElem_mem h
  obtain ⟨row,_⟩ := List.mem_filter.mp hx
  obtain ⟨k,hk,e⟩ := List.mem_map.mp row
  exact ⟨k,List.mem_range.mp hk,e.symm ▸ f⟩

/-- Connect a physical input symbol and displacement field to the unique
output name, linked instruction, and address of the assigned GOT slot. -/
theorem provenance (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source)
    (r : Result cfg) (ok : verify input disk cfg libs = .ok r)
    (i : Nat) (u : Use) (hit : r.inputUses[i]? = some u) :
    let slot := extent r.layout.shared (r.inputUses.take i)
    let pc := r.layout.text.addr + u.field - 3
    let sym := r.source.syms.off + u.index*24
    Dir.StringAt input r.source.names.table (number input sym 4) u.name ∧
    number input (sym+4) 1 = 22 ∧ number input (sym+6) 2 = 0 ∧
    number input (r.source.text.off+u.field-3) 3 = (if u.desc then 0x058d48 else 0x058b48) ∧
    tlsIndex r.file.root u.name = some (i+1) ∧
    ∃ p, Mapping.offsetOf r.file.root.dir.ss pc = some p ∧
      r.layout.got.addr + slot = ripTarget pc (number disk (p+3) 4) ∧
      number disk p 3 = (if r.layout.shared && u.desc then 0x058d48 else 0x058b48) := by
  obtain ⟨_,read,_,file,all⟩ := verified _ _ _ _ _ ok
  obtain ⟨k,_,decoded⟩ := origin _ _ _ read i u hit
  obtain ⟨_,_,_,_,ty,undef,name,_,_,op⟩ := symbolInput _ _ _ _ decoded
  have h := allocated r.layout.shared _ _ _ hit
  have agree := all _ (List.mem_iff_getElem?.mpr ⟨i,h⟩)
  obtain ⟨index,p,address,target,kind⟩ := actualReference _ _ _ agree
  have same := (certifiedFile _ _ _ _ _ file).1
  rw [same] at target kind
  exact ⟨name,ty,undef,op,index,p,address,target,kind⟩


/-- For fixed section boundaries the regenerated payloads supply
no initial values to the writer, even for writes that overlap each other. -/
theorem independent (input a b left right : ByteArray) (o : Object) (l : Layout) (us : List Use)
    (size : a.size = b.size)
    (rest : ∀ i, (∀ s ∈ [l.text,l.rela,l.got,l.dataSec,l.imports,l.strings], i < s.off ∨ s.off+s.size ≤ i) →
      bytes a i = bytes b i)
    (ha : Relr.ByteStore.batch a (job input a o l us).ops = some left)
    (hb : Relr.ByteStore.batch b (job input b o l us).ops = some right) :
    left.size = right.size ∧ bytes left = bytes right := by
  obtain ⟨ls,le⟩ := Relr.ByteStore.batchExact _ _ _ ha
  obtain ⟨rs,re⟩ := Relr.ByteStore.batchExact _ _ _ hb
  have ops : (job input a o l us).ops = (job input b o l us).ops := by
    simp only [Job.ops,Job.actual,job,size]
  refine ⟨ls.trans (size.trans rs.symm),?_⟩
  rw [le,re,ops]
  funext i
  rw [last_byte,last_byte]
  cases h : (events i (job input b o l us).ops).getLast? with
  | some v => rfl
  | none =>
    have empty := List.getLast?_eq_none_iff.mp h
    have misses := List.filterMap_eq_nil_iff.mp empty
    apply rest
    intro s hs
    have member : Write.mk s.off (List.replicate s.size 165) ∈ (job input b o l us).ops :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩))
    simpa using (miss _ _).mp (misses _ member)

end Relr.Dynamic.Flow.Input
