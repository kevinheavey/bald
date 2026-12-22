import LinkTargetPatch

/-! Put the two physical readers and the retained image scan together.
The only mutable input is a section buffer of the original length,
which may already include disjoint edits from earlier relocations. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

/-- Run the generated reader at a real RELA record. Look up the input
symbol by its r_sym, scan the output for the same spelling, compute the
target, install it at that index and use Rela::resolve to select the
arguments for apply. -/
noncomputable def patchAt (b : ByteArray) (f : FileInfo) (out : ByteArray)
    (relas : Bytes) (off : Std.Usize) (buffer : Buffer) (base : Std.U64) (exec : Bool) :
    Result (Option LinkRepair.Extracted.Reply) := do
  let recd ← bald_elf_replace_elf.Rela.impl.read relas off
  match recd with
  | none => ok none
  | some row =>
    let sym ← rowAt b f row.sym.val
    match sym with
    | none => ok none
    | some (s,spelling) =>
      if size : f.symbols.size ≤ Std.Usize.max then
        patchRecord size row (staticImage out spelling) s buffer base exec
      else fail .maximumSizeExceeded

variable {r : Request} {j : Job} {out : ByteArray} {a : Site} {k : Nat}

theorem base_fits {l} (file : Implements j l out) {p : Part} (m : p ∈ j.parts) :
    (atId l p.block.id).address < 2^47 := by
  have bound := file.1.extent m
  omega

/-- The static harness consumes exactly the input field and produces
the bytes read through PT_LOAD in the reference executable when
the writer preserves the raw relocation offset. -/
theorem patch_bytes (ready : prepare r = .ok j) (file : Executable j out) (host : InMemory r)
    (fits : out.size ≤ Std.Usize.max) (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) (ext : external k) (sizeOk : 4 ≤ a.kind.form.width) :
    ∃ ms p idx b f sec pos s spelling, ∃ (t : Section) (h : t.size ≤ Std.Usize.max)
        (off : Std.Usize) (addr : Std.U64),
      r.members = .ok ms ∧ p ∈ j.parts ∧ Origin (r.regular ++ ms) p idx b f sec ∧
      t ∈ f.sections.toList ∧ t.kind = 4 ∧ t.link = f.table ∧ t.info = sec.index ∧
      pos = t.start + off.val ∧ off.val % 24 = 0 ∧
      Reads b f (number b (pos+12) 4) s spelling ∧ key (spelling.val.map UScalar.val) = k ∧
      addr.val = (atId (layout j) a.owner).address ∧
      ∀ buffer : Buffer, LinkLegacy.reversed b f sec = false →
        s.shndx ≠ 65521#u32 → buffer.val.length = sec.size →
        buffer.val.length + 8 ≤ Std.Usize.max →
        let result := patchAt b f out (table b t h) off buffer addr (sec.flags &&& 4 != 0)
        if s.shndx = 65522#u32 then result = ok none else
        ∃ (dst : Buffer) (bytes : List Nat), result =
            ok (some (.Ok none,dst)) ∧
          bytes.length = a.kind.form.width ∧ memory out (addr.val + a.offset) bytes.length = bytes.map some ∧
          dst.val.map UScalar.val = (buffer.val.take a.offset).map UScalar.val ++ bytes ++
            (buffer.val.drop (a.offset + bytes.length)).map UScalar.val := by
  obtain ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,src,row,read,nm,owner,index,offset,kind,add,agree⟩ :=
    scan_bytes ready file host fits live named ext
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
  obtain ⟨raw,⟨t,member,ty,link,info,_,_,_,h,off,align,atPos,run⟩,idxEq,codeEq,offEq,addEq⟩ :=
    read_record size src.2.1 row
  have bound := base_fits (implements file (supported ready)) mem
  rw [← owner] at bound
  let addr : Std.U64 := scalar (atId (layout j) a.owner).address
  have addrEq : addr.val = (atId (layout j) a.owner).address := by
    change (BitVec.ofNat 64 (atId (layout j) a.owner).address).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,t,h,off,addr,archive,mem,src,member,ty,link,info,
    atPos,align,read,nm.symm,addrEq,?_⟩
  intro buffer plain normal len room
  simp [LinkLegacy.destination,plain] at offset
  have extent := (tables src.2.1).symbol_bytes
  have small : f.symbols.size ≤ Std.Usize.max := by omega
  have valid : raw.sym.val < f.symbols.size := by
    rwa [idxEq]
  dsimp only
  split
  · rename_i sh
    simp only [patchAt,run,bind_ok,idxEq,read.rowAt_ok,dite_eq_left small,patchRecord,common sh]
  rename_i storage
  let u : Use := ⟨a.kind,(atId (layout j) a.owner).file,buffer,addr,raw.offset,raw.addend,
    sec.flags &&& 4 != 0,fun _ => weakTarget,staticMode⟩
  have args : u.operand = operand (layout j) p.size a := by
    simp only [Use.operand,u,operand,addrEq,len,src.2.2.2.2.1,offEq,offset,addEq,add]
  obtain ⟨i,bytes,computed,dst,_,selected,store,_,width,loaded,frame⟩ :=
    agree u normal storage sizeOk args rfl (fun _ => rfl) room
  refine ⟨dst,bytes,?_,width,by rw [addrEq];exact loaded,frame⟩
  simp only [patchAt,run,bind_ok,idxEq,read.rowAt_ok,dite_eq_left small]
  exact patch_slot (q := staticImage out spelling) (s := s) (row := raw) (u := u)
    (t := computed) (dst := dst) small valid rfl (codeEq.trans (decode_code kind).symm) rfl rfl selected store

end LinkReference.Binding
