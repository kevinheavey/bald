import LinkTargetPhysical
import LinkReferenceZero

/-! STN_UNDEF is local and refers to section zero. With no address for
that section, the replacement resolver declines the edit. The full-link
projection uses zero for both address and size. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkLayout LinkObjects
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site}

theorem zero_fallback (ok : prepare r = .ok j) (host : InMemory r)
    (live : a ∈ sites j.source (oracle j.source.input))
    (reloc : a.kind ≠ .literal) (unnamed : a.key = none) :
    ∃ ms p idx b f sec pos s spelling, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ Rela b f sec pos ∧ ZeroRow b p.block.id pos a ∧
      Reads b f (number b (pos+12) 4) s spelling ∧
      SameSymbol s spelling ⟨[],0,0,0,0,0⟩ ∧
      ∀ (q : Query) (u : Use), q.bases.val[0]?.join = none →
        q.run s = Result.ok (.Err .Dropped) ∧ execute q s u = Result.ok (.error .Dropped) := by
  obtain ⟨ms,p,idx,b,f,sec,pos,archive,mem,src,real,atPos,row,zero,_⟩ :=
    zero_origin ok live reloc unnamed
  obtain ⟨s,spelling,read,same⟩ := read_row
    (host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)) real zero
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,src,atPos,row,by rwa [row.1],same,?_⟩
  intro q u miss
  have sh : s.shndx = 0#u32 := UScalar.eq_of_val_eq (same.sect.zero.mpr rfl)
  have loc : bindOf s = 0#u8 := UScalar.eq_of_val_eq same.header.1
  have tagEq : tag s = 0#u8 := UScalar.eq_of_val_eq same.header.2.1
  have ord : Ordinary s := by unfold Ordinary; rw [sh,tagEq]; decide
  have refuse := dropped (q := q) ord (.inl loc) (by rwa [sh])
  exact ⟨refuse,declined refuse u⟩

def nullTarget : _root_.bald_elf_replace_reloc.Target :=
  ⟨0#u64,0#u64,true,none,none,none,false,false,false,false,false,none,none⟩

theorem zero_fresh (ok : prepare r = .ok j) (file : Implements j l out)
    (live : a ∈ sites j.source (oracle j.source.input))
    (reloc : WordField a.kind) (unnamed : a.key = none) :
    ∃ part ∈ j.parts, part.block.id = a.owner ∧ ∀ u : Use,
      u.operand = operand l part.size a → u.buffer.val.length + 8 ≤ Std.Usize.max →
      ∃ (i : Std.Usize) (bytes : List Nat) (dst : Buffer),
        i.val = a.offset ∧
        Dispatch.Applied u.kind u.buffer i u.base u.offset nullTarget u.addend dst ∧
        bytes.length = a.kind.form.width ∧
        memory out ((atId l a.owner).address + a.offset) bytes.length = bytes.map some ∧
        dst.val.map UScalar.val = (u.buffer.val.take a.offset).map UScalar.val ++ bytes ++
          (u.buffer.val.drop (a.offset + bytes.length)).map UScalar.val := by
  obtain ⟨part,mem,id,fit,w,store,_,width,loaded⟩ := zero_store ok file live unnamed
  refine ⟨part,mem,id,?_⟩
  intro u args small
  have kind : u.kind = a.kind := congrArg Operand.kind args
  have off : u.offset.val = a.offset := congrArg Operand.offset args
  have host : u.offset.val ≤ Std.Usize.max := by
    apply Nat.le_trans _ u.buffer.length_ineq
    change u.operand.offset ≤ u.operand.size
    rw [args]
    exact Nat.le_trans (Nat.le_add_right ..) fit
  obtain ⟨i,_,idx⟩ := castPos u.offset host
  have ordinary : WordField u.kind := by rwa [kind]
  have value : (operandValue u.kind nullTarget).val = 0 := by
    unfold operandValue
    split <;> rfl
  have mir := Operand.writer u.operand ordinary.1 (operandValue u.kind nullTarget).val
  rw [args,value,store,← args,← value] at mir
  change LinkRepair.Mir.run u.kind u.file u.buffer.val.length u.base.val
    u.offset.val (operandValue u.kind nullTarget).val u.addend.val = some w at mir
  have fresh := Fresh.writer _ ordinary u.file u.buffer i u.base u.offset nullTarget u.addend idx small
  rw [mir] at fresh
  obtain ⟨dst,action,_,frame⟩ := fresh
  rw [off] at frame
  exact ⟨i,w.bytes,dst,idx.trans off,Dispatch.applied ordinary small action,width,loaded,frame⟩

end LinkReference.Binding
