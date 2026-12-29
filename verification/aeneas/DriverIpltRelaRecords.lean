import DriverIpltRela
import IpltRecords

/-! Compose the translated Igot.record with the ELF64 branch of
RelocationLayout::put. The recursion models enumerate and the 24-byte
cursor advance. These are not an extraction of the surrounding loop. -/
namespace DriverIpltRela
open Aeneas Aeneas.Std Result bald_iplt_table
open Relr Relr.Dynamic

def fields (r : bald_elf_abi.Rela) :=
  [r.r_offset.val, r.r_info.val, (r.r_addend.val % 2^64).toNat]

def loop (g : Igot) (i p : Nat) : List Std.U64 → Result (List Store.Write)
  | [] => ok []
  | r :: rs =>
    if h : i < 2^UScalarTy.Usize.numBits then do
      let row ← g.record (Std.Usize.ofNatCore i h) 37#u32 r
      let rest ← loop g (i+1) (p+24) rs
      ok (⟨p,serialize 8 false (fields row)⟩ :: rest)
    else fail .panic

/-- Reduce the MIR branch to the list used by records and listed.
An empty table needs no room, even on the active route. -/
theorem dispatch (g : Igot) (p : Nat) (rs : List Std.U64)
    (sec sections inDyn standalone nobits : Bool) :
    (if Flow.CfgMir.iplt sec rs.isEmpty sections inDyn standalone nobits then
      loop g 0 p rs else ok []) =
    loop g 0 p (if sec && sections && !inDyn && !standalone && !nobits then rs else []) := by
  rw [← selection,selected]
  split <;> rfl

theorem loop_exact (g : Igot) (word : g.word.val = 8) (i p : Nat) (rs : List Std.U64)
    (indices : i + rs.length ≤ 2^UScalarTy.Usize.numBits)
    (slots : g.address.val + 8*(i+rs.length) ≤ 2^64) :
    loop g i p rs = ok (Writer.stores (Emit.Mir.stores p
      (rs.zipIdx i |>.map fun (r,j) => .iplt g.address.val j r.val))) := by
  induction rs generalizing i p with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons] at indices slots
    have fits : i < 2^UScalarTy.Usize.numBits := by omega
    let j := Std.Usize.ofNatCore i fits
    have index : j.val = i := UScalar.ofNatCore_val_eq _
    have room : g.address.val + j.val*g.word.val < 2^64 := by rw [index,word]; omega
    obtain ⟨row,a,run,slot,offset,info,addend⟩ :=
      IpltRecords.record_exact g j 37#u32 r room
    obtain ⟨a',slot',addr⟩ := IpltRecords.slot_exact g j room
    obtain rfl : a = a' := by simpa using slot.symm.trans slot'
    have bytes : fields row = Emit.Mir.fields (.iplt g.address.val i r.val) := by
      rw [fields,offset,addr,index,word,info,addend]
      rfl
    rw [loop,dite_eq_left fits,run,ih (i+1) (p+24) (by omega) (by omega)]
    simp only [bind_ok,bytes,List.zipIdx_cons,List.map_cons,Emit.Mir.stores,
      Writer.stores,Emit.Mir.fields]

/-- The stores come from the translated records, including the signed
cast of each resolver. Read back the very same image as File.open. -/
theorem records (l : Layout) (g : Igot) (rs : List Std.U64) (b : ByteArray)
    (base : g.address.val = l.igot) (word : g.word.val = 8)
    (indices : rs.length ≤ 2^UScalarTy.Usize.numBits)
    (room : l.start + 24*rs.length ≤ b.size)
    (slots : l.igot + 8*rs.length ≤ 2^64) :
    ∃ ws out, loop g 0 l.start rs = ok ws ∧ ByteStore.batch b ws = some out ∧
      out.size = b.size ∧
      (∀ j, j < l.start ∨ l.start + 24*rs.length ≤ j → Elf.bytes out j = Elf.bytes b j) ∧
      ∀ i r, rs[i]? = some r →
        FileRows.row out (l.start+24*i) = some ⟨l.igot+i*8,37,0,r.val⟩ := by
  let vals := rs.map fun r => r.val
  have len : vals.length = rs.length := List.length_map _
  have same : loop g 0 l.start rs = ok (writes l vals) := by
    rw [loop_exact g word _ _ _ (by omega) (by omega),base]
    simp [writes,requests,vals,List.indexed,List.indexedFrom,List.zipIdx_map,
      Function.comp_def]
  obtain ⟨out,ok,size,frame,rows⟩ := emitted l vals b (by omega) (by omega) (by
    intro a ha
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    exact r.hBounds)
  rw [len] at frame
  refine ⟨_,out,same,ok,size,frame,?_⟩
  intro i r hit
  have raw := rows i r.val (by simp [vals,hit])
  simp only [Tls.row,Bool.and_eq_true,beq_iff_eq] at raw
  rw [FileRows.row]
  simp only [raw.1.1,raw.1.2,raw.2]
  rfl

#print axioms dispatch
#print axioms loop_exact
#print axioms records
end DriverIpltRela
