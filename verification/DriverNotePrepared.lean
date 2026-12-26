import DriverFinishWriter

/-! Recover the dedicated build-ID request from a little-endian ELF64 directory.
The spelling is compared at the string table bytes, so two different sh_name
offsets for the same name count as a collision. -/
namespace DriverNotePrepared
open Relr Relr.Elf LinkFinish DriverFinish

abbrev elf64 : Format := ⟨8,false⟩

/-- The static ELF section reader, before the finish pass builds its rows. -/
def entry (b : ByteArray) (i : Nat) :=
  elf64.readSection b i (elf64.sections b + elf64.section_*i)

def stop (b : ByteArray) := (stringsOf b).start + (stringsOf b).size

def spelling (b : ByteArray) (i len : Nat) :=
  b.extract (nameOf b i) (nameOf b i + len)

/-- Lengths exclude the terminating zero. Entry zero has no name. -/
structure Directory (b : ByteArray) (len : Nat → Nat) : Prop where
  format : Format.of b = elf64
  header : 64 ≤ b.size ∧
    (List.range 6).all (fun i => bytes b i == ((elf64.ident[i]?).getD 0).toNat) = true ∧
    elf64.number b (elf64.header-10) 2 = 56 ∧ elf64.number b (elf64.header-6) 2 = 64
  table : 0 < elf64.sectionCount b ∧ 64 ≤ elf64.sections b ∧
    elf64.sections b + 64 * elf64.sectionCount b ≤ b.size
  strings : stop b ≤ b.size
  names : ∀ i : Fin (elf64.sectionCount b), 0 < i.val →
    nameOf b i + len i < stop b ∧
    (∀ j : Fin (len i), b.get! (nameOf b i + j.val) ≠ 0) ∧ b.get! (nameOf b i + len i) = 0
  programs : (elf64.programs b).1 + 56 * (elf64.programs b).2 ≤ b.size ∧
    (LinkFinish.programs b).all (fun p => p.offset + p.filesz ≤ b.size) = true
  null : (entry b 0).flags = 0
  bounds : ∀ i : Fin (elf64.sectionCount b), (entry b i).kind ≠ 8 →
    (entry b i).start + (entry b i).size ≤ b.size

variable {b : ByteArray} {len : Nat → Nat} {k : Nat} {n : Note}

theorem Directory.ends (d : Directory b len) (i : Nat) (pos : 0 < i) (lt : i < elf64.sectionCount b) :
    Ends b (nameOf b i) (stop b) (len i) := by
  obtain ⟨inside,letters,last⟩ := d.names ⟨i,lt⟩ pos
  exact ⟨inside,fun j h => letters ⟨j,h⟩,last⟩

theorem Directory.readable (d : Directory b len) : Readable b := by
  constructor
  · rw [d.format]; exact d.header
  · rw [d.format]; exact d.table
  · exact d.strings
  · rw [d.format]
    exact fun i pos lt => ⟨_,d.ends i pos lt⟩
  · rw [d.format]
    exact ⟨d.programs.1,fun p mem => of_decide_eq_true (List.all_eq_true.mp d.programs.2 p mem)⟩
  · unfold fileEnd rowOf
    rw [d.format]
    intro i lt _
    split
    · exact Nat.zero_le _
    next h => exact d.bounds ⟨i,lt⟩ (fun eq => h (beq_iff_eq.mpr eq))

/-- A single allocated occurrence, including collisions with non-NOTE sections. -/
abbrev Unique (b : ByteArray) (len : Nat → Nat) (k : Nat) : Prop :=
  ∀ i : Fin (elf64.sectionCount b), (entry b i).flags &&& 2 ≠ 0 →
    spelling b i (len i) = LinkEdit.ascii idName → i.val = k

/-- Raw little-endian length words at the front of the emitted note. -/
abbrev Lengths (b : ByteArray) (off width : Nat) : Prop :=
  Store.read (bytes b) off 4 = octets 4 4 ∧ Store.read (bytes b) (off+4) 4 = octets 4 width

theorem prepared (d : Directory b len) (pos : 0 < k) (lt : k < elf64.sectionCount b)
    (alloc : (entry b k).flags &&& 2 ≠ 0) (named : spelling b k (len k) = LinkEdit.ascii idName)
    (unique : Unique b len k) (kind : (entry b k).kind = 7)
    (offset : (entry b k).start = n.offset) (first : n.ownStart = 0)
    (size : (entry b k).size = 16 + n.payload.size) (small : n.payload.size < 256^4)
    (head : Lengths b n.offset n.payload.size) : Prepared b (some n) := by
  obtain ⟨x,read,file,_,count,each⟩ := d.readable.read
  rw [d.format] at count each
  obtain ⟨nm,row,text⟩ := each k lt
  have name := (text pos _ (d.ends k pos lt)).trans named
  refine ⟨x,k,rowOf b k nm,read,file,row,?_,name,?_,?_,?_,first,?_,?_,?_,?_⟩
  · unfold Row.allocated rowOf
    rw [d.format]
    exact bne_iff_ne.mpr alloc
  · intro i a s
    have ilt : i.val < elf64.sectionCount b := count ▸ i.isLt
    obtain ⟨str,atRow,spelt⟩ := each i ilt
    rw [Array.getElem?_eq_getElem i.isLt] at atRow
    rw [Option.some.inj atRow] at a s
    unfold Row.allocated rowOf at a
    rw [d.format] at a
    have flags : (entry b i).flags &&& 2 ≠ 0 := bne_iff_ne.mp a
    have positive : 0 < i.val := Nat.pos_of_ne_zero fun z => by
      rw [z,d.null] at flags
      exact flags rfl
    exact unique ⟨i,ilt⟩ flags ((spelt positive _ (d.ends i positive ilt)).symm.trans s)
  · unfold rowOf; rw [d.format]; exact kind
  · unfold rowOf; rw [d.format]; exact offset
  · unfold rowOf; rw [d.format]; exact size
  · unfold rowOf; rw [d.format]
    exact d.bounds ⟨k,lt⟩ (by change (entry b k).kind ≠ 8; rw [kind]; decide)
  · unfold rowOf; rw [d.format]
    change value (Store.read (bytes b) (entry b k).start 4) = _
    rw [offset,head.1,octetsValue _ _ (by decide)]
  · unfold rowOf; rw [d.format]
    change value (Store.read (bytes b) ((entry b k).start+4) 4) = _
    rw [offset,head.2,octetsValue _ _ small]

/-- Only the first eight bytes of the synthetic note are needed. In particular
the old descriptor bytes need not be zero. -/
theorem lengths_of_note {off width : Nat}
    (prefixBytes : Store.read (bytes b) off 8 = ((idNote width).data.toList.take 8).map UInt8.toNat) :
    Lengths b off width := by
  have splitRead : Store.read (bytes b) off 8 =
      Store.read (bytes b) off 4 ++ Store.read (bytes b) (off+4) 4 := by
    simp [Store.read,List.range_succ,Nat.add_assoc]
  have words : ((idNote width).data.toList.take 8).map UInt8.toNat =
      octets 4 4 ++ octets 4 width := by
    rw [note_list]
    simp [List.take_succ_cons,octets,Nat.toUInt8]
  rw [splitRead,words] at prefixBytes
  exact List.append_inj prefixBytes (by simp [octets])

/-- Construct the request from a dedicated output section whose extent and
header come from the synthetic note. The section itself determines the offset. -/
theorem fromNote (d : Directory b len) (pos : 0 < k) (lt : k < elf64.sectionCount b)
    (alloc : (entry b k).flags &&& 2 ≠ 0) (named : spelling b k (len k) = LinkEdit.ascii idName)
    (unique : Unique b len k) (kind : (entry b k).kind = 7)
    (payload : ByteArray) (small : payload.size < 256^4)
    (size : (entry b k).size = (idNote payload.size).size)
    (prefixBytes : Store.read (bytes b) (entry b k).start 8 =
      ((idNote payload.size).data.toList.take 8).map UInt8.toNat) :
    Prepared b (some ⟨(entry b k).start,0,payload⟩) := by
  refine prepared d pos lt alloc named unique kind rfl rfl ?_ small (lengths_of_note prefixBytes)
  rw [size]
  change (idNote payload.size).data.size = 16 + payload.size
  rw [← Array.length_toList,note_list]
  simp; omega

#print axioms lengths_of_note
#print axioms fromNote
#print axioms Directory.readable
#print axioms prepared
end DriverNotePrepared
