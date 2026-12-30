import BaldStage
import Straight
import LinkReferencePartSites

/-! The bytes of a section in the file, for Bald and for the reference. -/
namespace BaldStage
set_option linter.unusedSimpArgs false
open bald_output_apply_types LinkObjects LinkPlan LinkReference LinkResolve
open Relr.Elf Relr.Elf.Objects
variable {σ : Type} [Foreign σ]

/-- Bald's bytes of a section are those from its offset on. Its parser checks that they are in the file. -/
theorem stored_exact {data got : Aeneas.Std.Slice Aeneas.Std.U8} {h : bald_elf_abi.Shdr}
    (plain : h.sh_type.val ≠ 8 ∧ h.sh_type.val ≠ 0) (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length)
    (ran : bald_input_types.stored data h = .ok got) :
    got.val = (data.val.drop h.sh_offset.val).take h.sh_size.val ∧ got.val.length = h.sh_size.val := by
  have most := data.property
  have fits {x : Aeneas.Std.U64} (le : x.val ≤ data.val.length) : (Aeneas.Std.UScalar.cast .Usize x : Aeneas.Std.Usize).val = x.val := by
    rw [Aeneas.Std.UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have : Aeneas.Std.Usize.max < 2 ^ Aeneas.Std.UScalarTy.Usize.numBits := by
      rw [Aeneas.Std.Usize.max_def]
      have same : Aeneas.Std.Usize.numBits = Aeneas.Std.UScalarTy.Usize.numBits := by simp [Aeneas.Std.Usize.numBits]
      rw [same]
      exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    omega
  have offset := fits (x := h.sh_offset) (by omega)
  have size := fits (x := h.sh_size) (by omega)
  unfold bald_input_types.stored at ran
  obtain ⟨stop,run,wraps,sum⟩ := Straight.plusSize (Aeneas.Std.UScalar.cast .Usize h.sh_offset) (Aeneas.Std.UScalar.cast .Usize h.sh_size)
    (by rw [offset,size]; omega)
  rw [offset,size] at sum
  simp only [Aeneas.Std.bind_ok,Aeneas.Std.lift,run,wraps,Bool.false_eq_true,ite_false,Aeneas.Std.core.slice.index.Slice.index,
    Aeneas.Std.core.slice.index.SliceIndexRangeUsizeSlice.index] at ran
  split at ran
  · rename_i eq; exact absurd (by rw [eq]; rfl) plain.1
  · rename_i eq; exact absurd (by rw [eq]; rfl) plain.2
  split at ran
  swap
  · simp at ran
  have ran := (show _ = got by simpa using ran)
  have eq : got.val = (data.val.drop h.sh_offset.val).take h.sh_size.val := by
    have offset : h.sh_offset.val % 2 ^ System.Platform.numBits = h.sh_offset.val := by simpa using offset
    rw [← ran]
    simp only [Aeneas.Std.Slice.from_val,List.slice,offset,sum,Nat.add_sub_cancel_left]
  exact ⟨eq,by rw [eq,List.length_take,List.length_drop]; omega⟩

theorem byte_at (data : Aeneas.Std.Slice Aeneas.Std.U8) (k : Nat) (lt : k < data.val.length) :
    bytes (bytesOf data) k = (data.val[k]).val := by
  have inside : k < (bytesOf data).size := by simpa [bytesOf,ByteArray.size] using lt
  have small := (data.val[k]).hBounds
  unfold Relr.Elf.bytes
  rw [dite_eq_left inside]
  simp only [bytesOf,ByteArray.get,List.getElem_toArray,List.getElem_map]
  exact Nat.mod_eq_of_lt (by simpa using small)

/-- What the scan of a merged section reads is what the reference's part holds. -/
theorem part_bytes {idx : Nat} {p : Part} {data got : Aeneas.Std.Slice Aeneas.Std.U8} {h : bald_elf_abi.Shdr} {f : FileInfo}
    (from_ : Sourced idx (bytesOf data) p) (read : readInfoAs 8 1 (bytesOf data) = .ok f)
    (same : ∀ s ∈ f.sections.toList, p.block.id = s.index + LinkIndex.stride * idx → SameSection h s)
    (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length) (plain : Sharing.eligible p = true) (ran : bald_input_types.stored data h = .ok got) :
    p.block.sites.map Site.addend = (got.val.map fun b => (b.val : Int)) ∧ got.val.length = p.size ∧
      h.sh_flags.val = p.flags ∧ h.sh_entsize.val = p.stride := by
  obtain ⟨g,s,read',here,id,flags,stride,size,zero,kind,holds,_⟩ := from_.source
  rw [read] at read'
  cases read'
  have same := same s here id
  unfold Sharing.eligible at plain
  simp only [Bool.and_eq_true] at plain
  have full : p.zeroFill = false := by simpa using plain.1.1.1.1.1.1.1.2
  have literal_ : ∀ a ∈ p.block.sites, a.kind = .literal := fun a ma => by
    have := List.all_eq_true.mp plain.1.1.2 a ma
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    exact this.1
  have loaded : s.kind ≠ 8 := by rw [full] at zero; simpa using zero.symm
  obtain ⟨range,length⟩ := stored_exact (by rw [same.kind]; exact ⟨loaded,kind⟩) inside ran
  refine ⟨?_,by rw [length,same.size,size],same.flags.trans flags.symm,same.stride.trans stride.symm⟩
  rw [holds full literal_]
  rw [same.start,same.size] at inside range
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range]
    rw [length,same.size]
  · intro i a b
    have lt : i < s.size := by simpa using a
    simp only [List.getElem_map,List.getElem_range,literal,range,List.getElem_take,List.getElem_drop]
    rw [byte_at data (s.start + i) (by omega)]

/-- The bytes `[start, start+size)` of a file, one by one. -/
theorem extract_byte (b : ByteArray) {start size i : Nat} (inside : start + size ≤ b.size) (lt : i < size) :
    (b.extract start (start+size)).data[i]? = b.data[start+i]? := by
  have : start + size ≤ b.data.size := inside
  have same : b.data.size = b.size := rfl
  rw [ByteArray.data_extract,Array.getElem?_extract]
  simp [Nat.min_eq_left this,lt]
  omega

theorem same_bytes {b new : ByteArray} {s t size : Nat} (fits : s + size ≤ b.size) (fits' : t + size ≤ new.size)
    (same : new.extract t (t+size) = b.extract s (s+size)) {i : Nat} (lt : i < size) : bytes new (t+i) = bytes b (s+i) := by
  have eq := extract_byte new fits' lt
  rw [same,extract_byte b fits lt] at eq
  have one : t + i < new.data.size := by have : new.data.size = new.size := rfl; omega
  have two : s + i < b.data.size := by have : b.data.size = b.size := rfl; omega
  rw [Array.getElem?_eq_getElem two,Array.getElem?_eq_getElem one] at eq
  unfold Relr.Elf.bytes
  rw [dite_eq_left (show t + i < new.size from one),dite_eq_left (show s + i < b.size from two)]
  exact congrArg UInt8.toNat (Option.some.inj eq).symm

/-- If no relocation table of Bald's file is about the section, the part only has plain bytes. -/
theorem moved_bare {idx : Nat} {place symbol : Nat → Nat} {p : Part} {b new : ByteArray} {f g : FileInfo} {s : Relr.Elf.Objects.Section} {wrap : List ByteArray}
    (moved : Edited.Moved wrap b new f g place symbol) (read : readInfoAs 8 1 new = .ok g) (from_ : Sourced idx new p) (here : s ∈ f.sections.toList)
    (last : Edited.lasting s = true) (id : p.block.id = place s.index + LinkIndex.stride * idx)
    (alone : ∀ r ∈ f.sections.toList, r.relocations = true → r.info ≠ s.index) : ∀ a ∈ p.block.sites, a.kind = .literal ∧ a.key = none := by
  obtain ⟨g',u,read',_,id',_,_,_,_,_,_,bare⟩ := from_.source
  rw [read] at read'
  cases read'
  refine bare (List.filter_eq_nil_iff.mpr fun r mr both => ?_)
  simp only [Bool.and_eq_true,beq_iff_eq] at both
  obtain ⟨q,mq,table,info⟩ := moved.aimed r mr both.2
  exact alone q mq table (moved.own s here last _ (by rw [← info,both.1]; omega))

/-- The scan reads Bald's file and the part comes from the reference's edited copy. They still hold the same. -/
theorem moved_bytes {idx : Nat} {place symbol : Nat → Nat} {p : Part} {data got : Aeneas.Std.Slice Aeneas.Std.U8} {new : ByteArray}
    {h : bald_elf_abi.Shdr} {f g : FileInfo} {s : Relr.Elf.Objects.Section} {wrap : List ByteArray} (moved : Edited.Moved wrap (bytesOf data) new f g place symbol) (read : readInfoAs 8 1 new = .ok g)
    (from_ : Sourced idx new p) (here : s ∈ f.sections.toList) (last : Edited.lasting s = true) (id : p.block.id = place s.index + LinkIndex.stride * idx)
    (same : SameSection h s) (frame : Edited.unwinds (bytesOf data) f s = false) (group : s.kind ≠ 17)
    (alone : ∀ r ∈ f.sections.toList, r.relocations = true → r.info ≠ s.index)
    (inside : h.sh_offset.val + h.sh_size.val ≤ data.val.length) (full : p.zeroFill = false)
    (literal_ : ∀ a ∈ p.block.sites, a.kind = .literal) (ran : bald_input_types.stored data h = .ok got) :
    p.block.sites.map Site.addend = (got.val.map fun b => (b.val : Int)) ∧ got.val.length = p.size ∧
      h.sh_flags.val = p.flags ∧ h.sh_entsize.val = p.stride := by
  obtain ⟨t,there,at_,keep⟩ := moved.kept s here last
  have some_ := Edited.lasting_index (Edited.keeps_lasting keep)
  unfold Edited.keeps at keep
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,frame,group,Bool.false_eq_true,false_or,List.any_eq_true] at keep
  obtain ⟨⟨⟨⟨⟨_,kind_⟩,flags_⟩,stride_⟩,_⟩,size_,contents⟩ := keep
  have mt : t ∈ g.sections.toList := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [← eq]; exact Array.getElem_mem_toList lt
  obtain ⟨g',u,read',mu,id',flags,stride,size,zero,kind,holds,_⟩ := from_.source
  rw [read] at read'
  cases read'
  obtain rfl : t = u := Edited.read_single read mt mu (by rw [at_]; omega)
  have loaded : t.kind ≠ 8 := by rw [full] at zero; simpa using zero.symm
  have contents : new.extract t.start (t.start+t.size) = (bytesOf data).extract s.start (s.start+s.size) := by
    rcases contents with (eight | same) | ⟨_,r,mr,table,info⟩
    · exact absurd (kind_.trans eight) loaded
    · exact same
    · exact absurd info (alone r mr table)
  obtain ⟨range,length⟩ := stored_exact (by rw [same.kind,← kind_]; exact ⟨loaded,kind⟩) inside ran
  refine ⟨?_,by rw [length,same.size,size,size_],by rw [same.flags,← flags_,flags],by rw [same.stride,← stride_,stride]⟩
  rw [holds full literal_]
  rw [same.start,same.size] at inside range
  have fits := (Edited.read_shape read).2 t mt some_ loaded
  rw [size_] at fits contents
  have room : s.start + s.size ≤ (bytesOf data).size := by simpa [bytesOf,ByteArray.size] using inside
  apply List.ext_getElem
  · simp only [List.length_map,List.length_range]
    rw [length,same.size,size_]
  · intro i a b
    have lt : i < s.size := by simpa [size_] using a
    simp only [List.getElem_map,List.getElem_range,literal,range,List.getElem_take,List.getElem_drop]
    rw [same_bytes room fits contents lt,byte_at data (s.start + i) (by omega)]

/-- The part has the alignment that Bald's file gives the section, unless a script sets another one. A table of constructors has that of an address. -/
theorem moved_alignment {idx : Nat} {place symbol : Nat → Nat} {p : Part} {b new : ByteArray} {f g : FileInfo} {s : Relr.Elf.Objects.Section} {wrap : List ByteArray}
    (moved : Edited.Moved wrap b new f g place symbol) (read : readInfoAs 8 1 new = .ok g) (from_ : Sourced idx new p) (here : s ∈ f.sections.toList)
    (last : Edited.lasting s = true) (id : p.block.id = place s.index + LinkIndex.stride * idx) (frame : Edited.unwinds b f s = false)
    (plain : LinkArrays.isArray s.kind = false) (known : LinkArrays.legacy p.name = none) (own : p.inputAlignment = none) : p.alignment = Edited.alignment b s := by
  obtain ⟨t,there,at_,keep⟩ := moved.kept s here last
  have mt : t ∈ g.sections.toList := by
    obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp there
    rw [← eq]; exact Array.getElem_mem_toList lt
  obtain ⟨g',u,read',mu,id',same⟩ := from_.aligned
  rw [read] at read'
  cases read'
  obtain rfl : t = u := Edited.read_single read mt mu (by rw [at_]; omega)
  have kind : t.kind = s.kind := by
    unfold Edited.keeps at keep
    simp only [Bool.and_eq_true,beq_iff_eq] at keep
    exact keep.1.1.1.1.2
  have := same (by rw [kind]; exact plain) known
  rw [own] at this
  exact this.trans (moved.aligned s here last frame t there)

#print axioms stored_exact
#print axioms part_bytes
#print axioms moved_bytes
#print axioms moved_bare
#print axioms moved_alignment
end BaldStage
