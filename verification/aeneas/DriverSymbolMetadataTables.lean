import DriverSymbolMetadata

/-! Sizes used by the x86-64 write caller, before section planning. -/
open Aeneas Aeneas.Std Result
namespace DriverSymbolMetadata
open DriverHeaderTail DriverProductionExtent bald_output_section_headers

variable {δ : Type} [bald_output_header_layout.Foreign δ]

/-- One worker. The data-end bound is the independent placement
condition in DriverHeaderTail.Source. All counts and both byte totals
come from the very inputs used by the dispatched metadata job. -/
theorem tablesAt (l : HeaderHandover.Layout (σ := δ)) (decode : Decode δ)
    (tail : TailLayout) (strip : Bool) (arch : tail.arch = .X86_64)
    (data : l.image.file_data_end.val ≤ 2^30)
    (few : (chunks l decode).length ≤ 16)
    (total : (decode.globalRows l.symbols.symtab.global_syms).val.1.val.length + (chunks l decode).flatten.length ≤ 16)
    (short : ∀ s ∈ (chunks l decode).flatten ++ (decode.globalRows l.symbols.symtab.global_syms).val.1.val,
      s.2.val.length < 2^26) :
    let v := (decode.globalRows l.symbols.symtab.global_syms).val.1
    let r := requestFrom l tail (read 1 decode) strip
    let t := tables r (word r.start) 24#u64
    direct 1 (chunks l decode) v = some ⟨r.locals,r.localNames,1024,r.globalNames⟩ ∧
    bald_layout_placement.sym_size r.tail.arch = ok 24#u64 ∧
    bald_output_notes.bald_arithmetic.align_up_pow2 r.dataEnd 8#u64 = ok t.symtab_off ∧
    t.symtab_off.val = r.start ∧
    t.symtab_size.val = (if strip then 0 else (1 + (chunks l decode).flatten.length + v.val.length) * 24) ∧
    t.strtab_off.val = t.symtab_off.val + t.symtab_size.val ∧
    t.strtab_size.val = (if strip then 0 else 1 + nameBytes ((chunks l decode).flatten ++ v.val)) ∧
    t.first_global.val = (if strip then 0 else 1 + (chunks l decode).flatten.length +
      (decode.globalRows l.symbols.symtab.global_syms).val.2) ∧
    t.strtab_off + t.strtab_size = ok (word r.last) ∧
    (word r.last).val = r.last ∧ r.last + 4 * r.symbols < 2^62 := by
  let r := requestFrom l tail (read 1 decode) strip
  let t := tables r (word r.start) 24#u64
  obtain ⟨made,count,_,bytes,names,symbols,index,_⟩ :=
    gather l decode tail strip 1 (by have := usize; omega) few total short
  obtain ⟨_,_,locals,_,hidden,_,_⟩ := returns l decode tail strip 1 few total
  change r.locals + r.globals ≤ 2^24 at count
  change r.localNames.sum + r.globalNames.sum ≤ 2^30 at bytes
  change r.dataEnd.val ≤ 2^30 at data
  have base : r.start < r.dataEnd.val + 8 := (RunPacking.up_spec (by decide : 0 < 8) _).2.2
  have sy : r.symbols ≤ 1 + 2^24 := by unfold Request.symbols; split <;> omega
  have ns : r.strings ≤ 1 + 2^30 := by unfold Request.strings; split <;> omega
  have bv : t.symtab_off.val = r.start := val_word (by omega)
  have sv : t.symtab_size.val = r.symbols * 24 := val_word (n := r.symbols * 24) (by omega)
  have nv : t.strtab_size.val = r.strings := val_word (by omega)
  have off : t.strtab_off.val = t.symtab_off.val + t.symtab_size.val := by
    rw [sv]
    exact val_word (n := t.symtab_off.val + r.symbols * 24) (by omega)
  have end_ : (word r.last).val = r.last := val_word (by unfold Request.last; omega)
  have first : t.first_global.val = r.first :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt index)
  refine ⟨made,?_,aligned r.dataEnd (by omega),bv,sv.trans symbols,off,nv.trans names,?_,?_,end_,?_⟩
  · change bald_layout_placement.sym_size tail.arch = _
    simp [arch,bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit]
  · change t.first_global.val = _
    rw [first,Request.first,locals,hidden]; rfl
  · change t.strtab_off + t.strtab_size = ok (word r.last)
    obtain ⟨x,add,_,val⟩ := Straight.plus64 t.strtab_off t.strtab_size
      (by rw [off,bv,sv,nv,Std.U64.max_eq]; omega)
    rw [add]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val,off,bv,sv,nv,end_]; rfl
  · change r.last + 4 * r.symbols < _
    unfold Request.last
    omega

#print axioms tablesAt
end DriverSymbolMetadata
