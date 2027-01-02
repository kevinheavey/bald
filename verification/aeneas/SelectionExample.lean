import SelectedSections
import MarkerTable
import RunForward

/-! `__start_aa` selects section 1 of a file with three sections: section 0 has the name too but isn't loaded, and section 2 has another name. -/
open Aeneas Aeneas.Std Result bald_gc_start_stop RunForward
namespace SelectionExample

local instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
local instance : Calls Unit := ⟨fun _ => ok (.new _),fun s _ => ok s⟩

def header (name_ : Std.U32) (flags : Std.U64) : bald_elf_abi.Shdr := ⟨name_,1#u32,flags,0#u64,0#u64,0#u64,0#u32,0#u32,0#u64,0#u64⟩
def headers : List bald_elf_abi.Shdr := [header 0#u32 0#u64,header 0#u32 2#u64,header 2#u32 2#u64]
/-- `aa` is at 0 and `b` at 2. -/
def file : bald_input_types.ObjectFile :=
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,.from headers (by simp [headers]; scalar_tac),
    .from [97#u8,97#u8,98#u8] (by simp; scalar_tac),.new _,.new _,.new _,0#usize,none,(),.new _,(),0#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.from [(3#u32 : Std.U32),3#u32,2#u32] (by simp; scalar_tac),.from [(0#u8 : Std.U8),1#u8,1#u8] (by simp; scalar_tac),
    0#u64,(),0#u64,false,(),false,false,false,false,.new _,.new _,.new _,none⟩
def wanted : selection.Wanted Unit := ⟨fun _ text => ok (if text.val = [97#u8,97#u8] then some 7#u32 else none),fun _ _ => ok ()⟩

theorem shifted {a n : Nat} {ha h} (low : n < 64) : (num .U64 a ha <<< num .Usize n h : Result Std.U64) = ok (num .U64 (a*2^n % 2^64) (Nat.mod_lt _ (by decide))) := by
  change UScalar.shiftLeft (num .U64 a ha) _ = _
  simp only [UScalar.shiftLeft,UScalar.ofNatCore_val_eq,UScalarTy.numBits,low,ite_true]
  refine congrArg ok (UScalar.eq_of_val_eq ?_)
  rw [UScalar.ofNatCore_val_eq]
  show ((num .U64 a ha).bv <<< n).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  show (num .U64 a ha).val * 2^n % 2^64 = _
  rw [UScalar.ofNatCore_val_eq]

theorem ran : ∃ s s' s'', selection.Selection.start wanted file () false 4#u64 = ok s ∧ s.advance wanted file () = ok (some (1#usize,7#u32),s') ∧
    s'.advance wanted file () = ok (none,s'') := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  rotate_left 3
  · set_option maxRecDepth 100000 in
    forward [shifted,file,headers,header,wanted,selection.AHEAD,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_LINK_ORDER,bald_section_class.SectionClass.ALLOC]
    rfl
  · set_option maxRecDepth 100000 in
    forward [shifted,file,headers,header,wanted,selection.AHEAD,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_LINK_ORDER,bald_section_class.SectionClass.ALLOC]
    rfl
  · set_option maxRecDepth 100000 in
    forward [shifted,file,headers,header,wanted,selection.AHEAD,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_LINK_ORDER,bald_section_class.SectionClass.ALLOC]
    rfl
theorem names_ : (∃ x, bald_input_types.ObjectFile.section_name_at file 0#usize = ok x ∧ x.val = [97#u8,97#u8]) ∧
    (∃ x, bald_input_types.ObjectFile.section_name_at file 1#usize = ok x ∧ x.val = [97#u8,97#u8]) ∧ ∃ x, bald_input_types.ObjectFile.section_name_at file 2#usize = ok x ∧ x.val = [98#u8] := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [shifted,file,headers,header,wanted,selection.AHEAD,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_LINK_ORDER,bald_section_class.SectionClass.ALLOC]
    rfl
  · simp
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [shifted,file,headers,header,wanted,selection.AHEAD,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_LINK_ORDER,bald_section_class.SectionClass.ALLOC]
    rfl
  · simp
  rotate_left
  · set_option maxRecDepth 100000 in
    forward [shifted,file,headers,header,wanted,selection.AHEAD,bald_elf_types.SHF_ALLOC,bald_elf_types.SHF_LINK_ORDER,bald_section_class.SectionClass.ALLOC]
    rfl
  · simp
theorem name_of {i : Std.Usize} {text} (run : bald_input_types.ObjectFile.section_name_at file i = ok text) :
    i.val = 0 ∧ text.val = [97#u8,97#u8] ∨ i.val = 1 ∧ text.val = [97#u8,97#u8] ∨ i.val = 2 ∧ text.val = [98#u8] := by
  obtain ⟨⟨x,x_,xs⟩,⟨y,y_,ys⟩,z,z_,zs⟩ := names_
  have low : i.val < 3 := by
    by_contra high
    have none_ : Slice.index_usize file.sections i = fail .arrayOutOfBounds := by
      unfold Slice.index_usize
      rw [Slice.getElem?_Usize_eq,List.getElem?_eq_none (by simp [file,headers]; omega)]
    unfold bald_input_types.ObjectFile.section_name_at at run
    rw [none_] at run
    simp at run
  have is : i = 0#usize ∨ i = 1#usize ∨ i = 2#usize := by
    rcases (by omega : i.val = 0 ∨ i.val = 1 ∨ i.val = 2) with h | h | h
    · exact .inl (UScalar.eq_of_val_eq (by simpa using h))
    · exact .inr (.inl (UScalar.eq_of_val_eq (by simpa using h)))
    · exact .inr (.inr (UScalar.eq_of_val_eq (by simpa using h)))
  rcases is with rfl | rfl | rfl
  · exact .inl ⟨rfl,by rw [← ok_injective (x_.symm.trans run)]; exact xs⟩
  · exact .inr (.inl ⟨rfl,by rw [← ok_injective (y_.symm.trans run)]; exact ys⟩)
  · exact .inr (.inr ⟨rfl,by rw [← ok_injective (z_.symm.trans run)]; exact zs⟩)
theorem tables : SelectedSections.Tables wanted file () 4#u64 where
  length i l text at_ other run := by
    rcases name_of run with ⟨h,is⟩ | ⟨h,is⟩ | ⟨h,is⟩ <;> rw [h] at at_ <;> rw [is] <;> simp [file] at at_ <;> subst at_ <;> rfl
  loaded i c h hc hh := by
    rcases i with _ | _ | _ | i <;> simp [file,headers] at hc hh <;> subst hc hh <;> decide
  wanted text n h := by
    have h := ok_injective h
    split at h
    · rename_i is; rw [is]; decide
    · cases h

/-- **The walk finds section 1 only.** -/
theorem selected : ∃ s, selection.Selection.start wanted file () false 4#u64 = ok s ∧ SelectedSections.Walk wanted file () s [(1#usize,7#u32)] ∧
    SelectedSections.Picks wanted file () false 1#usize 7#u32 := by
  obtain ⟨s,s',s'',run,one,two⟩ := ran
  have walk : SelectedSections.Walk wanted file () s [(1#usize,7#u32)] := .more one (.last two)
  exact ⟨s,run,walk,(((SelectedSections.chosen wanted file () false 4#u64 (by simp [file,headers]; scalar_tac) tables run walk).2 1#usize 7#u32).mp (by simp)).2⟩

/-! ### Names of markers -/

def a : Slice Std.U8 := .from [97#u8] (by simp; scalar_tac)
def b : Slice Std.U8 := .from [98#u8] (by simp; scalar_tac)
def names : Names := ⟨.from [a,b] (by simp; scalar_tac),⟨[(a,0#u32),(b,1#u32)]⟩⟩
theorem differ : a ≠ b := fun h => by have := congrArg Slice.val h; simp [a,b] at this
theorem in_order : DefinedMarker.Numbered names := by
  intro q k
  by_cases ha : q = a
  · subst ha
    simp only [names,List.find?_cons,decide_true,Option.map_some,Option.some.injEq,alloc.vec.Vec.from_val]
    constructor
    · rintro rfl; rfl
    · intro h
      rcases e : k.val with _ | _ | n <;> rw [e] at h <;> simp at h
      · exact UScalar.eq_of_val_eq (by simpa using e.symm)
      · exact absurd h.symm differ
  · by_cases hb : q = b
    · subst hb
      simp only [names,List.find?_cons,decide_false,ha,decide_true,Option.map_some,Option.some.injEq,alloc.vec.Vec.from_val]
      constructor
      · rintro rfl; rfl
      · intro h
        rcases e : k.val with _ | _ | n <;> rw [e] at h <;> simp at h
        · exact absurd h differ
        · exact UScalar.eq_of_val_eq (by simpa using e.symm)
    · simp only [names,List.find?_cons,List.find?_nil,ha,hb,decide_false,Option.map_none,alloc.vec.Vec.from_val]
      refine iff_of_false (by simp) fun h => ?_
      rcases List.mem_pair.mp (List.mem_of_getElem? h) with h | h
      · exact ha h
      · exact hb h
/-- The second name has number 1. -/
theorem numbered : Names.Insts.Bald_gc_start_stopSelectionWanted.number names b = ok (some 1#u32) := by
  obtain ⟨r,run,is⟩ := DefinedMarker.number_exact names in_order b
  rw [run,(is 1#u32).mpr (by simp [names])]

def resolution : bald_resolve_types.Resolution :=
  ⟨.new _,.new _,.new _,(),.new _,.new _,.new _,⟨.new _,none⟩,.new _,.new _,.new _,.new _,false,false,.new _,0#usize,.new _,.new _,.new _,.new _,.new _,
    .new _,.new _,.new _,.Resolved,⟨[]⟩,none,⟨[]⟩,⟨[]⟩,none,none,.new _,.new _,none,none,.new _⟩
theorem itself : bald_resolve_types.Resolution.start_stop_section resolution a = ok a := DefinedMarker.plain resolution (by simp [resolution]) a

#print axioms selected
#print axioms numbered
#print axioms itself
end SelectionExample
