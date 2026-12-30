import MachoRelocKnownExample
import MachoRelocStage

/-! The pointer of the example is filled in: `__data` points to the second string, which went to 0x100004008. -/
open Aeneas Aeneas.Std Result ControlFlow RunForward
open bald_macho_reloc hiding Site
open MachoLink (Section Symbol ObjectFile Fixup)
namespace MachoRelocFieldExample
open MachoRelocServes MachoRelocStage MachoRelocWorld MachoRelocReady MachoRelocExample MachoRelocKnownExample

def zeros : Slice Std.U8 := slice (List.replicate 8 0#u8)
def second : Symbol := file.symbols[2]!
def site : MachoLink.Reloc.Site := { address := 0x100008000, source := 16 }

theorem quiet : Table true object data := by
  have relocs : data.relocs.val = [pointer] := Slice.from_val _ _
  constructor <;> rw [relocs] <;> intro r mem <;> cases List.mem_singleton.mp mem
  · decide
  · intro out field
    obtain ⟨e,extern,he⟩ := MachoTargets.extern_is pointer
    obtain rfl : e = true := he.mpr (show pointer.r_info.val/2^27 % 2 = 1 by decide)
    obtain ⟨n,number,hn⟩ := MachoTargets.number_is pointer
    obtain rfl : n = 2#u32 := UScalar.eq_of_val_eq (hn.trans (by decide))
    obtain ⟨t,defined,ht⟩ := MachoTargets.defined_is b_
    obtain rfl : t = true := ht.mpr (by decide)
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols (UScalar.cast .Usize (2#u32 : Std.U32)) = ok b_ :=
      MachoTargets.at_slice (by rw [MachoTargets.wide]; exact (congrArg (·[2]?) symbols_).trans rfl)
    simp only [dtrace,extern,bind_ok,ite_true,number,lift,index,bald_macho_input.MachoObject.sym_name,defined]

theorem resolved : (own world 0 0#u32 2#u32 second 0).symbol 2 = some { home := .image 0x100004008 } := by
  with_unfolding_all rfl

theorem sound : Sound (own world 0 0#u32 2#u32 second 0) site zeros points 2 ⟨.address,.number 8,false⟩ { home := .image 0x100004008 } := by
  have word : MachoRelocBytes.word zeros.val points.offset points.kind.width = 0 := by
    rw [show zeros.val = List.replicate 8 0#u8 from Slice.from_val _ _]; decide
  constructor
  · rfl
  · exact resolved
  · exact ⟨fun _ => rfl,nofun,nofun,nofun,by rintro (⟨no,_⟩ | ⟨no,_⟩) <;> cases no⟩
  · intro r a h
    rw [word] at h
    have : MachoLink.Reloc.aim (own world 0 0#u32 2#u32 second 0) site points 0 = .ok (⟨.address,.number 8,false⟩,.address 0x100004008 false) := by with_unfolding_all rfl
    cases this.symm.trans h
    exact ⟨by decide,by decide⟩
  · intro _
    unfold adds; rw [word]; decide
  · nofun
  · nofun
  · intro _; trivial
  · nofun
  · nofun
  · nofun

theorem serves : Serves true context 0#u32 3#u32 object data false ⟨0x100008000#u64,16#u64⟩ zeros (MachoRelocRead.numbers held)
    (own world 0 0#u32 2#u32 second 0) site points points := by
  obtain ⟨j,s,number,named⟩ := named
  cases number
  have : s = second := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  exact symbol_serves known quiet named (MachoRelocRead.row_once rfl) (fun shared => absurd shared (by decide)) (by decide) (by decide)
    ⟨by decide,by decide,nofun,by decide⟩ rfl rfl sound rfl rfl nofun

theorem halve {a : Nat} {i : Std.I32} {ha} (h : 0 ≤ i.val ∧ i.val < 32) : (num .U32 a ha >>> i : Result Std.U32) =
    ok (num .U32 (a / 2^i.val.toNat) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha)) := by
  obtain ⟨m,run,is,-⟩ := Straight.result (UScalar.ShiftRight_IScalar_spec (num .U32 a ha) i h.1 h.2)
  rw [run]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [is,UScalar.ofNatCore_val_eq,UScalar.ofNatCore_val_eq,Nat.shiftRight_eq_div_pow]))

theorem byte {h} : num .U8 0 h = 0#u8 := rfl

theorem eight {h} : (1#usize <<< num .U8 3 h : Result Std.Usize) = ok 8#usize := by
  have wide : 32 ≤ UScalarTy.Usize.numBits := by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> omega
  obtain ⟨m,run,is,-⟩ := Straight.result (UScalar.ShiftLeft_spec (1#usize : Std.Usize) (num .U8 3 h) _ (Nat.lt_of_lt_of_le (by decide : 3 < 32) wide) rfl)
  rw [run]
  have small : 8 < 2^UScalarTy.Usize.numBits := Nat.lt_of_lt_of_le (by decide : 8 < 2^32) (Nat.pow_le_pow_right (by decide) wide)
  refine congrArg ok (UScalar.eq_of_val_eq (is.trans ?_))
  rw [show (num .U8 3 h).val = 3 from UScalar.ofNatCore_val_eq h]
  rw [UScalar.size_def]
  exact Nat.mod_eq_of_lt small
/-- The same without overflow checks. -/
theorem eight' {h} : Std.Usize.wrapping_shl 1#usize (num .U32 3 h) = 8#usize := by
  have wide : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with h | h <;> omega
  apply UScalar.eq_of_val_eq
  change ((1#usize : Std.Usize).bv <<< ((num .U32 3 h).val % System.Platform.numBits)).toNat = 8
  rw [show (num .U32 3 h).val = 3 from UScalar.ofNatCore_val_eq h,Nat.mod_eq_of_lt (by omega),BitVec.toNat_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by decide : 8 < 2^32) (Nat.pow_le_pow_right (by decide) wide))
theorem start_ : (IScalar.hcast .Usize (0#i32 : Std.I32) : Std.Usize) = 0#usize := UScalar.eq_of_val_eq (by rfl)

theorem blank {h} : core.num.I64.from_le_bytes (Array.from [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] h) = 0#i64 := by
  have : Array.from (n := 8#usize) [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] h = Array.make 8#usize [0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := by
    apply Aeneas.Std.Array.ext; simp
  rw [this]; rfl
theorem none_added : core.num.I64.wrapping_sub (core.num.I64.wrapping_add 0#i64 0#i64) (⟨0#64⟩ : Std.I64) = 0#i64 := by rfl

theorem string_moved : (0x100003ffe#u64 = bald_macho_known_addresses.UNKNOWN) = False := by rw [← blank_]; decide

/-- Bald fills in the section. -/
theorem ran : ∃ after, apply_relocs true zeros false context 0#u32 3#u32 ⟨2#u32,0#u64⟩ = ok (.Ok (),after) := by
  set_option maxRecDepth 100000 in
  forward [halve,blank,none_added,eight,eight',start_,b_,bald_macho_types.N_TYPE,bald_macho_types.N_SECT,bald_macho_types.N_ABS,bald_macho_types.N_WEAK_DEF,bald_macho_types.N_EXT,byte,SectionLink.ARCH,core.sync.atomic.AtomicBoolAlign1U8.store,Last.NONE,bald_macho_types.ARM64_RELOC_ADDEND,bald_macho_types.ARM64_RELOC_SUBTRACTOR,core.mem.take,zeros,places,string2,context,known_,string_moved,core.option.Option.map_or,Found.Address.constructor,P.Insts.CoreOpsFunctionFnOnceTupleU64Found,bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER,bald_macho_types.ARM64_RELOC_BRANCH26,object,data,pointer,slice,vec,outs]

/-- The file then has what the claim asks of the piece, which is all of the section. dyld fills the pointer in again, as the image can move. -/
theorem filled : ∃ after outs, apply_relocs true zeros false context 0#u32 3#u32 ⟨2#u32,0#u64⟩ = ok (.Ok (),after) ∧
    link.outputs default image 3 0x100008000 = .ok outs ∧ ((∀ o ∈ MachoLink.Meaning.filled outs, (o,8) ∈ [(0,8)]) →
      ∃ d, MachoLink.Meaning.patched link.pieces.all[3]!.data outs = .ok d ∧ d.size = 8 ∧
        (CoreLink.Patch.wipe (LinkBytes.bytes after.val) [(0,8)]).data = (CoreLink.Patch.wipe d [(0,8)]).data) := by
  obtain ⟨after,run⟩ := ran
  rcases section_done (arch := .arm64) (n := MachoRelocRead.numbers held) (size := 8) (fs := [points]) (ys := [points]) (out := (outs[2]?).get rfl) (base := 0x100008000#u64)
    (C := context) (o := 0#u32) (q := 3#u32) (x := object) (source := data) (routes := false) (data := zeros) (arm := true) (pl := ⟨2#u32,0#u64⟩)
    known.object rfl (by rw [sections_]; rfl) ((congrArg (·[2]?) (Slice.from_val _ _)).trans rfl) rfl searched.2.2
    (context := fun _ => own world 0 0#u32 2#u32 second 0) (site := fun _ => site) (fun _ => rfl) (.cons serves .nil) (List.pairwise_singleton _ _) with no | ⟨r,after',run',done⟩
  · rw [run] at no; simp [MachoRelocSection.Unreached] at no
  · rw [run] at run'
    cases Result.ok_injective run'
    obtain ⟨ws,done,suits⟩ := done rfl (by decide)
    have zeros_ : LinkBytes.bytes zeros.val = dataRead.data := by rw [show zeros.val = List.replicate 8 0#u8 from Slice.from_val _ _]; rfl
    have eight : (LinkBytes.bytes zeros.val).size = 8 := by rw [zeros_]; rfl
    have long : (LinkBytes.bytes after.val).size = (LinkBytes.bytes zeros.val).size := done.size
    obtain ⟨outs,made,rest⟩ := piece_stage (l := link) (seen := default) (im := image) (i := 3) (a := 0x100008000) (file := 0) (k := 0) (n := 8) (free := [(0,8)])
      (b := LinkBytes.bytes after.val) rfl (by decide) done (by rw [eight]) (by rw [zeros_]; rfl) suits rfl (by simp [points,MachoLink.Bald.starts]) (by simp [points]) nofun (by simp [points,MachoLink.Bald.starts]) (fun _ => rfl)
      (fun m y at_ => by
        match m with
        | 0 => cases at_; exact ⟨by unfold own; with_unfolding_all rfl,rfl⟩
        | _+1 => cases at_) (long.trans eight) (fun j free => by
          have := free _ (List.mem_singleton.mpr rfl)
          have none_ : (LinkBytes.bytes after.val).data.size = 8 := long.trans eight
          rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none]
          simp [MachoLink.InPlace.piece,long,eight]; omega)
    exact ⟨after,outs,run,made,rest⟩

#print axioms filled

end MachoRelocFieldExample
