import MachoRelocKnownExample
import MachoRelocStage

/-! Bald's tables have what the example's pointer asks for: `__data` points to the second string, which went to 0x100004008. -/
open Aeneas Aeneas.Std Result ControlFlow RunForward
open bald_macho_reloc hiding Site
open MachoLink (Section Symbol ObjectFile Fixup)
namespace MachoRelocFieldExample
open MachoRelocServes MachoRelocStage MachoRelocWorld MachoRelocReady MachoRelocExample MachoRelocKnownExample

def zeros : Slice Std.U8 := slice (List.replicate 16 0#u8 ++ [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8])
def second : Symbol := file.symbols[2]!
def site : MachoLink.Reloc.Site := { address := 0x100008000, source := 16 }

theorem zeros_ : zeros.val = List.replicate 16 0#u8 ++ [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := Slice.from_val _ _

/-- A record that names one of the object's own symbols. -/
theorem quiet_own {r : bald_macho_types.RelocationInfo} {i : Std.U32} {y : MachoTargets.Entry} (ext : MachoTargets.external r) (is : MachoTargets.number r = i.val)
    (at_ : object.symbols.val[i.val]? = some y) (inside : MachoTargets.type y = 7) : MachoRelocAsks.Quiet true object r := by
  intro out field
  obtain ⟨e,extern,he⟩ := MachoTargets.extern_is r
  obtain rfl : e = true := he.mpr ext
  obtain ⟨n,number,hn⟩ := MachoTargets.number_is r
  obtain rfl : n = i := UScalar.eq_of_val_eq (hn.trans is)
  obtain ⟨t,defined,ht⟩ := MachoTargets.defined_is y
  obtain rfl : t = true := ht.mpr inside
  have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols (UScalar.cast .Usize n) = ok y :=
    MachoTargets.at_slice (by rw [MachoTargets.wide]; exact at_)
  simp only [dtrace,extern,bind_ok,ite_true,number,lift,index,bald_macho_input.MachoObject.sym_name,defined]

theorem quiet : Table true object data := by
  have relocs : data.relocs.val = [pointer,lessMain,toString_,lessString,toStrings] := Slice.from_val _ _
  constructor <;> rw [relocs] <;> intro r mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem <;> rcases mem with rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact quiet_own (i := 2#u32) (by unfold MachoTargets.external; decide) (by decide) (by rw [symbols_]; rfl) (by decide)
  · exact quiet_own (i := 0#u32) (by unfold MachoTargets.external; decide) (by decide) (by rw [symbols_]; rfl) (by decide)
  · exact quiet_own (i := 2#u32) (by unfold MachoTargets.external; decide) (by decide) (by rw [symbols_]; rfl) (by decide)
  · exact quiet_own (i := 2#u32) (by unfold MachoTargets.external; decide) (by decide) (by rw [symbols_]; rfl) (by decide)
  · intro out field
    obtain ⟨e,extern,he⟩ := MachoTargets.extern_is toStrings
    obtain rfl : e = false := Bool.eq_false_iff.mpr fun h => absurd (show toStrings.r_info.val/2^27 % 2 = 1 from he.mp h) (by decide)
    simp only [dtrace,extern,bind_ok,Bool.false_eq_true,ite_false]

theorem resolved : (own world 0 0#u32 2#u32 second 0).symbol 2 = some { home := .image 0x100004008 } := by
  with_unfolding_all rfl

theorem sound : Sound (own world 0 0#u32 2#u32 second 0) site zeros points 2 ⟨.address,.number 8,false⟩ { home := .image 0x100004008 } := by
  have word : MachoRelocBytes.word zeros.val points.offset points.kind.width = 0 := by
    rw [zeros_]; decide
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

#print axioms serves

end MachoRelocFieldExample
