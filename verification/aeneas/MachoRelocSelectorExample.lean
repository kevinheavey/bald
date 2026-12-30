import MachoRelocOwnExample

/-! A call of `_objc_msgSend$go`, the stub that calls `_objc_msgSend` with a selector. The linker makes it, and it went to 0x10000e000. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Fixup)
namespace MachoRelocSelectorExample
open MachoRelocReady MachoRelocExample MachoRelocKnownExample MachoRelocFieldExample MachoRelocOwnExample MachoRelocServes MachoRelocStage MachoRelocWorld MachoRelocRuns MachoRelocFilled RunForward

def goCall : bald_macho_types.RelocationInfo := ⟨0#i32,0x2d000003#u32⟩
def goText : MachoTargets.Sect := { text with relocs := vec [goCall] }
def goes_ : Fixup := ⟨0,⟨2,4,true,none⟩,.symbol 3,0⟩
def fourth : MachoLink.Symbol := file.symbols[3]!

theorem go_called : bald_macho_names.ObjectNames.get context.object_names ⟨0#u32,3#u32⟩ = ok 3#u32 := by
  set_option maxRecDepth 100000 in
  forward [context,slice,vec]

theorem go_named : MachoRelocReady.Named context world 0#u32 0 object 3#u32 3 go_ 3#u32 file fourth := by
  obtain ⟨j,s,number,named⟩ : ∃ j s, held.number 3 = some j ∧ MachoRelocReady.Named context world 0#u32 0 object 3#u32 j go_ 3#u32 file s := by
    refine MachoRelocRead.named_read (parts := parts) cuts means chosen (by rw [context_objects]; rfl) rfl rfl
      (by rw [symbols_]; rfl) (by decide) go_called fun j s number at_ => ?_
    cases number
    cases at_
    exact ⟨rfl,by decide,fun no => absurd no (by decide),fun no => absurd no (by decide),fun no => absurd no (by decide),fun _ _ _ _ no => absurd no (by decide),
      fun weak => absurd weak (by unfold MachoTargets.weak; decide),fun no => no⟩
  cases number
  have : s = fourth := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  exact named

theorem go_quiet : Table true object goText := by
  have relocs : goText.relocs.val = [goCall] := Slice.from_val _ _
  constructor <;> rw [relocs] <;> intro r mem <;> cases List.mem_singleton.mp mem
  · decide
  · intro out field
    obtain ⟨e,extern,he⟩ := MachoTargets.extern_is goCall
    obtain rfl : e = true := he.mpr (show goCall.r_info.val/2^27 % 2 = 1 by decide)
    obtain ⟨n,number,hn⟩ := MachoTargets.number_is goCall
    obtain rfl : n = 3#u32 := UScalar.eq_of_val_eq (hn.trans (by decide))
    obtain ⟨t,defined,ht⟩ := MachoTargets.defined_is go_
    obtain rfl : t = false := Bool.eq_false_iff.mpr fun h => absurd (ht.mp h) (by decide)
    obtain ⟨a,absolute,ha⟩ := MachoTargets.absolute_is go_
    obtain rfl : a = false := Bool.eq_false_iff.mpr fun h => absurd (ha.mp h) (by decide)
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols (UScalar.cast .Usize (3#u32 : Std.U32)) = ok go_ :=
      MachoTargets.at_slice (by rw [MachoTargets.wide]; exact (congrArg (·[3]?) symbols_).trans rfl)
    simp only [dtrace,extern,bind_ok,ite_true,number,lift,index,bald_macho_input.MachoObject.sym_name,defined,absolute,Bool.false_eq_true,ite_false]
    forward [object,slice,contents]

/-- Bald's table has the stub's address. -/
theorem passes : MachoRelocStub.Passes context world := by
  intro id t is
  by_cases three : id = 3#u32
  · subst three
    refine ⟨0x10000e000#u64,by rw [go_is]; rfl,by unfold MachoRelocNames.Low; decide,no_entry _,?_⟩
    rintro h i offset b ⟨f,k,a,made_,rfl,s,mem,_,at_k,at_a⟩ of_ there
    cases made_
    cases List.mem_singleton.mp mem
    cases at_k
    cases at_a
    cases (show link.pieces.locate link.job.resolved 1 0 0 = some (4,0) by with_unfolding_all rfl).symm.trans of_
    cases there
    rfl
  · exfalso
    by_cases two : id = 2#u32
    · subst two; cases is
    · by_cases one : id = 1#u32
      · subst one; cases is
      · by_cases zero : id = 0#u32
        · subst zero; cases is
        · have : world.text id = "" := by simp [world,zero,one,two,three]
          rw [this] at is
          cases is

theorem go_resolved : (own world 0 0#u32 3#u32 fourth 0).symbol 3 = some { home := .image 0x10000e000 } := by
  have shared (via : Option String) : link.shared (.global "_objc_msgSend$go") via = false := by
    cases via <;> simp [MachoLink.Meaning.Link.shared,MachoLink.Job.shared,chosen_go]
  change link.resolve image _ _ (link.job.resolved.referent 0 3) _ = _
  rw [show link.job.resolved.referent 0 3 = link.job.resolved.named "_objc_msgSend$go" from rfl,named_go]
  unfold MachoLink.Meaning.Link.resolve
  rw [home_go,shared]
  with_unfolding_all rfl

theorem go_sound : Sound (own world 0 0#u32 3#u32 fourth 0) branch code goes_ 3 ⟨.call,.branch,false⟩ { home := .image 0x10000e000 } := by
  have word : MachoRelocBytes.word code.val goes_.offset goes_.kind.width = 0x94000000 := by
    rw [show code.val = [0#u8,0#u8,0#u8,0x94#u8,0xc0#u8,3#u8,0x5f#u8,0xd6#u8] from Slice.from_val _ _]; decide
  constructor
  · rfl
  · exact go_resolved
  · exact ⟨fun _ => rfl,nofun,nofun,nofun,by rintro (⟨no,_⟩ | ⟨no,_⟩) <;> cases no⟩
  · intro r a h
    rw [word] at h
    have : MachoLink.Reloc.aim (own world 0 0#u32 3#u32 fourth 0) branch goes_ 0x94000000 = .ok (⟨.call,.branch,false⟩,.address 0x10000e000 false) := by
      have placed : (own world 0 0#u32 3#u32 fourth 0).place (.symbol 3) 0 = .ok 0x10000e000 := by
        unfold MachoLink.Reloc.Context.place
        simp only [go_resolved]
        with_unfolding_all rfl
      simp only [MachoLink.Reloc.aim,goes_,go_resolved]
      change (do let v ← (own world 0 0#u32 3#u32 fourth 0).place (.symbol 3) 0; pure (_,MachoLink.Reloc.Aim.address v false)) = _
      rw [placed]; rfl
    cases this.symm.trans h
    exact ⟨by decide,by decide⟩
  · nofun
  · nofun
  · nofun
  · intro _
    change MachoRelocArm64.Suits .branch (BitVec.ofNat 32 (MachoRelocBytes.word code.val goes_.offset goes_.kind.width))
    rw [word]
    show MachoLink.Reloc.isBranch (BitVec.ofNat 32 0x94000000) = true
    decide
  · nofun
  · nofun
  · nofun

/-- The call reaches the stub, without a thunk. -/
theorem selector : Serves true context 0#u32 0#u32 object goText false ⟨0x100004000#u64,0#u64⟩ code (MachoRelocRead.numbers held)
    (own world 0 0#u32 3#u32 fourth 0) branch goes_ goes_ :=
  selector_serves (i := 3#u32) known go_quiet go_named (MachoRelocRead.row_once rfl) passes (by decide) rfl (by decide) rfl (by decide) (by decide)
    ⟨by decide,by decide,nofun,by decide⟩ rfl rfl go_sound rfl (fun _ _ _ _ _ => ⟨fun _ _ => rfl,nofun⟩)

#print axioms selector

end MachoRelocSelectorExample
