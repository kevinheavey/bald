import MachoRelocFieldExample
import MachoRelocPairReady
import MachoRelocSource

/-! More fields of the example's link: a call through a thunk, a pointer to a place in a section, and what a difference would take away. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Fixup)
namespace MachoRelocOwnExample
open MachoRelocReady MachoRelocExample MachoRelocKnownExample MachoRelocFieldExample MachoRelocServes MachoRelocStage MachoRelocWorld MachoRelocRuns MachoRelocFilled RunForward

theorem checked : MachoRelocShape.Checked .arm64 8 points :=
  MachoRelocShape.fold_checked (before := .nothing) (fun _ => trivial) searched.2.2 _ (List.mem_singleton.mpr rfl)

/-- Bald takes the pointer's record, and no thunk is asked for. -/
theorem taken : SectionLink.Insts.Bald_macho_reloc_fieldSectionLinkSiteError.check (⟨context,0#u32,3#u32⟩ : SectionLink true) pointer = ok (.Ok ()) ∧
    MachoLink.InPlace.through (MachoRelocKinds.turn fun _ => 0) (own world 0 0#u32 2#u32 second 0) site points dataRead.data =
      MachoLink.Reloc.apply (own world 0 0#u32 2#u32 second 0) site points dataRead.data := by
  refine ⟨MachoRelocEnds.check_total known.object (by rw [sections_]; rfl) (show pointer.r_info.val/2^27 % 2 = 1 by decide),MachoRelocFilled.through_plain ?_⟩
  intro r h
  cases (show some _ = some r from h)
  nofun

theorem symbol_away : MachoRelocPairReady.Away context 0#u32 pointer (own world 0 0#u32 2#u32 second 0) (.symbol 2) := by
  obtain ⟨j,s,number,named⟩ := named
  cases number
  have : s = second := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  exact MachoRelocPairReady.away_symbol known named (fun shared => absurd shared (by decide)) (show pointer.r_info.val/2^27 % 2 = 1 by decide) (by decide) resolved
    nofun rfl rfl (by with_unfolding_all rfl)

/-- The table of known addresses says the same of the object's own symbol. -/
theorem own_known : ∃ a, bald_macho_known_addresses.KnownAddresses.own_target known_ context.objects context.object_names 0#u32 pointer = ok a ∧
    ∀ u, a = some u → bald_macho_reloc_target.own_reloc_target (MachoRelocLookups.targets context) 0#u32 pointer = ok (.Ok u) := by
  obtain ⟨j,s,number,named⟩ := named
  exact MachoKnown.known_own (MachoKnownTables.tells filled_ lies_) named.row (by decide) (show pointer.r_info.val/2^27 % 2 = 1 by decide) (by decide)

/-- A record that names the section of strings, by its first piece. -/
def strings_ : bald_macho_types.RelocationInfo := ⟨0#i32,0x06000002#u32⟩
theorem section_away : MachoRelocPairReady.Away context 0#u32 strings_ (own world 0 0#u32 2#u32 second 0) (.section_ 1) := by
  exact MachoRelocPairReady.away_section (k := 1#u32) (p := string1) known (by rw [sections_]; rfl) (starts_ (q := 1#u32) ⟨1#u32,2#u64⟩ _ (by decide) rfl rfl (by decide))
    (show ¬strings_.r_info.val/2^27 % 2 = 1 by decide) (by decide) rfl (by with_unfolding_all rfl)

/-! ### The call, which a thunk passes on -/

def code : Slice Std.U8 := slice [0#u8,0#u8,0#u8,0x94#u8,0xc0#u8,3#u8,0x5f#u8,0xd6#u8]
def first : MachoLink.Symbol := file.symbols[1]!
def branch : MachoLink.Reloc.Site := { address := 0x100004000, source := 0 }

theorem f_called : bald_macho_names.ObjectNames.get context.object_names ⟨0#u32,1#u32⟩ = ok 2#u32 := by
  set_option maxRecDepth 100000 in
  forward [context,slice,vec]

theorem f_named : MachoRelocReady.Named context world 0#u32 0 object 1#u32 1 f_ 2#u32 file first := by
  obtain ⟨j,s,number,named⟩ : ∃ j s, held.number 1 = some j ∧ MachoRelocReady.Named context world 0#u32 0 object 1#u32 j f_ 2#u32 file s := by
    refine MachoRelocRead.named_read (parts := parts) cuts means chosen (by rw [context_objects]; rfl) rfl rfl
      (by rw [symbols_]; rfl) (by decide) f_called fun j s number at_ => ?_
    cases number
    cases at_
    exact ⟨rfl,by decide,fun no => absurd no (by decide),fun no => absurd no (by decide),fun no => absurd no (by decide),fun _ _ _ _ no => absurd no (by decide),
      fun weak => absurd weak (by unfold MachoTargets.weak; decide),fun no => no⟩
  cases number
  have : s = first := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  exact named

theorem f_quiet : Table true object text := by
  have relocs : text.relocs.val = [call] := Slice.from_val _ _
  constructor <;> rw [relocs] <;> intro r mem <;> cases List.mem_singleton.mp mem
  · decide
  · intro out field
    obtain ⟨e,extern,he⟩ := MachoTargets.extern_is call
    obtain rfl : e = true := he.mpr (show call.r_info.val/2^27 % 2 = 1 by decide)
    obtain ⟨n,number,hn⟩ := MachoTargets.number_is call
    obtain rfl : n = 1#u32 := UScalar.eq_of_val_eq (hn.trans (by decide))
    obtain ⟨t,defined,ht⟩ := MachoTargets.defined_is f_
    obtain rfl : t = false := Bool.eq_false_iff.mpr fun h => absurd (ht.mp h) (by decide)
    obtain ⟨a,absolute,ha⟩ := MachoTargets.absolute_is f_
    obtain rfl : a = false := Bool.eq_false_iff.mpr fun h => absurd (ha.mp h) (by decide)
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) object.symbols (UScalar.cast .Usize (1#u32 : Std.U32)) = ok f_ :=
      MachoTargets.at_slice (by rw [MachoTargets.wide]; exact (congrArg (·[1]?) symbols_).trans rfl)
    simp only [dtrace,extern,bind_ok,ite_true,number,lift,index,bald_macho_input.MachoObject.sym_name,defined,absolute,Bool.false_eq_true,ite_false]
    forward [object,slice,contents]

theorem f_resolved : (own world 0 0#u32 1#u32 first 0).symbol 1 = some { home := .outside, stub := some 0x10000c000 } := by
  have shared (via : Option String) : link.shared (.global "_f") via = false := by
    cases via <;> simp [MachoLink.Meaning.Link.shared,MachoLink.Job.shared,chosen_f]
  change link.resolve image _ _ (link.job.resolved.referent 0 1) _ = _
  rw [show link.job.resolved.referent 0 1 = link.job.resolved.named "_f" from rfl,named_f]
  unfold MachoLink.Meaning.Link.resolve
  rw [home_f,shared]
  rfl

theorem f_sound : Sound (own world 0 0#u32 1#u32 first 0) branch code calls 1 ⟨.call,.branch,false⟩ { home := .outside, stub := some 0x10000c000 } := by
  have word : MachoRelocBytes.word code.val calls.offset calls.kind.width = 0x94000000 := by
    rw [show code.val = [0#u8,0#u8,0#u8,0x94#u8,0xc0#u8,3#u8,0x5f#u8,0xd6#u8] from Slice.from_val _ _]; decide
  constructor
  · rfl
  · exact f_resolved
  · exact ⟨fun _ => rfl,fun _ _ => rfl,nofun,nofun,by rintro (⟨no,_⟩ | ⟨no,_⟩) <;> cases no⟩
  · intro r a h
    rw [word] at h
    have : MachoLink.Reloc.aim (own world 0 0#u32 1#u32 first 0) branch calls 0x94000000 = .ok (⟨.call,.branch,false⟩,.address 0x10000c000 false) := by
      simp only [MachoLink.Reloc.aim,calls,f_resolved]; rfl
    cases this.symm.trans h
    exact ⟨by decide,by decide⟩
  · nofun
  · nofun
  · nofun
  · intro _
    change MachoRelocArm64.Suits .branch (BitVec.ofNat 32 (MachoRelocBytes.word code.val calls.offset calls.kind.width))
    rw [word]
    show MachoLink.Reloc.isBranch (BitVec.ofNat 32 0x94000000) = true
    decide
  · nofun
  · nofun
  · nofun

theorem thunk : Serves true context 0#u32 0#u32 object text true ⟨0x100004000#u64,0#u64⟩ code (MachoRelocRead.numbers held)
    (here world 0 (stubbed (world.given.choice (MachoLink.Bald.key first 0 1)) 0x10000d000) 0) branch calls calls := by
  exact thunk_serves (via := fun _ => 0x10000d000) (i := 1#u32) known f_quiet f_named (MachoRelocRead.row_once rfl) (fun _ _ => nofun) (by decide) nofun
    ⟨by decide,by decide,nofun,by decide⟩ rfl rfl f_sound rfl rfl rfl rfl (v := 0x10000d000) (fun _ _ => rfl) (fun _ _ _ _ => ⟨nofun,fun _ t w is => by cases is; rfl⟩)

/-! ### A pointer to a place in a section: address 9 of the object, the end of the first string -/

def nine : Slice Std.U8 := slice [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8]
def other : MachoTargets.Sect := { data with relocs := vec [strings_] }
def leads : Fixup := ⟨0,⟨0,8,false,none⟩,.section_ 1,0⟩

theorem other_quiet : Table true object other := by
  have relocs : other.relocs.val = [strings_] := Slice.from_val _ _
  constructor <;> rw [relocs] <;> intro r mem <;> cases List.mem_singleton.mp mem
  · decide
  · intro out field
    obtain ⟨e,extern,he⟩ := MachoTargets.extern_is strings_
    obtain rfl : e = false := Bool.eq_false_iff.mpr fun h => absurd (show strings_.r_info.val/2^27 % 2 = 1 from he.mp h) (by decide)
    simp only [dtrace,extern,bind_ok,Bool.false_eq_true,ite_false]

theorem section_ : Serves true context 0#u32 3#u32 object other false ⟨0x100008000#u64,16#u64⟩ nine (MachoRelocRead.numbers held)
    (here world 0 {} 0) site leads leads := by
  have bytes_ : nine.val = [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := Slice.from_val _ _
  have word : MachoRelocBytes.word nine.val 0 8 = 9 := by rw [bytes_]; decide
  exact section_serves (k := 1#u32) (p := string1) (r := ⟨.address,.number 8,false⟩) known other_quiet (by decide) (by decide) ⟨by decide,by decide,nofun,by decide⟩ rfl rfl
    (by rw [sections_]; rfl) (starts_ (q := 1#u32) ⟨1#u32,2#u64⟩ _ (by decide) rfl rfl (by decide))
    ⟨rfl,fun _ => by
      change -2^63 ≤ MachoLink.Reloc.implicit .arm64 0 (.number 8) (MachoRelocBytes.word nine.val 0 8)+0 ∧ MachoLink.Reloc.implicit .arm64 0 (.number 8) (MachoRelocBytes.word nine.val 0 8)+0 < 2^63
      rw [word]; decide,nofun⟩ rfl rfl (by decide) rfl
    ⟨by decide,fun stored held a asks => by
      change CoreLink.field (LinkBytes.bytes nine.val) 0 8 = .ok stored at held
      rw [bytes_] at held
      cases (show CoreLink.field _ 0 8 = .ok 9 from rfl).symm.trans held
      obtain rfl : a = 9 := asks.2
      exact ⟨by decide,strings.own 1 string1 (by rw [sections_]; rfl) (by decide) 9 (by decide) (by decide),by with_unfolding_all rfl⟩⟩

/-! ### A distance in `__data` to the symbol of a string, which is in another section -/

def distance : Fixup := ⟨0,⟨0,8,false,some (.symbol 2)⟩,.symbol 2,0⟩

theorem source : MachoRelocMinus.Source object data pointer file link.pieces.all[3]! distance file.sections[2]! := by
  have apart : MachoRelocSource.Apart file := by
    intro i j s t ne hs ht
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl ne
    | 0, 1 | 0, 2 | 1, 0 | 1, 2 | 2, 0 | 2, 1 => cases hs; cases ht; decide
    | _+3, _ => cases hs
    | 0, _+3 | 1, _+3 | 2, _+3 => cases ht
  refine MachoRelocSource.source_is cuts means well apart (n := 3) (by rw [sections_]; rfl) rfl rfl
    ⟨#[],atoms[2]!,0,_,by with_unfolding_all rfl,rfl,rfl,rfl,fun i => ⟨fun no => absurd no (by simp),?_⟩⟩ (by with_unfolding_all rfl) (by decide) (by decide) (by decide)
    (fun c _ no => by cases no.1) ⟨show pointer.r_info.val/2^27 % 2 = 1 by decide,rfl,b_,by rw [symbols_]; rfl,by decide⟩
  rintro ⟨m,hm,loc⟩
  match i with
  | 0 | 1 | 2 => cases hm; cases loc
  | _+3 => cases hm

/-- Neither counts it from the field. -/
theorem not_far : link.pieces.all[3]!.behind file distance = 0 := by
  have none_ : MachoRelocApart.Distance object data pointer 0 := .inr ⟨rfl,fun y taken => by
    obtain ⟨_,_,_,⟨k,p,hk,hp,same⟩,_⟩ := taken
    rw [show object.sym_sect.val = [0#u32,0#u32,2#u32] from Slice.from_val _ _] at hk
    cases hk
    rw [sections_] at hp
    cases hp
    cases same⟩
  rcases MachoRelocMinus.far_is source 0 none_ with ⟨no,_⟩ | ⟨_,is⟩
  · exact absurd rfl no
  · exact is

#print axioms checked
#print axioms taken
#print axioms own_known
#print axioms symbol_away
#print axioms section_away
#print axioms thunk
#print axioms section_
#print axioms not_far

end MachoRelocOwnExample
