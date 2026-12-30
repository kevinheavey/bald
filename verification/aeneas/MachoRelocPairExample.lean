import MachoRelocOwnExample

/-! Two differences in the example's `__data`: from `_main` to the second string, and from there to the last byte of the first. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_macho_reloc hiding Site
open MachoLink (Fixup)
namespace MachoRelocPairExample
open MachoRelocReady MachoRelocExample MachoRelocKnownExample MachoRelocFieldExample MachoRelocOwnExample MachoRelocServes MachoRelocStage MachoRelocWorld MachoRelocRuns MachoRelocFilled RunForward

/-! ### `l_b - _main` -/

/-- Where a field of `__data` is. -/
def spot_ (y : Fixup) : MachoLink.Reloc.Site := { address := 0x100008000+y.offset, source := 16+y.offset }

def main_first : MachoLink.Symbol := file.symbols[0]!

theorem main_called : bald_macho_names.ObjectNames.get context.object_names ⟨0#u32,0#u32⟩ = ok 1#u32 := by
  set_option maxRecDepth 100000 in
  forward [context,slice,vec]

theorem main_named : MachoRelocReady.Named context world 0#u32 0 object 0#u32 0 main_ 1#u32 file main_first := by
  obtain ⟨j,s,number,named⟩ : ∃ j s, held.number 0 = some j ∧ MachoRelocReady.Named context world 0#u32 0 object 0#u32 j main_ 1#u32 file s := by
    refine MachoRelocRead.named_read (parts := parts) cuts means chosen (by rw [context_objects]; rfl) rfl rfl
      (by rw [symbols_]; rfl) (by decide) main_called fun j s number at_ => ?_
    cases number
    cases at_
    refine ⟨rfl,by decide,fun _ => by decide,fun _ => by decide,fun _ => by decide,fun k p hk hp _ _ => ?_,fun weak => absurd weak (by unfold MachoTargets.weak; decide),fun no => no⟩
    rw [show object.sym_sect.val = [0#u32,0#u32,2#u32,0#u32] from Slice.from_val _ _] at hk
    cases hk
    rw [sections_] at hp
    cases hp
    decide
  cases number
  have : s = main_first := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  exact named

theorem not_frames : data.sectname ≠ toStr "__eh_frame" := by
  with_unfolding_all decide

theorem main_resolved : (own world 0 0#u32 2#u32 second 0).symbol 0 = some { home := .image 0x100004000 } := by
  have shared (via : Option String) : link.shared (.global "_main") via = false := by
    cases via <;> simp [MachoLink.Meaning.Link.shared,MachoLink.Job.shared,chosen_main]
  change link.resolve image _ _ (link.job.resolved.referent 0 0) _ = _
  rw [show link.job.resolved.referent 0 0 = link.job.resolved.named "_main" from rfl,named_main]
  unfold MachoLink.Meaning.Link.resolve
  rw [home_main,shared]
  with_unfolding_all rfl

/-- What a record of `__data` says is one of these. -/
theorem said {z : bald_macho_read.pairs.PairedRelocation} {fx : Fixup} (told : MachoRelocPairs.Says (MachoRelocRead.numbers held) (alloc.vec.Vec.deref data.relocs) z fx) :
    (z.reloc = pointer ∨ z.reloc = lessMain ∨ z.reloc = toString_ ∨ z.reloc = lessString ∨ z.reloc = toStrings) ∧ z.reloc.r_address.val.toNat = fx.offset := by
  obtain ⟨at_,_,_,is⟩ := told
  refine ⟨?_,?_⟩
  swap
  · split at is
    · rw [is]; rfl
    · obtain ⟨_,_,is⟩ := is; rw [is]; rfl
    · exact is.elim
  have mem : z.reloc ∈ data.relocs.val := by simpa [alloc.vec.Vec.deref] using List.mem_of_getElem? at_
  rw [show data.relocs.val = [pointer,lessMain,toString_,lessString,toStrings] from Slice.from_val _ _] at mem
  simpa using mem

abbrev view_ : MachoLink.Reloc.Context := own world 0 0#u32 2#u32 second 0

theorem main_away : MachoRelocPairReady.Away context 0#u32 lessMain view_ (.symbol 0) :=
  MachoRelocPairReady.away_symbol (ch := world.given.choice (MachoLink.Bald.key second 0 2)) (behind := 0) known main_named (fun _ _ => nofun)
    (show lessMain.r_info.val/2^27 % 2 = 1 by decide) (by decide) main_resolved nofun rfl rfl (by with_unfolding_all rfl)

/-- `_main` isn't in `__data`, so the distance isn't from its own atom. -/
theorem not_near {d : Nat} (h : MachoRelocApart.Distance object data lessMain d) : d = 0 := by
  rcases h with ⟨y,⟨_,at_,_,⟨k,p,hk,hp,same⟩,_⟩,_⟩ | ⟨h,_⟩
  · rw [show object.sym_sect.val = [0#u32,0#u32,2#u32,0#u32] from Slice.from_val _ _] at hk
    cases hk
    rw [sections_] at hp
    cases hp
    cases same
  · exact h

theorem held_blank : -2^63 ≤ MachoRelocDifference.held zeros 8 8+0+((0#u64 : Std.U64).val : Int) ∧ MachoRelocDifference.held zeros 8 8+0+((0#u64 : Std.U64).val : Int) < 2^63 := by
  unfold MachoRelocDifference.held; rw [zeros_]; decide

theorem one_start : context.sections.starts.val.length = 1 := congrArg List.length (Slice.from_val [()] (by simp; scalar_tac))
theorem context_objects' : context.sections.objects.val.length = 1 := congrArg List.length context_objects

/-- The second field: `l_b - _main`. -/
theorem symbols_pair : Serves true context 0#u32 3#u32 object data false ⟨0x100008000#u64,16#u64⟩ zeros (MachoRelocRead.numbers held) view_ (spot_ toSecond) toSecond toSecond := by
  obtain ⟨j,s,number,named⟩ := named
  cases number
  have : s = second := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  refine symbol_pair_serves (t := .symbol 0) known quiet named (MachoRelocRead.row_once rfl) (fun shared => absurd shared (by decide)) (by decide)
    ⟨by decide,by rw [zeros_]; decide,nofun,by decide⟩ rfl (by simp [toSecond]) resolved nofun rfl (by rw [sections_]; rfl) not_frames rfl
    (by rw [context_objects',one_start]) (by decide) (fun z told => ?_)
  have first := taken_away told rfl
  obtain ⟨which,spot⟩ := said told
  rcases which with is | is | is | is | is <;> rw [is] at first spot ⊢
  · cases first
  · refine ⟨main_away,fun d far => .inr ⟨fun no => no.1 (not_near far),rfl⟩,fun input h => ?_⟩
    obtain rfl := Result.ok_injective ((MachoRelocPairReady.input_symbol (show lessMain.r_info.val/2^27 % 2 = 1 by decide)).symm.trans h)
    exact held_blank
  · cases first
  · cases first
  · cases first

/-! ### The last byte of the first string, less `l_b` -/

theorem string_away {start : Nat} : MachoRelocPairReady.Away context 0#u32 lessString (MachoRelocSpots.view view_ 1 string1 start) (.symbol 2) := by
  obtain ⟨j,s,number,named⟩ := named
  cases number
  have : s = second := Option.some.inj (named.same.symbol.symm.trans rfl)
  subst this
  exact MachoRelocPairReady.away_symbol known named (fun shared => absurd shared (by decide)) (show lessString.r_info.val/2^27 % 2 = 1 by decide) (by decide) resolved
    nofun rfl rfl (by with_unfolding_all rfl)

/-- The third field, which tells address 9 of the object. -/
theorem section_pair : Serves true context 0#u32 3#u32 object data false ⟨0x100008000#u64,16#u64⟩ zeros (MachoRelocRead.numbers held) view_ (spot_ toFirst) toFirst toFirst := by
  refine section_pair_serves (k := 1#u32) (p := string1) (t := .symbol 2) known quiet
    (by decide) ⟨by decide,by rw [zeros_]; decide,nofun,by decide⟩ rfl (by simp [toFirst]) (by rw [sections_]; rfl) (starts_ (q := 1#u32) ⟨1#u32,2#u64⟩ _ (by decide) rfl rfl (by decide))
    (by rw [sections_]; rfl) not_frames (fun z told => ?_) (by decide) (fun stored held a asks => ?_)
  · have first := taken_away told rfl
    obtain ⟨which,spot⟩ := said told
    rcases which with is | is | is | is | is <;> rw [is] at first spot ⊢
    · cases spot
    · cases first
    · cases spot
    · exact string_away
    · cases first
  · change CoreLink.field (LinkBytes.bytes zeros.val) 16 8 = .ok stored at held
    rw [zeros_] at held
    cases (show CoreLink.field _ 16 8 = .ok 9 from rfl).symm.trans held
    obtain rfl : a = 9 := asks.2
    exact ⟨by decide,strings.own 1 string1 (by rw [sections_]; rfl) (by decide) 9 (by decide) (by decide),by with_unfolding_all rfl⟩

/-! ### The whole section -/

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

theorem first_moved : (0x100004002#u64 = bald_macho_known_addresses.UNKNOWN) = False := by rw [← blank_]; decide
theorem main_moved : (0x100004000#u64 = bald_macho_known_addresses.UNKNOWN) = False := by rw [← blank_]; decide
theorem no_frames {a h b c d e f g i j k} : bald_macho_input.MachoSection.is_section ⟨a,toStr "__data" h,b,c,d,e,f,g,i,j,k⟩ .EhFrame = ok false := by
  have : toStr "__data" h ≠ toStr "__eh_frame" := not_frames
  simp [bald_macho_input.MachoSection.is_section,bald_macho_types.SectionKind.name,bald_macho_section_name.SectionName.Insts.CoreCmpPartialEqShared0Str.eq,this]
theorem hcast_ {a : Std.I32} {n : Std.Usize} (is : a.val = n.val) : IScalar.hcast .Usize a = n := by
  apply UScalar.eq_of_val_eq
  have high := a.hBounds
  rw [IScalar.hcast_val_eq,Int.emod_eq_of_lt (by omega)]
  · omega
  · simp only [IScalarTy.numBits,UScalarTy.numBits] at high ⊢
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega
theorem starts8 : (IScalar.hcast .Usize (8#i32 : Std.I32) : Std.Usize) = 8#usize := hcast_ rfl
theorem starts16 : (IScalar.hcast .Usize (16#i32 : Std.I32) : Std.Usize) = 16#usize := hcast_ rfl
theorem digits : ∀ {a b : List Std.U8}, a.length = b.length → Stub.unsigned a = Stub.unsigned b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, long, same => by
    have hx : x.val < 256 := x.bv.isLt
    have hy : y.val < 256 := y.bv.isLt
    rw [Stub.unsigned,Stub.unsigned] at same
    rw [UScalar.eq_of_val_eq (show x.val = y.val by omega),digits (Nat.succ.inj long) (show Stub.unsigned a = Stub.unsigned b by omega)]
/-- The bytes of a number are its digits. -/
theorem spelled {v : Std.U64} {l : List Std.U8} (long : l.length = 8) (is : Stub.unsigned l = v.val) : (core.num.U64.to_le_bytes v).val = l :=
  digits (by rw [long]; exact (core.num.U64.to_le_bytes v).property) ((LeFields.value64 v).trans is.symm)
theorem string_bytes_ {h} : (core.num.U64.to_le_bytes (num .U64 4294983688 h)).val = [8#u8,0x40#u8,0#u8,0#u8,1#u8,0#u8,0#u8,0#u8] :=
  spelled rfl (by rw [UScalar.ofNatCore_val_eq]; decide)
theorem eight_bytes : (core.num.U64.to_le_bytes 8#u64).val = [8#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := spelled rfl (by decide)
theorem three_bytes : (core.num.U64.to_le_bytes 3#u64).val = [3#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := spelled rfl (by decide)
theorem string_at {h} : core.convert.num.FromI128U64.from (num .U64 4294983688 h) = 4294983688#i128 := IScalar.eq_of_val_eq (by rw [core.convert.num.FromI128U64.from_val_eq,UScalar.ofNatCore_val_eq]; rfl)
theorem main_at {h} : core.convert.num.FromI128U64.from (num .U64 4294983680 h) = 4294983680#i128 := IScalar.eq_of_val_eq (by rw [core.convert.num.FromI128U64.from_val_eq,UScalar.ofNatCore_val_eq]; rfl)
theorem first_at {h} : core.convert.num.FromI128U64.from (num .U64 4294983690 h) = 4294983690#i128 := IScalar.eq_of_val_eq (by rw [core.convert.num.FromI128U64.from_val_eq,UScalar.ofNatCore_val_eq]; rfl)
/-- The numbers of the two differences. -/
theorem sums_ : core.convert.num.FromI128I64.from 0#i64 = 0#i128 ∧ core.convert.num.FromI128I64.from 9#i64 = 9#i128 ∧
    core.convert.num.FromI128U64.from 0#u64 = 0#i128 ∧ core.convert.num.FromI128U64.from 8#u64 = 8#i128 ∧
    Std.I128.wrapping_add 0#i128 0#i128 = 0#i128 ∧ Std.I128.wrapping_add 9#i128 0#i128 = 9#i128 ∧
    Std.I128.wrapping_add 4294983688#i128 0#i128 = 4294983688#i128 ∧
    Std.I128.wrapping_sub 4294983688#i128 4294983680#i128 = 8#i128 ∧
    Std.I128.wrapping_add 4294983690#i128 9#i128 = 4294983699#i128 ∧
    Std.I128.wrapping_sub 4294983699#i128 8#i128 = 4294983691#i128 ∧
    Std.I128.wrapping_sub 4294983691#i128 4294983688#i128 = 3#i128 ∧
    IScalar.hcast .U64 8#i128 = 8#u64 ∧ IScalar.hcast .U64 3#i128 = 3#u64 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl
theorem nine_ {h} : core.num.I64.from_le_bytes (Array.from [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] h) = 9#i64 := by
  have : Array.from (n := 8#usize) [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] h = Array.make 8#usize [9#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8] := by
    apply Aeneas.Std.Array.ext; simp
  rw [this]; rfl

theorem literals : bald_macho_reloc_target.check_literal_target.LITERALS.val = [2#u32,3#u32,4#u32,14#u32] := by
  simp [bald_macho_reloc_target.check_literal_target.LITERALS]
theorem masked : 2#u32 &&& bald_macho_types.SECTION_TYPE = 2#u32 := by unfold bald_macho_types.SECTION_TYPE; rfl
theorem inside_ : (9#i128 < 8#i128) = False ∧ (9#i128 > 10#i128) = False ∧ core.convert.num.FromI128U64.from 2#u64 = 2#i128 ∧ Std.I128.wrapping_add 8#i128 2#i128 = 10#i128 := by
  refine ⟨by decide,by decide,rfl,rfl⟩

/-- Bald fills in the section. -/
theorem ran : ∃ after, apply_relocs true zeros false context 0#u32 3#u32 ⟨2#u32,0#u64⟩ = ok (.Ok (),after) := by
  set_option maxRecDepth 100000 in
  forward [halve,blank,none_added,eight,eight',start_,b_,bald_macho_types.N_TYPE,bald_macho_types.N_SECT,bald_macho_types.N_ABS,bald_macho_types.N_WEAK_DEF,bald_macho_types.N_EXT,byte,SectionLink.ARCH,core.sync.atomic.AtomicBoolAlign1U8.store,Last.NONE,bald_macho_types.ARM64_RELOC_ADDEND,bald_macho_types.ARM64_RELOC_SUBTRACTOR,core.mem.take,zeros,places,string1,string2,context,known_,string_moved,first_moved,main_moved,no_frames,starts8,starts16,string_bytes_,nine_,eight_bytes,three_bytes,string_at,main_at,first_at,sums_,literals,masked,inside_,core.option.Option.map_or,Found.Address.constructor,P.Insts.CoreOpsFunctionFnOnceTupleU64Found,bald_macho_types.ARM64_RELOC_AUTHENTICATED_POINTER,bald_macho_types.ARM64_RELOC_BRANCH26,object,data,pointer,lessMain,toString_,lessString,toStrings,main_,slice,vec,outs]

/-- The fields lie apart. -/
theorem apart_ : [points,toSecond,toFirst].Pairwise fun f g => ∀ j, ¬(MachoLink.InPlace.Touches .arm64 f j ∧ MachoLink.InPlace.Touches .arm64 g j) := by
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,false_implies,implies_true,List.Pairwise.nil,and_true]
  refine ⟨⟨?_,?_⟩,?_⟩ <;> rintro j ⟨a,b⟩ <;> simp [MachoLink.InPlace.Touches,points,toSecond,toFirst] at a b <;> omega

theorem none_behind : link.pieces.all[3]!.behind file toSecond = 0 ∧ link.pieces.all[3]!.behind file toFirst = 0 := by
  constructor <;> with_unfolding_all decide

/-- The file then has what the claim asks of the piece, which is all of the section. dyld fills the pointer in again, as the image can move. -/
theorem filled : ∃ after outs, apply_relocs true zeros false context 0#u32 3#u32 ⟨2#u32,0#u64⟩ = ok (.Ok (),after) ∧
    link.outputs default image 3 0x100008000 = .ok outs ∧ ((∀ o ∈ MachoLink.Meaning.filled outs, (o,8) ∈ [(0,8)]) →
      ∃ d, MachoLink.Meaning.patched link.pieces.all[3]!.data outs = .ok d ∧ d.size = 24 ∧
        (CoreLink.Patch.wipe (LinkBytes.bytes after.val) [(0,8)]).data = (CoreLink.Patch.wipe d [(0,8)]).data) := by
  obtain ⟨after,run⟩ := ran
  rcases section_done (arch := .arm64) (n := MachoRelocRead.numbers held) (size := 24) (fs := [points,toSecond,toFirst]) (ys := [points,toSecond,toFirst]) (out := (outs[2]?).get rfl) (base := 0x100008000#u64)
    (C := context) (o := 0#u32) (q := 3#u32) (x := object) (source := data) (routes := false) (data := zeros) (arm := true) (pl := ⟨2#u32,0#u64⟩)
    known.object rfl (by rw [sections_]; rfl) ((congrArg (·[2]?) (Slice.from_val _ _)).trans rfl) rfl searched.2.2
    (context := fun _ => own world 0 0#u32 2#u32 second 0) (site := spot_) (fun _ => rfl) (.cons serves (.cons symbols_pair (.cons section_pair .nil))) apart_ with no | ⟨r,after',run',done⟩
  · rw [run] at no; simp [MachoRelocSection.Unreached] at no
  · rw [run] at run'
    cases Result.ok_injective run'
    obtain ⟨ws,done,suits⟩ := done rfl (by decide)
    have same_ : LinkBytes.bytes zeros.val = dataRead.data := by rw [zeros_]; rfl
    have eight : (LinkBytes.bytes zeros.val).size = 24 := by rw [same_]; rfl
    have long : (LinkBytes.bytes after.val).size = (LinkBytes.bytes zeros.val).size := done.size
    obtain ⟨outs,made,rest⟩ := piece_stage (l := link) (seen := default) (im := image) (i := 3) (a := 0x100008000) (file := 0) (k := 0) (n := 24) (free := [(0,8)])
      (b := LinkBytes.bytes after.val) rfl (by decide) done (by rw [eight]) (by rw [same_]; rfl) suits rfl (by simp [points,toSecond,toFirst,MachoLink.Bald.starts]) (by simp [points,toSecond,toFirst]) nofun (by simp [points,toSecond,toFirst,MachoLink.Bald.starts]) (fun _ => rfl)
      (fun m y at_ => by
        match m with
        | 0 => cases at_; exact ⟨by unfold own; with_unfolding_all rfl,rfl⟩
        | 1 => cases at_; exact ⟨by
          rw [show link.pieces.all[3]!.behind link.files[0]! (MachoLink.Bald.from_ 0 toSecond) = 0 from none_behind.1]; unfold own; with_unfolding_all rfl,rfl⟩
        | 2 => cases at_; exact ⟨by
          rw [show link.pieces.all[3]!.behind link.files[0]! (MachoLink.Bald.from_ 0 toFirst) = 0 from none_behind.2]; unfold own; with_unfolding_all rfl,rfl⟩
        | _+3 => cases at_) (long.trans eight) (fun j _ => by
          have size : (LinkBytes.bytes after.val).data.size = 24 := long.trans eight
          rw [MachoLink.InPlace.piece_get]
          split
          · rw [Nat.zero_add]
          · exact Array.getElem?_eq_none (by omega))
    exact ⟨after,outs,run,made,rest⟩

#print axioms filled
#print axioms symbols_pair
#print axioms section_pair

end MachoRelocPairExample
