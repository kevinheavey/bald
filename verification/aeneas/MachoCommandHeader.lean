import MachoCommandWriter
import IteratorStream

/-! The Mach header that Bald writes: its flags and the number of its commands. -/
open Aeneas Aeneas.Std Result
open MachoLink.Tables (le)
open MachoLink.Loads (fields Load Commands Wanted)
open MachoOctets (octets step)
open MachoSegmentWords (wide is_wide)
open MachoCommandPuts MachoCommandSegments MachoCommandWriter
open bald_macho_commands
namespace MachoCommandHeader
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- **An ordinary image**: 64 bits, for dyld, with every table, and nothing that the claim's options cannot ask for. -/
structure Plain (h : CommandHeader) (s : CommandSegments) : Prop where
  loaded : Loaded h.mode
  wide : wide h.arch = true
  protections : h.options.segment_protections.val = []
  variant : h.options.platform_variant = none
  umbrella : h.options.umbrella = none
  strings : h.options.string_commands.val = []
  encryptable : h.options.encryptable = false
  uuid : h.options.no_uuid = false
  version : h.options.no_version_command = false
  source : h.options.no_source_version = false
  starts : h.options.no_function_starts = false
  data : h.options.no_data_in_code = false
  kinds : h.options.no_dysymtab = false
  twoLevel : h.flat_namespace = false
  moves : h.options.no_pie = false
  routine : s.init_routine = none

/-! ## Flags -/

theorem either {c : Bool} {x f y : Std.U32} (h : (if c then ok (x ||| f) else ok x) = ok y) : y.val = x.val ||| (if c then f.val else 0) := by
  cases c
  · have := got h; subst this; simp
  · have := got h; subst this; simp

theorem either2 {c e : Bool} {x f y : Std.U32} (h : (if c then (if e then ok (x ||| f) else ok x) else ok x) = ok y) :
    y.val = x.val ||| (if c && e then f.val else 0) := by
  cases c
  · have := got h; subst this; simp
  · simpa using either (c := e) (by simpa using h)

theorem picked (c : Bool) (n k : Nat) : (if c then n else 0).testBit k = (c && n.testBit k) := by cases c <;> simp

theorem bit_test (n k : Nat) : MachoLink.Image.bit n k = n.testBit k := by
  simp only [MachoLink.Image.bit,MachoLink.Image.bits,Nat.testBit,Nat.pow_one]
  have : 1 &&& n >>> k = (n >>> k)%2 := by rw [Nat.and_comm]; exact Nat.and_one_is_mod _
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one (n >>> k) with h | h <;> simp [h]

/-- Which flags the header has. -/
def flagged (h : CommandHeader) (sections : List bald_macho_core.OutSec) : Nat → Bool
  | 2 | 7 => true
  | 15 => h.weak_defines
  | 16 => h.binds_to_weak
  | 20 => isDylib h.mode && !h.dylib_uses.val.any (·.reexport)
  | 21 => isProgram h.mode
  | 22 => isDylib h.mode && h.options.dead_strippable_dylib
  | 23 => sections.any fun s => s.flags.val%256 == 0x13
  | _ => false

theorem flags_say {h : CommandHeader} {s : CommandSegments} (p : Plain h s) {l : CommandLinkedit} {sections : Slice bald_macho_core.OutSec} {f : Std.U32}
    (run : header_flags h l sections = ok f) : ∀ k ∈ [2,7,15,16,20,21,22,23], MachoLink.Image.bit f.val k = flagged h sections.val k := by
  unfold header_flags at run
  obtain ⟨dylib,d_,run⟩ := step run
  have d_ : dylib = isDylib h.mode := by revert d_; cases h.mode <;> intro e <;> exact (got e).symm
  have run := (Straight.pass (x := (⟨sections,0⟩ : core.slice.iter.Iter bald_macho_core.OutSec)) rfl _).symm.trans run
  obtain ⟨j,any_⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorSliceIter bald_macho_core.OutSec) header_flags.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutSecBool ()
    (fun s => s.flags.val%256 == 0x13) (by
      intro s
      have low : (s.flags &&& bald_macho_types.SECTION_TYPE).val = s.flags.val%256 := by
        have : bald_macho_types.SECTION_TYPE.val = 2^8-1 := by simp [bald_macho_types.SECTION_TYPE]
        rw [UScalar.val_and,this]
        exact Nat.and_two_pow_sub_one_eq_mod _ 8
      have thread : bald_macho_types.S_THREAD_LOCAL_VARIABLES.val = 0x13 := by simp [bald_macho_types.S_THREAD_LOCAL_VARIABLES]
      change header_flags.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutSecBool.call_mut () s = _
      unfold header_flags.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutSecBool.call_mut
      simp only [lift,bind_ok]
      have : decide (s.flags &&& bald_macho_types.SECTION_TYPE = bald_macho_types.S_THREAD_LOCAL_VARIABLES) = (s.flags.val%256 == 0x13) := by
        rw [Bool.eq_iff_iff,decide_eq_true_iff,beq_iff_eq,← low,← thread]
        exact ⟨fun e => by rw [e],fun e => UScalar.eq_of_val_eq e⟩
      rw [this]) (IteratorStream.slice sections)
  have any_ : core.slice.iter.IteratorSliceIter.any header_flags.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutSecBool ⟨sections,0⟩ () =
      ok (sections.val.any fun s => s.flags.val%256 == 0x13,j) := any_
  simp only [any_,bind_ok,uncurry] at run
  subst d_
  obtain ⟨f0,e0,run⟩ := step run
  have e0 := either e0
  obtain ⟨f1,e1,run⟩ := step run
  have e1 := either e1
  obtain ⟨f2,e2,run⟩ := step run
  have e2 := either e2
  obtain ⟨f3,e3,run⟩ := step run
  have e3 := either2 e3
  obtain ⟨f4,e4,run⟩ := step run
  have e4 := either2 e4
  obtain ⟨b,b_,run⟩ := step run
  have b_ : b = false := by
    have := p.loaded
    revert b_ this
    cases h.mode <;> intro e m <;> first | exact absurd rfl m | exact (got e).symm
  subst b_
  simp only [Bool.false_eq_true,ite_false,lift,bind_ok,p.twoLevel] at run
  obtain ⟨d,d_,run⟩ := step run
  have d_ : d = isProgram h.mode := by
    have := p.loaded
    revert d_ this
    cases h.mode <;> intro e m <;> first | exact absurd rfl m | exact (got e).symm
  subst d_
  simp only [p.moves,Bool.false_eq_true,ite_false] at run
  obtain ⟨f5,e5,run⟩ := step run
  have e5 := either e5
  have last : f.val = f5.val ||| (if isDylib h.mode && !h.dylib_uses.val.any (·.reexport) then bald_macho_types.MH_NO_REEXPORTED_DYLIBS.val else 0) := by
    cases m : isDylib h.mode with
    | false =>
      rw [m] at run
      have := got run
      subst this
      simp
    | true =>
      rw [m] at run
      simp only [ite_true] at run
      have run := (Straight.pass (x := (⟨alloc.vec.Vec.deref h.dylib_uses,0⟩ : core.slice.iter.Iter bald_macho_core.DylibUse)) rfl _).symm.trans run
      obtain ⟨j,any_⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorSliceIter bald_macho_core.DylibUse)
        header_flags.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4DylibUseBool () (·.reexport) (fun _ => rfl) (IteratorStream.slice (alloc.vec.Vec.deref h.dylib_uses))
      have any_ : core.slice.iter.IteratorSliceIter.any header_flags.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4DylibUseBool ⟨alloc.vec.Vec.deref h.dylib_uses,0⟩ () =
          ok (h.dylib_uses.val.any (·.reexport),j) := by simpa [alloc.vec.Vec.deref,core.slice.iter.IteratorSliceIter.any] using any_
      simp only [any_,bind_ok,uncurry] at run
      cases r : h.dylib_uses.val.any (·.reexport) with
      | true => rw [r] at run; have := got run; subst this; simp
      | false => rw [r] at run; have := got run; subst this; simp
  intro k mem
  rw [bit_test,last,e5]
  simp only [UScalar.val_or,e4,e3,e2,e1,e0,Nat.testBit_or,picked,bald_macho_types.MH_HAS_TLV_DESCRIPTORS,bald_macho_types.MH_WEAK_DEFINES,
    bald_macho_types.MH_BINDS_TO_WEAK,bald_macho_types.MH_APP_EXTENSION_SAFE,bald_macho_types.MH_DEAD_STRIPPABLE_DYLIB,bald_macho_types.MH_DYLDLINK,
    bald_macho_types.MH_TWOLEVEL,bald_macho_types.MH_NOUNDEFS,bald_macho_types.MH_PIE,bald_macho_types.MH_NO_REEXPORTED_DYLIBS]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [flagged,Nat.testBit]

/-! ## The number of commands -/

theorem counted {F : Type} {inst : core.ops.function.FnOnce F core.num.error.TryFromIntError Refused} {c : F} {i : Std.Usize} {r r1} {n : Std.U32}
    (conv : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from i = ok r) (mapped : core.result.Result.map_err inst r c = ok r1)
    (fine : r1 = .Ok n) : n.val = i.val := by
  subst fine
  obtain ⟨q,conv',fits,over⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec i)
  rw [conv] at conv'
  obtain rfl := got conv'
  by_cases small : i.val ≤ Std.U32.max
  · obtain ⟨x,rfl,x_⟩ := fits small
    have : (.Ok x : core.result.Result Std.U32 Refused) = .Ok n := got mapped
    cases this
    exact x_
  · obtain rfl := over (by omega)
    unfold core.result.Result.map_err at mapped
    obtain ⟨_,_,mapped⟩ := step mapped
    simp at mapped

theorem added {a b c : Std.U32} (run : add a b = ok (.Ok c)) : c.val = a.val+b.val := by
  unfold add at run
  have spec := Std.U32.checked_add_bv_spec a b
  cases q : U32.checked_add a b with
  | none => simp [q,lift,core.option.Option.ok_or] at run
  | some z =>
    rw [q] at spec
    obtain rfl : z = c := by simpa [q,lift,core.option.Option.ok_or] using run
    exact spec.2.1

theorem subI (x y z : Std.I32) (h : z.val = x.val - y.val) : x - y = ok z ∧ Std.I32.wrapping_sub x y = z := by
  have := z.hBounds
  obtain ⟨w,run,w_⟩ := Straight.result (IScalar.sub_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac))
  obtain rfl : w = z := IScalar.eq_of_val_eq (by rw [w_,h])
  refine ⟨run,?_⟩
  have spec := IScalar.sub_equiv x y
  rw [run] at spec
  exact (IScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm

theorem addI (x y z : Std.I32) (h : z.val = x.val + y.val) : x + y = ok z ∧ Std.I32.wrapping_add x y = z := by
  have := z.hBounds
  obtain ⟨w,run,w_⟩ := Straight.result (IScalar.add_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac))
  obtain rfl : w = z := IScalar.eq_of_val_eq (by rw [w_,h])
  refine ⟨run,?_⟩
  have spec := IScalar.add_equiv x y
  rw [run] at spec
  exact (IScalar.eq_equiv_bv_eq _ _).mpr spec.2.2.symm

/-- What options take away from the usual number. -/
theorem change_is {h : CommandHeader} {s : CommandSegments} (p : Plain h s) {d : Std.I32}
    (run : bald_macho_core.HeaderOptions.command_count_change h.options h.mode = ok d) :
    d.val = -(if h.options.no_code_signature then 1 else 0) - (if isProgram h.mode ∧ h.options.pagezero_size = some 0#u64 then 1 else 0) := by
  have strings : I32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (alloc.vec.Vec.len h.options.string_commands) = ok (.Ok 0#i32) := by
    have len : (alloc.vec.Vec.len h.options.string_commands).val = 0 := by simp [p.strings]
    unfold I32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from
    rw [dite_eq_left (by rw [len]; decide)]
    exact congrArg (fun x => ok (core.result.Result.Ok x)) (IScalar.eq_of_val_eq (by simp [IScalar.ofIntCore,len]))
  unfold bald_macho_core.HeaderOptions.command_count_change at run
  have loaded := p.loaded
  revert loaded run
  simp only [strings,p.variant,p.umbrella,p.encryptable,p.uuid,p.version,p.source,p.starts,p.data,p.kinds,core.option.Option.is_some,Option.isSome_none,ite_self,
    lift,bind_ok,Bool.false_eq_true,ite_false,core.result.Result.unwrap_or,core.convert.num.FromI32Bool.from]
  have z0 := addI 0#i32 0#i32 0#i32 (by decide)
  have z1 (x : Std.I32) := subI x 0#i32 x (by simp)
  have z2 := subI 0#i32 1#i32 (-1)#i32 (by decide)
  have z3 := subI (-1)#i32 1#i32 (-2)#i32 (by decide)
  cases h.mode with
  | StaticExecutable => intro _ m; exact absurd rfl m
  | Dylib =>
    intro run _
    simp only [bald_macho_core.OutputMode.is_dylib_like,bind_ok,ite_true,Bool.false_eq_true,ite_false] at run
    cases c : h.options.no_code_signature <;> simp only [c,ite_true,Bool.false_eq_true,ite_false,z0,z1,z2,z3,bind_ok] at run <;> rw [← got run] <;> simp [isProgram]
  | Bundle =>
    intro run _
    simp only [bald_macho_core.OutputMode.is_dylib_like,bind_ok,ite_true,Bool.false_eq_true,ite_false] at run
    cases c : h.options.no_code_signature <;> simp only [c,ite_true,Bool.false_eq_true,ite_false,z0,z1,z2,z3,bind_ok] at run <;> rw [← got run] <;> simp [isProgram]
  | DynamicExecutable =>
    intro run _
    simp only [bald_macho_core.OutputMode.is_dylib_like,bind_ok,ite_true,Bool.false_eq_true,ite_false] at run
    have same : core.option.PartialEqOption.eq core.cmp.PartialEqU64 h.options.pagezero_size (some 0#u64) = ok (decide (h.options.pagezero_size = some 0#u64)) := by
      cases h.options.pagezero_size with
      | none => rfl
      | some x =>
        by_cases e : x = 0#u64
        · subst e; simp
        · simp [e]
    simp only [same,bind_ok] at run
    by_cases z : h.options.pagezero_size = some 0#u64 <;> cases c : h.options.no_code_signature <;>
      simp only [z,c,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,z0,z1,z2,z3,bind_ok] at run <;> rw [← got run] <;> simp [isProgram,z]

/-- A `?` on an error in a function that returns something else. -/
theorem failsTo {β : Type} (e : Refused) : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame Refused) (.Err e) =
    ok (.Err e) := Straight.pass (x := e) rfl _

/-- Go on with the value behind a `?`. -/
macro "take " run:ident " with " x:ident w:ident : tactic => `(tactic| (
  obtain ⟨$x | e,$w,$run⟩ := step $run
  rotate_left
  · simp only [stops,failsTo,bind_ok] at $run:ident
    simp at $run:ident
  simp only [goes,bind_ok] at $run:ident))

theorem count_is {h : CommandHeader} {s : CommandSegments} (p : Plain h s) {n : Std.U32} (run : count_commands h s = ok (.Ok n)) :
    (n.val : Int) = (if isProgram h.mode then 14 else if isDylib h.mode then 12 else 11) + s.data_segs.val.length + (if h.chained then 1 else 0) +
      h.dylib_names.val.length + h.rpaths.val.length - (if h.options.no_code_signature then 1 else 0) -
      (if isProgram h.mode ∧ h.options.pagezero_size = some 0#u64 then 1 else 0) := by
  unfold count_commands at run
  obtain ⟨r,c1,run⟩ := step run
  take run with a a_
  obtain ⟨r,c2,run⟩ := step run
  take run with b b_
  obtain ⟨r,c3,run⟩ := step run
  take run with c c_
  have a_ := counted c1 a_ rfl
  have b_ := counted c2 b_ rfl
  have c_ := counted c3 c_ rfl
  obtain ⟨fixed,f_,run⟩ := step run
  have f_ : fixed.val = if isProgram h.mode then 14 else if isDylib h.mode then 12 else 11 := by
    have := p.loaded
    revert f_ this
    cases h.mode <;> intro e m <;> first | exact absurd rfl m | (rw [← got e]; rfl)
  take run with n1 n1_
  have n1_ := added n1_
  have dyld : bald_macho_core.OutputMode.has_dyld h.mode = ok true := by
    have := p.loaded
    revert this; cases h.mode <;> simp [Loaded,bald_macho_core.OutputMode.has_dyld]
  simp only [dyld,bind_ok,ite_true,lift] at run
  take run with n2 n2_
  have n2_ := added n2_
  take run with n3 n3_
  have n3_ := added n3_
  take run with n4 n4_
  have n4_ := added n4_
  simp only [p.routine,core.option.Option.is_some,Option.isSome_none,core.convert.num.FromU32Bool.from,Bool.false_eq_true,ite_false] at run
  take run with n5 n5_
  have n5_ := added n5_
  obtain ⟨d,d_,run⟩ := step run
  have d_ := change_is p d_
  have spec := UScalar.checked_add_signed_spec n5 d
  unfold U32.checked_add_signed at run
  cases q : UScalar.checked_add_signed n5 d with
  | none => rw [q] at run; simp [core.option.Option.ok_or] at run
  | some z =>
    rw [q] at run spec
    obtain rfl : z = n := by simpa [core.option.Option.ok_or] using run
    have total := spec.2.2
    have chained : (core.convert.num.FromU32Bool.from h.chained).val = if h.chained then 1 else 0 := by
      unfold core.convert.num.FromU32Bool.from; split <;> rfl
    have a_ : a.val = s.data_segs.val.length := by simpa using a_
    have b_ : b.val = h.dylib_names.val.length := by simpa using b_
    have c_ : c.val = h.rpaths.val.length := by simpa using c_
    have zero : (0#u32 : Std.U32).val = 0 := rfl
    rw [total,d_,n5_,n4_,n3_,n2_,n1_,f_,a_,b_,c_,chained,zero]
    push_cast
    split <;> split <;> split <;> omega

/-! ## The header -/

/-- MH_EXECUTE, MH_DYLIB or MH_BUNDLE. -/
def kindOf (m : bald_macho_core.OutputMode) : Nat := if isProgram m then 2 else if isDylib m then 6 else 8

/-- CPU_SUBTYPE_LIB64 marks Intel programs for macOS 10.5 and later. -/
def library64 (h : CommandHeader) : Bool :=
  isProgram h.mode && (h.arch matches .X86_64) && h.platform_version.1.val == 1 && decide (0xa0500 ≤ h.platform_version.2.1.val)

def subtypeOf (h : CommandHeader) : Nat := (IScalar.hcast .U32 (if library64 h then h.cpusubtype ||| core.num.I32.MIN else h.cpusubtype) : Std.U32).val

def cpuOf (h : CommandHeader) : Nat := (IScalar.hcast .U32 h.cputype : Std.U32).val

theorem header_did {z out off d} (h : On z out off d) {x : CommandHeader} {s : CommandSegments} (p : Plain x s) {l : CommandLinkedit}
    {sections : Slice bald_macho_core.OutSec} {out' off'} (run : put_mach_header out off x s l sections = ok (.Ok (),out',off')) :
    ∃ count flags, count_commands x s = ok (.Ok count) ∧ header_flags x l sections = ok flags ∧
      On z out' off' (d ++ fields [(4,0xfeedfacf),(4,cpuOf x),(4,subtypeOf x),(4,kindOf x.mode),(4,count.val),(4,s.sizeofcmds.val),(4,flags.val),(4,0)]) := by
  unfold put_mach_header at run
  take run with count count_
  obtain ⟨t,t_,run⟩ := step run
  have t_ : t.val = kindOf x.mode := by
    revert t_
    cases x.mode <;> intro e <;> rw [← got e] <;> simp [kindOf,isProgram,isDylib,bald_macho_types.MH_EXECUTE,bald_macho_types.MH_DYLIB,bald_macho_types.MH_BUNDLE]
  rw [is_wide,p.wide] at run
  simp only [bind_ok,ite_true] at run
  generalize v_ : x.platform_version = v at run
  obtain ⟨platform,minimum,sdk⟩ := v
  simp only [uncurry] at run
  obtain ⟨b,b_,run⟩ := step run
  have b_ : b = isProgram x.mode := by
    have := p.loaded
    revert b_ this
    cases x.mode <;> intro e m <;> first | exact absurd rfl m | exact (got e).symm
  subst b_
  obtain ⟨lib,lib_,run⟩ := step run
  have lib_ : lib = library64 x := by
    have intel : bald_macho_core.Arch.Insts.CoreCmpPartialEqArch.eq x.arch .X86_64 = ok (x.arch matches .X86_64) := by
      cases x.arch <;> simp [bald_macho_core.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_macho_core.Arch.read_discriminant]
    rw [intel] at lib_
    unfold library64
    rw [v_]
    cases m : isProgram x.mode with
    | false => rw [m] at lib_; rw [← got lib_]; rfl
    | true =>
      rw [m] at lib_
      simp only [bind_ok,ite_true] at lib_
      cases i : (x.arch matches .X86_64) with
      | false => simp only [i,Bool.false_eq_true,ite_false] at lib_; rw [← got lib_]; simp
      | true =>
        simp only [i,ite_true] at lib_
        by_cases one : platform = 1#u32
        · subst one
          simp only [ite_true] at lib_
          rw [← got lib_]
          simp
        · rw [ite_eq_right one] at lib_
          have : platform.val ≠ 1 := fun e => one (UScalar.eq_of_val_eq e)
          rw [← got lib_]
          simp [this]
  obtain ⟨sub,sub_,run⟩ := step run
  have sub_ : sub = if library64 x then x.cpusubtype ||| core.num.I32.MIN else x.cpusubtype := by
    revert sub_; rw [lib_]; split <;> intro e <;> exact (got e).symm
  obtain ⟨flags,flags_,run⟩ := step run
  simp only [lift,bind_ok] at run
  obtain ⟨⟨o1,f1⟩,p1,run⟩ := step run
  obtain ⟨⟨o2,f2⟩,p2,run⟩ := step run
  obtain ⟨-,rfl,rfl⟩ : True ∧ o2 = out' ∧ f2 = off' := by simpa using run
  refine ⟨count,flags,count_,flags_,?_⟩
  have last := put_did (words_did h p1) p2
  rw [zeros_are] at last
  refine last.as ?_
  simp [words,Array.to_slice,fields,t_,bald_macho_types.MH_MAGIC_64,subtypeOf,cpuOf,sub_]
  rfl

#print axioms flags_say
#print axioms count_is
#print axioms header_did

end MachoCommandHeader
