import EhBatch
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What a field of `.eh_frame` with the address of a symbol, or with its distance, asks for. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the scan sees at a relocation: its global, if it names one, and the flags of that, which are 0 for a local symbol. -/
structure Seen (z : Site) (g : Option Id) (f : Std.U8) : Prop where
  global : Site.gidx z = ok g
  flags : ∀ x, g = some x → Slice.index_usize z.cx.global_flags (UScalar.cast .Usize x) = ok f
  none_ : g = none → f = 0#u8

theorem GF : GF_INTERPOSABLE = ok 1#u8 ∧ GF_RELAXABLE = ok 2#u8 ∧ GF_BASE_REL = ok 4#u8 ∧ GF_DYNAMIC = ok 8#u8 ∧ GF_IFUNC = ok 16#u8 ∧ GF_UNDEFINED_WEAK = ok 32#u8 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp only [GF_INTERPOSABLE]; rw [Straight.shl _ _ (by decide)]; rfl
  · simp only [GF_RELAXABLE]; rw [Straight.shl _ _ (by decide)]; rfl
  · simp only [GF_BASE_REL]; rw [Straight.shl _ _ (by decide)]; rfl
  · simp only [GF_DYNAMIC]; rw [Straight.shl _ _ (by decide)]; rfl
  · simp only [GF_IFUNC]; rw [Straight.shl _ _ (by decide)]; rfl
  · simp only [GF_UNDEFINED_WEAK]; rw [Straight.shl _ _ (by decide)]; rfl

variable {z : Site} {g : Option Id} {f : Std.U8}

theorem Seen.flags_ (s : Seen z g f) : Site.flags z = ok f := by
  simp only [Site.flags,s.global,bind_ok,bind_tc_ok]
  cases g with
  | none => rw [s.none_ rfl]; rfl
  | some x =>
    simp only [core.option.Option.map_or,Site.flags.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,bald_input_types.GlobalId.index,
      s.flags x rfl,bind_ok,bind_tc_ok]

theorem Seen.with_ (s : Seen z g f) (n : Std.U8) : FileCx.with_flag n z.cx g = ok (if f &&& n = 0#u8 then none else g) := by
  cases g with
  | none => simp only [FileCx.with_flag,core.option.Option.filter,ite_self]
  | some x =>
    unfold FileCx.with_flag core.option.Option.filter
    simp only [FileCx.with_flag.closure.Insts.CoreOpsFunctionFnOnceTupleShared2GlobalIdBool.call_once,bald_input_types.GlobalId.index,s.flags x rfl,lift,bind_ok,bind_tc_ok]
    by_cases h : f &&& n = 0#u8 <;> simp [h]

theorem Seen.interposable (s : Seen z g f) : Site.interposable z = ok (if f &&& 1#u8 = 0#u8 then none else g) := by
  simp only [Site.interposable,s.global,bind_ok,bind_tc_ok]; exact s.with_ _

theorem Seen.dso (s : Seen z g f) : Site.dso z = ok (if f &&& 8#u8 = 0#u8 then none else g) := by
  simp only [Site.dso,s.global,bind_ok,bind_tc_ok]; exact s.with_ _

/-- The scan reads something about each relocation. -/
theorem seen (z : Site) (known : ∀ g ∈ z.cx.globals.val, g.val < z.cx.global_flags.val.length) : ∃ g f, Seen z g f := by
  obtain ⟨u,ru,_⟩ := symbol z.rela
  obtain ⟨g,rg,mem⟩ := listed z.cx (UScalar.cast .Usize u)
  have global : Site.gidx z = ok g := by
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
  cases g with
  | none => exact ⟨none,0#u8,global,by simp,by simp⟩
  | some x =>
    have at_ : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := x.hBounds; have : x.val < 2^32 := this; scalar_tac)
    obtain ⟨f,rf,_⟩ := Straight.result (Slice.index_usize_spec z.cx.global_flags (UScalar.cast .Usize x) (by rw [at_]; exact known x (mem x rfl)))
    exact ⟨some x,f,global,by rintro _ ⟨⟩; exact rf,by simp⟩

theorem same_index (x : Id) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := x.hBounds; have : x.val < 2^32 := this; scalar_tac)

/-- With the symbol that the relocation names. -/
theorem seen_name (z : Site) {x : Id} (names : Names z.cx z.rela x) {f : Std.U8} (at_ : z.cx.global_flags.val[x.val]? = some f) : Seen z (some x) f := by
  obtain ⟨u,ru,vu⟩ := symbol z.rela
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row z.rela).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  refine ⟨by simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,names _ cast],?_,by simp⟩
  rintro _ ⟨⟩
  simp [Slice.index_usize,same_index,at_]

/-- No other module takes over the symbol with this place, and none defines it. -/
def Inside (cx : FileCx) (n : Nat) : Prop := ∀ (si : Std.Usize) g, si.val = n → FileCx.global cx si = ok (some g) →
  ∀ f, cx.global_flags.val[g.val]? = some f → f &&& 1#u8 = 0#u8 ∧ f &&& 8#u8 = 0#u8

theorem Seen.inside (s : Seen z g f) (own : Inside z.cx (row z.rela).symbol) : f &&& 1#u8 = 0#u8 ∧ f &&& 8#u8 = 0#u8 := by
  cases g with
  | none => rw [s.none_ rfl]; decide
  | some x =>
    obtain ⟨u,ru,vu⟩ := symbol z.rela
    have cast : (UScalar.cast .Usize u : Std.Usize).val = (row z.rela).symbol := by
      rw [UScalar.cast_val_eq,← vu]
      exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
    have global := s.global
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok] at global
    refine own _ x cast global f ?_
    have := s.flags x rfl
    rw [← same_index x]
    unfold Slice.index_usize at this
    split at this
    · simp at this
    · rename_i y h; rw [show y = f by simpa using this] at h; simpa using h

/-- One use of a symbol. -/
theorem uses_notes {x : Id} {ks : List ImportKind} {a b : Demands} (h : Adds x ks a b) (few : ks.length ≤ 2) : Notes (ks.map (x,·)) [] [] a b := adds_notes h few

/-- An empty filter leaves out nothing. -/
theorem filtered (a : Demands) (h : Honest a) : ∃ o b, import_filter.ImportFilter.keys a.filter = ok o ∧
    (if core.option.Option.is_none o.1 = true then Demands.filter_imports { a with filter := o.2 o.1 } else ok { a with filter := o.2 o.1 }) = ok b ∧
      Honest b ∧ b = { a with filter := b.filter } := by
  cases e : a.filter with
  | some keys =>
    refine ⟨_,a,by simp only [import_filter.ImportFilter.keys,core.option.Option.as_mut,lift,uncurry,bind_ok,bind_tc_ok]; rfl,?_,h,rfl⟩
    simp only [core.option.Option.as_mut,core.option.Option.is_none,Bool.false_eq_true,ite_false]
    cases a; simp_all
  | none =>
    refine ⟨_,{ a with filter := some (Array.repeat 128#usize core.num.U64.MAX) },by simp only [import_filter.ImportFilter.keys,core.option.Option.as_mut,lift,uncurry,bind_ok,bind_tc_ok]; rfl,?_,?_,rfl⟩
    · simp only [core.option.Option.as_mut,core.option.Option.is_none,ite_true,Demands.filter_imports,import_filter.ImportFilter.enable,Option.isNone,bind_ok,bind_tc_ok]
    · intro keys is x mem x' k same
      have is : keys = Array.repeat 128#usize core.num.U64.MAX := by simpa using is.symm
      subst is
      have : x = core.num.U64.MAX := by simpa [Array.repeat] using mem
      rw [this] at same
      have small := number_small k
      have : x'.val < 2^32 := x'.hBounds
      have : (core.num.U64.MAX).val = 2^64-1 := rfl
      omega

/-- The address of a library's symbol that has to be fixed: a copy, or a PLT entry. -/
theorem address_import_adds (a : Demands) (h : Honest a) (room : a.imports.val.length + 1 < Std.Usize.max) (x : Id) :
    ∃ b, Demands.address_import a x = ok b ∧ Adds x [.Direct,.AbsRef] a b := by
  obtain ⟨o,a1,e,first,h1,same⟩ := filtered a h
  have listed_ : a1.imports = a.imports := by rw [same]
  obtain ⟨b,rb,xb⟩ := import_adds a1 h1 (by rw [listed_]; omega) x .Direct
  obtain ⟨c,rc,xc⟩ := import_adds b xb.honest (by have := xb.grown; rw [listed_] at this; simp at this; omega) x .AbsRef
  refine ⟨c,?_,?_⟩
  · unfold Demands.address_import
    simp only [e,uncurry,bind_ok,bind_tc_ok]
    simp only [first,rb,rc,bind_ok,bind_tc_ok]
  · have both := xb.trans xc
    refine ⟨both.honest,?_,?_,?_⟩
    · intro y; rw [both.listed,listed_]; rfl
    · have := both.rest; rw [same] at this; exact this
    · have := both.grown; rw [listed_] at this; exact this

/-- Two uses of a symbol, in this order. -/
theorem fixed_adds (a : Demands) (h : Honest a) (room : a.imports.val.length + 1 < Std.Usize.max) (x : Id) :
    ∃ b c, Demands.import a x .Direct = ok b ∧ Demands.import b x .AbsRef = ok c ∧ Adds x [.Direct,.AbsRef] a c := by
  obtain ⟨b,rb,xb⟩ := import_adds a h (by omega) x .Direct
  obtain ⟨c,rc,xc⟩ := import_adds b xb.honest (by have := xb.grown; simp at this; omega) x .AbsRef
  exact ⟨b,c,rb,rc,xb.trans xc⟩

/-- The address of a symbol of the image, in a field that the loader leaves alone. -/
theorem own_absolute (s : Seen z g f) (own : f &&& 1#u8 = 0#u8 ∧ f &&& 8#u8 = 0#u8) (names : Std.U32 → Result String) (a : Demands) :
    Demands.absolute_field a z false names = ok (.Ok (),a) := by
  unfold Demands.absolute_field
  simp only [s.dso,s.interposable,own.1,own.2,ite_true,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_self]

/-- The address of a library's symbol. -/
theorem library_absolute {x : Id} (s : Seen z (some x) f) (dynamic : f &&& 8#u8 ≠ 0#u8) (names : Std.U32 → Result String) (a : Demands) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) : ∃ b, Demands.absolute_field a z false names = ok (.Ok (),b) ∧ Adds x [.Direct,.AbsRef] a b := by
  obtain ⟨b,c,rb,rc,adds⟩ := fixed_adds a h room x
  refine ⟨c,?_,adds⟩
  unfold Demands.absolute_field
  simp only [s.dso,dynamic,ite_false,bind_ok,bind_tc_ok,Bool.false_eq_true,rb,rc]

/-- The address of a weak name without a definition, which is zero. LLD mode lists the name. -/
theorem missing_absolute {x : Id} (s : Seen z (some x) f) (static : f &&& 8#u8 = 0#u8) (names : Std.U32 → Result String) (a : Demands) (h : Honest a)
    (room : a.relaxed_imports.val.length < Std.Usize.max) : ∃ b, Demands.absolute_field a z false names = ok (.Ok (),b) ∧ Notes [] [] [] a b := by
  have still : ∃ b, (ok (.Ok (),a) : Result (core.result.Result Unit anyhow.Error × Demands)) = ok (.Ok (),b) ∧ Notes [] [] [] a b := ⟨a,rfl,Notes.none h⟩
  unfold Demands.absolute_field
  simp only [s.dso,s.interposable,s.flags_,static,GF.2.2.2.2.2,lift,ite_true,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  split
  swap
  · exact still
  split
  · exact still
  split
  swap
  · exact still
  rename_i y _ _
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.relaxed_imports y room)
  refine ⟨{a with relaxed_imports := v},by simp only [push,bind_ok,bind_tc_ok],⟨h,by simp,by simp,by simp,by simp,rfl,by simp [is],by simp [called],rfl,rfl⟩⟩

/-- The distance to a symbol of the image. It is wrong for a symbol that does not move with a position-independent one. -/
theorem own_distance (s : Seen z g f) (own : f &&& 1#u8 = 0#u8 ∧ f &&& 8#u8 = 0#u8) (global : g ≠ none) (moving : z.cx.common.pic = true → f &&& 14#u8 ≠ 2#u8)
    (names : Std.U32 → Result String) (a : Demands) : Demands.pc_relative a z names = ok (.Ok (),a) := by
  cases g with
  | none => exact absurd rfl global
  | some x =>
  have three : f &&& 3#u8 ≠ 1#u8 := by
    have all : ∀ b : BitVec 8, b &&& 1#8 = 0#8 → b &&& 3#8 ≠ 1#8 := by decide +kernel
    exact fun h => all f.bv ((UScalar.eq_equiv_bv_eq _ _).mp own.1) ((UScalar.eq_equiv_bv_eq _ _).mp h)
  have weak : f &&& 33#u8 ≠ 33#u8 := by
    have all : ∀ b : BitVec 8, b &&& 1#8 = 0#8 → b &&& 33#8 ≠ 33#8 := by decide +kernel
    exact fun h => all f.bv ((UScalar.eq_equiv_bv_eq _ _).mp own.1) ((UScalar.eq_equiv_bv_eq _ _).mp h)
  have absolute (p : z.cx.common.pic = true) : absolute_global f = ok false := by
    simp only [absolute_global,GF.2.1,GF.2.2.1,GF.2.2.2.1,show (2#u8 ||| 4#u8 : Std.U8) = 6#u8 from by decide,show (6#u8 ||| 8#u8 : Std.U8) = 14#u8 from by decide,
      lift,bind_ok,bind_tc_ok,moving p,decide_false]
  have dso : Site.pc_relative_dso z names = ok (.Ok none) := by
    unfold Site.pc_relative_dso
    simp only [s.global,bald_input_types.GlobalId.index,s.flags x rfl,Site.shared,GF.1,GF.2.1,GF.2.2.2.1,GF.2.2.2.2.2,own.2,three,weak,lift,bind_ok,bind_tc_ok,
      show (1#u8 ||| 2#u8 : Std.U8) = 3#u8 from by decide,show (1#u8 ||| 32#u8 : Std.U8) = 33#u8 from by decide,ite_false,bne_self_eq_false,core.bool.Bool.then_some,Bool.false_eq_true,ite_self]
    split
    · rename_i p; simp only [absolute p,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  unfold Demands.pc_relative
  simp only [dso,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]

/-- The distance from an executable to a symbol that the loader binds: a library's symbol, or a weak name without a definition at fixed addresses. -/
theorem far_distance {x : Id} (s : Seen z (some x) f) (program : z.cx.shared = false) (sound : f &&& 8#u8 ≠ 0#u8 ∧ f &&& 32#u8 = 0#u8 ∨ z.cx.common.pic = false)
    (names : Std.U32 → Result String) (a : Demands) (h : Honest a) (room : a.imports.val.length + 1 < Std.Usize.max) :
    ∃ b, Demands.pc_relative a z names = ok (.Ok (),b) ∧ Notes ((if f &&& 8#u8 = 0#u8 then [] else [.Direct,.AbsRef] : List ImportKind).map (x,·)) [] [] a b := by
  have dso : Site.pc_relative_dso z names = ok (.Ok (if f &&& 8#u8 = 0#u8 then none else some x)) := by
    have pick : core.bool.Bool.then_some (f &&& 8#u8 != 0#u8) x = ok (if f &&& 8#u8 = 0#u8 then none else some x) := by
      by_cases h : f &&& 8#u8 = 0#u8 <;> simp [h,core.bool.Bool.then_some]
    unfold Site.pc_relative_dso
    simp only [s.global,bald_input_types.GlobalId.index,s.flags x rfl,Site.shared,GF.1,GF.2.1,GF.2.2.2.1,GF.2.2.2.2.2,program,lift,bind_ok,bind_tc_ok,pick,
      show (1#u8 ||| 2#u8 : Std.U8) = 3#u8 from by decide,show (1#u8 ||| 32#u8 : Std.U8) = 33#u8 from by decide,Bool.false_eq_true,ite_false]
    rcases sound with ⟨dynamic,strong⟩ | fixed
    · have weak : f &&& 33#u8 ≠ 33#u8 := by
        have all : ∀ b : BitVec 8, b &&& 32#8 = 0#8 → b &&& 33#8 ≠ 33#8 := by decide +kernel
        exact fun h => all f.bv ((UScalar.eq_equiv_bv_eq _ _).mp strong) ((UScalar.eq_equiv_bv_eq _ _).mp h)
      have moving : f &&& 14#u8 ≠ 2#u8 := by
        have all : ∀ b : BitVec 8, b &&& 8#8 ≠ 0#8 → b &&& 14#8 ≠ 2#8 := by decide +kernel
        exact fun h => all f.bv (fun e => dynamic ((UScalar.eq_equiv_bv_eq _ _).mpr e)) ((UScalar.eq_equiv_bv_eq _ _).mp h)
      have absolute : absolute_global f = ok false := by
        simp only [absolute_global,GF.2.1,GF.2.2.1,GF.2.2.2.1,show (2#u8 ||| 4#u8 : Std.U8) = 6#u8 from by decide,show (6#u8 ||| 8#u8 : Std.U8) = 14#u8 from by decide,
          lift,bind_ok,bind_tc_ok,moving,decide_false]
      simp only [absolute,weak,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_self]
    · simp only [fixed,Bool.false_eq_true,ite_false]
  unfold Demands.pc_relative
  simp only [dso,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
  by_cases static : f &&& 8#u8 = 0#u8
  · simp only [static,ite_true]
    exact ⟨a,rfl,Notes.none h⟩
  · obtain ⟨b,rb,adds⟩ := address_import_adds a h room x
    simp only [static,ite_false,rb,bind_ok,bind_tc_ok]
    exact ⟨b,rfl,adds_notes adds (by simp)⟩

/-- A load of an address from the GOT. -/
theorem address_noted (s : Seen z g f) (bound : f &&& 1#u8 = 0#u8 ∨ f &&& 2#u8 = 0#u8) {t : GotTarget} (target : Site.got_target z = ok t) (a : Demands) (h : Honest a)
    (space : a.got.val.length < Std.Usize.max) (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, Demands.got_address a z = ok b ∧ Notes ((if f &&& 1#u8 = 0#u8 then [] else g.toList).map (·,.Got)) [.Addr t] [] a b := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.got (GotEntry.Addr t) space)
  have keep : core.option.Option.filter Demands.got_address.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GlobalIdBool (if f &&& 1#u8 = 0#u8 then none else g) z =
      ok (if f &&& 1#u8 = 0#u8 then none else g) := by
    split
    · rfl
    rename_i on
    cases g with
    | none => rfl
    | some x =>
    have eighteen : f &&& 18#u8 ≠ 18#u8 := by
      have all : ∀ b : BitVec 8, b &&& 2#8 = 0#8 → b &&& 18#8 ≠ 18#8 := by decide +kernel
      exact fun h => all f.bv ((UScalar.eq_equiv_bv_eq _ _).mp (bound.resolve_left on)) ((UScalar.eq_equiv_bv_eq _ _).mp h)
    simp only [core.option.Option.filter,Demands.got_address.closure.Insts.CoreOpsFunctionFnOnceTupleShared5GlobalIdBool.call_once,s.flags_,GF.2.1,GF.2.2.2.2.1,lift,bind_ok,bind_tc_ok,
      show (16#u8 ||| 2#u8 : Std.U8) = 18#u8 from by decide,eighteen,ne_eq,not_false_eq_true,bne_iff_ne,ite_true,decide_true]
  unfold Demands.got_address Demands.slot
  simp only [s.interposable,keep,target,push,slot_import,Demands.import_if,bind_ok,bind_tc_ok]
  by_cases off : f &&& 1#u8 = 0#u8
  · simp only [off,ite_true]
    exact ⟨{a with got := v},rfl,h,by simp,by simp [is],by simp,by simp,rfl,by simp,by simp [called],rfl,rfl⟩
  simp only [off,ite_false]
  cases g with
  | none => exact absurd (by rw [s.none_ rfl]; decide) off
  | some x =>
  obtain ⟨b,rb,adds⟩ := import_adds {a with got := v} h room x .Got
  refine ⟨b,rb,adds.honest,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y; rw [adds.listed]; simp [Prod.ext_iff]
  · rw [adds.rest]; simp [is]
  · have := adds.grown; simp at this ⊢; omega
  · rw [adds.rest]; simp
  · rw [adds.rest]
  · rw [adds.rest]; exact Nat.le_succ _
  · rw [adds.rest]; exact Nat.le_succ _
  · constructor <;> rw [adds.rest]

/-- A word with an address that GNU mode leaves to the loader. -/
theorem word_noted (s : Seen z g f) (left : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a) (space : a.absolute.val.length < Std.Usize.max) (room : a.imports.val.length < Std.Usize.max) :
    ∃ v b, alloc.vec.Vec.push a.absolute left = ok v ∧ Demands.absolute_word {a with absolute := v} z = ok b ∧
      Notes ((if f &&& 1#u8 = 0#u8 then [] else g.toList).map (·,.AbsRef)) [] [left] a b := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute left space)
  unfold Demands.absolute_word
  simp only [s.interposable,Demands.import_if,bind_ok,bind_tc_ok]
  by_cases off : f &&& 1#u8 = 0#u8
  · simp only [off,ite_true]
    exact ⟨v,{a with absolute := v},push,rfl,h,by simp,by simp,by simp,by simp [is],rfl,by simp,by simp [called],rfl,rfl⟩
  simp only [off,ite_false]
  cases g with
  | none => exact absurd (by rw [s.none_ rfl]; decide) off
  | some x =>
  obtain ⟨b,rb,adds⟩ := import_adds {a with absolute := v} h room x .AbsRef
  refine ⟨v,b,push,rb,adds.honest,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y; rw [adds.listed]; simp [Prod.ext_iff]
  · rw [adds.rest]; simp
  · have := adds.grown; simp at this ⊢; omega
  · rw [adds.rest]; simp [is]
  · rw [adds.rest]
  · rw [adds.rest]; exact Nat.le_succ _
  · rw [adds.rest]; exact Nat.le_succ _
  · constructor <;> rw [adds.rest]

end Scan.Loop
