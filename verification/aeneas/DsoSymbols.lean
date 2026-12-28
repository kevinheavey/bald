import DsoKeys
import DsoStrings

/-! What each symbol of a library adds to the list of names. -/
open Aeneas Aeneas.Std Result ParseRun HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_elf_abi (Sym)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The lookup reads the same tables as the scan. -/
structure Matches (d : Dynsyms (σ := σ)) (l : Lookup) : Prop where
  strtab : l.strtab = d.strtab
  versym : l.versym = d.library.versym
  versions : l.versions = d.library.versions
  first : l.first_global = d.first
  sparc : l.sparc = true ↔ d.library.ehdr.e_machine = bald_elf_types.EM_SPARCV9

omit [Foreign σ] [Calls σ] in
theorem again (b : KeyListBuilder) : KeyListBuilder.mk b.keys b.symbols b.versioned b.bytes b.later b.pairs = b := by cases b; rfl

/-- What a symbol adds to the list. -/
structure Adds (l : Lookup) (i : Nat) (y : Sym) (b b' : KeyListBuilder) : Prop where
  sound : b'.Sound
  later : b'.later = b.later
  names : b'.names = b.names ++ plainOf l i y
  written : b'.written = b.written ++ versionedOf l i y

theorem Adds.none {l : Lookup} {i : Nat} {y : Sym} {b : KeyListBuilder} (sound : b.Sound) (not : ¬ Shown l i y) : Adds l i y b b :=
  ⟨sound,rfl,by simp [plainOf,not],by simp [versionedOf,not]⟩

theorem supplied_else {α ε F : Type} {f : core.ops.function.FnOnce F Unit ε} {o : Option α} {e : F} {v}
    (h : core.option.Option.ok_or_else f o e = ok (.Ok v)) : o = some v := by
  cases o with
  | none =>
    unfold core.option.Option.ok_or_else at h
    obtain ⟨_,_,h⟩ := bind_ok.mp h
    cases same h
  | some x => cases same h; rfl

theorem symbol_ok (host : Host σ) {d : Dynsyms (σ := σ)} {l : Lookup} (tables : Matches d l) {i : Std.Usize} {y : Sym}
    {part part' : DynsymPart} (run : d.symbol i y part = ok (.Ok (),part')) (small : i.val < 2^32) (sound : part.keys.Sound) :
    Adds l i.val y part.keys part'.keys := by
  unfold Dynsyms.symbol at run
  simp only [again] at run
  peel run with reservation kind
  have reserved : reservation = true ↔ l.sparc = true ∧ y.st_info &&& 15#u8 = 13#u8 := by
    rw [tables.sparc]
    rcases tested kind with ⟨yes,kind⟩ | ⟨no,kind⟩
    · peel kind with k is
      cases same is
      rw [← same kind]; simp [yes]
    · rw [← same kind]; simp [no]
  rcases tested run with ⟨low,run⟩ | ⟨high,run⟩
  · cases same run
    refine .none sound fun shown => ?_
    have := shown.1.1
    rw [tables.first] at this
    exact absurd low (Nat.not_lt.mpr this)
  rcases tested run with ⟨yes,run⟩ | ⟨notReserved,run⟩
  · cases same run
    exact .none sound fun shown => shown.1.2.1 (reserved.mp yes)
  peel run with b binding
  obtain ⟨b',bound,isB⟩ := binding_exact y
  obtain rfl := same (bound.symm.trans binding)
  rcases tested run with ⟨local_,run⟩ | ⟨global,run⟩
  · have notShown : ¬ Shown l i.val y := fun shown => shown.1.2.2.1 (by rw [← isB,local_,bald_elf_types.STB_LOCAL]; rfl)
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · reject run
    · cases same run; exact .none sound notShown
  peel run with vis see
  cases same see
  peel run with hides which
  rcases tested run with ⟨hidden,run⟩ | ⟨seen,run⟩
  · cases same run
    refine .none sound fun shown => ?_
    have one := shown.1.2.2.2.1
    have two := shown.1.2.2.2.2.1
    split at which
    · exact one (by assumption)
    · exact two (by assumption)
    · cases same which; cases hidden
  peel run with off cast
  cases same cast
  peel run with o text
  peel run with r give
  peel run with cf go
  obtain ⟨name_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    peel run with r1 back
    cases same run
    exact (residual back).elim
  have is := supplied_else give
  subst is
  have spells := (name_ok host text).2
  have spells : name_.val = spelled l.strtab.val y.st_name.val := by
    rw [spells,tables.strtab]
    exact congrArg _ (by simp)
  peel run with e empty
  have empty : e = true ↔ name_.val = [] := by
    unfold core.slice.Slice.is_empty at empty
    rw [← same empty]; simp
  rcases tested run with ⟨yes,run⟩ | ⟨full,run⟩
  · cases same run
    exact .none sound fun shown => shown.2 (by rw [← spells]; exact empty.mp yes)
  have full : name_.val ≠ [] := fun h => full (empty.mpr h)
  peel run with u undef
  have undef : u = true ↔ y.st_shndx = 0#u16 := by
    rw [← same undef]; simp [bald_elf_abi.SHN_UNDEF]
  rcases tested run with ⟨yes,run⟩ | ⟨here,run⟩
  · -- An undefined symbol leaves the list as it is.
    have kept : part'.keys = part.keys := by
      peel run with o1 look
      peel run with index stripped
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · peel run with o2 needs
        peel run with o3 deref_
        peel run with names given_
        peel run with gap test
        peel run with i4 wide
        peel run with o4 entry_
        peel run with o5 copy_
        peel run with need_ flat
        peel run with o6 other
        peel run with r1 give1
        peel run with cf go
        obtain ⟨nv,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
        case inr =>
          peel run with r2 back
          cases same run
          exact (residual back).elim
        peel run with i5 a1
        peel run with v a2
        peel run with i6 a3
        peel run with i7 a4
        peel run with s a5
        peel run with drk a6
        peel run with i8 a7
        peel run with v1 a8
        cases same run
        rfl
      · peel run with i4 a1
        peel run with v a2
        peel run with i5 a3
        peel run with i6 a4
        peel run with s a5
        peel run with drk a6
        peel run with i7 a7
        peel run with v1 a8
        cases same run
        rfl
    rw [kept]
    exact .none sound fun shown => shown.1.2.2.2.2.2 (undef.mp yes)
  have here : y.st_shndx ≠ 0#u16 := fun h => here (undef.mpr h)
  have shown : Shown l i.val y := by
    refine ⟨⟨?_,fun h => notReserved (reserved.mpr h),?_,?_,?_,here⟩,by rw [← spells]; exact full⟩
    · rw [tables.first]; exact Nat.not_lt.mp high
    · intro zero
      exact global (UScalar.eq_of_val_eq (by rw [isB,zero,bald_elf_types.STB_LOCAL]; rfl))
    · intro one; rw [one] at which; cases same which; exact seen rfl
    · intro two; rw [two] at which; cases same which; exact seen rfl
  peel run with kind_ typed
  peel run with common is_common
  peel run with o1 look
  peel run with raw take
  peel run with hide hide_
  peel run with mask mask_
  peel run with vndx strip
  cases same hide_
  cases same mask_
  cases same strip
  have isRaw : raw = version l i.val := by
    rw [← same take,version,tables.versym]
    cases h : d.library.versym with
    | none => rw [h] at look; cases same look; rfl
    | some v =>
      rw [h] at look
      have := (show _ = ok (v.val[i.val]?) from by
        show Dynsyms.symbol.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once i v = _
        unfold Dynsyms.symbol.closure_6.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once
        simp only [get_index,Std.bind_ok]
        simp [core.option.Option.copied]).symm.trans look
      rw [← same this]
      show _ = (v.val[i.val]?).getD 0#u16
      cases v.val[i.val]? <;> rfl
  subst isRaw
  have finish (version_ : Option (Slice Std.U8)) (klb : KeyListBuilder)
      (push : part.keys.push name_ i (version l i.val &&& bald_elf_types.VERSYM_HIDDEN != 0#u16) version_ = ok klb)
      (is : version_.map (·.val) = if 1 < versionOf l i.val then called l (versionOf l i.val) else none) : Adds l i.val y part.keys klb := by
    obtain ⟨a,b,c,d⟩ := push_ok push small sound
    refine ⟨a,b,?_,?_⟩
    · rw [c,plainOf,spells]
      congr 1
      rw [bald_elf_types.VERSYM_HIDDEN]
      by_cases h : version l i.val &&& 32768#u16 = 0#u16 <;> simp [h,shown]
    · rw [d,versionedOf,spells]
      congr 1
      by_cases big : 1 < versionOf l i.val
      · rw [ite_eq_left big] at is
        rw [ite_eq_left ⟨shown,big⟩,← is]
        cases version_ <;> simp
      · rw [ite_eq_right big] at is
        rw [ite_eq_right fun h => big h.2]
        cases version_ with
        | none => rfl
        | some v => cases is
  have above : (version l i.val &&& ~~~ bald_elf_types.VERSYM_HIDDEN) > bald_elf_types.VER_NDX_GLOBAL ↔ 1 < versionOf l i.val := by
    rw [bald_elf_types.VERSYM_HIDDEN,bald_elf_types.VER_NDX_GLOBAL,← versym_index]
    exact Iff.rfl
  -- What is left is the same in each branch.
  have some_ {F : Type} {n : Std.Usize} {o2 o3 o4 r1 cf1} {f : core.ops.function.FnOnce F Unit anyhow.Error} {e : F}
      (wide : lift (core.convert.num.FromUsizeU16.from (version l i.val &&& ~~~ bald_elf_types.VERSYM_HIDDEN)) = ok n)
      (a : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (Slice Std.U8))) d.library.versions n = ok o2)
      (b : core.option.Option.copied (core.option.Option.Insts.CoreMarkerCopy (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))) o2 = ok o3)
      (c : core.option.OptionOption.flatten o3 = ok o4) (give : core.option.Option.ok_or_else f o4 e = ok r1)
      (go : core.result.Result.Insts.CoreOpsTry.branch r1 = ok (.Continue cf1)) (big : 1 < versionOf l i.val) :
      (some cf1).map (·.val) = if 1 < versionOf l i.val then called l (versionOf l i.val) else none := by
    obtain ⟨_,rfl,same_⟩ | ⟨_,_,no⟩ := branched.mp go
    · cases same_
      have is := supplied_else give
      subst is
      obtain ⟨o,name_,called_⟩ := name_exact l (version l i.val &&& ~~~ bald_elf_types.VERSYM_HIDDEN)
      have run : l.version_name (version l i.val &&& ~~~ bald_elf_types.VERSYM_HIDDEN) = ok (some cf1) := by
        unfold Lookup.version_name
        rw [tables.versions]
        exact (Straight.pass wide _).trans ((Straight.pass a _).trans ((Straight.pass b _).trans c))
      obtain rfl := same (name_.symm.trans run)
      rw [called_,ite_eq_left big,← versym_index,bald_elf_types.VERSYM_HIDDEN]
    · cases no
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · iterate 7 (replace run := bind_ok.mp run; obtain ⟨_,_,run⟩ := run)
        cases same run
      · rcases tested run with ⟨big,run⟩ | ⟨little,run⟩
        · peel run with i7 wide
          peel run with o2 a
          peel run with o3 b
          peel run with o4 c
          peel run with r1 give
          peel run with cf1 go
          cases cf1 with
          | Break e =>
            obtain ⟨_,_,no⟩ | ⟨_,rfl,no⟩ := branched.mp go
            · cases no
            cases no
            peel run with r2 back
            cases same run
            exact (residual back).elim
          | Continue v =>
            have is := some_ wide a b c give go (above.mp big)
            peel run with held x1
            peel run with klb push
            peel run with b5 x2
            cases same run
            exact finish _ _ push is
        · peel run with held x1
          peel run with klb push
          peel run with b5 x2
          cases same run
          exact finish _ _ push (by rw [ite_eq_right fun h => little (above.mpr h)]; rfl)
    · rcases tested run with ⟨big,run⟩ | ⟨little,run⟩
      · peel run with i7 wide
        peel run with o2 a
        peel run with o3 b
        peel run with o4 c
        peel run with r1 give
        peel run with cf1 go
        cases cf1 with
        | Break e =>
          obtain ⟨_,_,no⟩ | ⟨_,rfl,no⟩ := branched.mp go
          · cases no
          cases no
          peel run with r2 back
          cases same run
          exact (residual back).elim
        | Continue v =>
          have is := some_ wide a b c give go (above.mp big)
          peel run with held x1
          peel run with klb push
          peel run with b5 x2
          cases same run
          exact finish _ _ push is
      · peel run with held x1
        peel run with klb push
        peel run with b5 x2
        cases same run
        exact finish _ _ push (by rw [ite_eq_right fun h => little (above.mpr h)]; rfl)
  · rcases tested run with ⟨big,run⟩ | ⟨little,run⟩
    · peel run with i7 wide
      peel run with o2 a
      peel run with o3 b
      peel run with o4 c
      peel run with r1 give
      peel run with cf1 go
      cases cf1 with
      | Break e =>
        obtain ⟨_,_,no⟩ | ⟨_,rfl,no⟩ := branched.mp go
        · cases no
        cases no
        peel run with r2 back
        cases same run
        exact (residual back).elim
      | Continue v =>
        have is := some_ wide a b c give go (above.mp big)
        peel run with held x1
        peel run with klb push
        peel run with b5 x2
        cases same run
        exact finish _ _ push is
    · peel run with held x1
      peel run with klb push
      peel run with b5 x2
      cases same run
      exact finish _ _ push (by rw [ite_eq_right fun h => little (above.mpr h)]; rfl)

#print axioms symbol_ok

end bald_dynamic
