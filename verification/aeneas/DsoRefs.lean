import DsoSymbols
import DsoVersym

/-! The names that a library asks others for. -/
open Aeneas Aeneas.Std Result ParseRun HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_elf_abi (Sym)
open bald_dso_definitions bald_dso_tables
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A visible symbol with a name and without a definition. -/
def Wants (l : Lookup) (i : Nat) (y : Sym) : Prop :=
  l.first_global.val ≤ i ∧ ¬ (l.sparc = true ∧ y.st_info &&& 15#u8 = 13#u8) ∧ y.st_info.val / 16 ≠ 0 ∧
    y.st_other &&& 3#u8 ≠ 1#u8 ∧ y.st_other &&& 3#u8 ≠ 2#u8 ∧ y.st_shndx = 0#u16 ∧ spelled l.strtab.val y.st_name.val ≠ []

/-- The name of the version that an index of a request stands for. Before the end of the list, LLD's rules take an index without a version for an empty name. -/
def meant (lld : Bool) (names : List (Option NeededVersion)) (i : Nat) : Option (List Std.U8) :=
  ((held names i).map (·.«name».val)).or (if lld = true ∧ i < names.length then some [] else none)

theorem meant_held {lld : Bool} {names : List (Option NeededVersion)} {i : Nat} {v} (h : held names i = some v) : meant lld names i = some v.«name».val := by
  rw [meant,h]; rfl

theorem meant_gnu (names : List (Option NeededVersion)) (i : Nat) : meant false names i = (held names i).map (·.«name».val) := by simp [meant]

open Classical in
/-- What it asks for: its name, with the version that `names` has for its index. -/
noncomputable def asksOf (lld : Bool) (l : Lookup) (names : List (Option NeededVersion)) (i : Nat) (y : Sym) : List (List Std.U8 × DsoRefKind) :=
  if Wants l i y then
    [(spelled l.strtab.val y.st_name.val ++ (if 1 < versionOf l i then (meant lld names (versionOf l i)).elim [] (fun v => 64#u8 :: v) else []),
      if y.st_info.val / 16 = 2 then .Weak else .Strong)]
  else []

def named_refs (v : alloc.vec.Vec DsoRef) : List (List Std.U8 × DsoRefKind) := v.val.map fun r => (r.«name».val,r.kind)

/-- The names of a scan so far. The versions are read only once. -/
structure Refs (names : alloc.vec.Vec (Option NeededVersion)) (added : List (List Std.U8 × DsoRefKind)) (p p' : DynsymPart) : Prop where
  cached : p'.verneed_names = none ∨ p'.verneed_names = some names
  refs : named_refs p'.refs = named_refs p.refs ++ added

/-- A successful spelling uses the entire prefix and the entire tail of
the allocation. The one byte between them keeps the initial '@'. -/
theorem spelled_ok (joins : Joins σ) {c : bald_input_storage.LinkStorage (σ := σ) × Slice Std.U8}
    {v : NeededVersion} {s} (h : Dynsyms.symbol.closure_5.Insts.CoreOpsFunctionFnOnceTupleNeededVersionShared5SliceU8.call_once c v = ok s) :
    s.val = c.2.val ++ 64#u8 :: v.«name».val := by
  unfold Dynsyms.symbol.closure_5.Insts.CoreOpsFunctionFnOnceTupleNeededVersionShared5SliceU8.call_once versioned_reference at h
  peel h with a add1
  peel h with n add2
  peel h with dst allocated
  have filled := joins.fill allocated
  have inside : (Slice.len c.2).val ≤ dst.length := by
    change c.2.val.length ≤ dst.val.length
    by_contra outside
    simp [core.slice.Slice.split_at_mut,outside] at h
  obtain ⟨⟨⟨base,tail⟩,back⟩,cut,l,r,_,rest,join⟩ := Straight.result (core.slice.Slice.split_at_mut.spec dst (Slice.len c.2) inside)
  obtain ⟨_,copy,rfl⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 base c.2 l)
  simp only [cut,Std.bind_ok,uncurry,copy] at h
  have one : 1 ≤ tail.length := by
    by_contra empty
    simp [core.slice.index.Slice.index_mut,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,empty] at h
  obtain ⟨⟨w,put⟩,at_,_,size,set⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨1#usize⟩ tail one)
  simp only [core.slice.index.Slice.index_mut,at_,Std.bind_ok,uncurry] at h
  peel h with word copied
  cases same h
  unfold core.slice.Slice.copy_from_slice at copied
  split at copied
  · next equal =>
    cases same copied
    have eq : w.val.length = v.«name».val.length := congrArg UScalar.val equal
    have count : tail.val.length = n.val - c.2.val.length := by rw [rest,filled]; simp
    have tail_ : (put v.«name»).val = 64#u8 :: v.«name».val := by
      rw [set]
      change w.val.length = tail.val.length - 1 at size
      change 1 ≤ tail.val.length at one
      rw [List.setSlice!,rest,filled]
      simp [List.drop_replicate,List.take_replicate,show n.val - c.2.val.length = v.«name».val.length + 1 by omega]
    have kept : (put v.«name»).length = dst.length - (Slice.len c.2).val := by
      rw [← r]
      change (put _).val.length = tail.val.length
      change w.val.length = tail.val.length - 1 at size
      change 1 ≤ tail.val.length at one
      rw [tail_]
      simp only [List.length_cons]
      omega
    rw [(join c.2 (put v.«name») rfl kept).1,tail_]
  · exact (failed copied).elim

/-- The version that an index names, when the scan goes on. -/
theorem need_ok {names : Slice (Option NeededVersion)} {index : Std.U16} {n : Std.Usize} {o4 o5 need o6 r1 nv} {F : Type}
    {f : core.ops.function.FnOnce F Unit anyhow.Error} {e : F}
    (wide : lift (core.convert.num.FromUsizeU16.from index) = ok n)
    (a : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option NeededVersion)) names n = ok o4)
    (b : core.option.Option.copied (core.option.Option.Insts.CoreMarkerCopy NeededVersion.Insts.CoreMarkerCopy) o4 = ok o5)
    (c : core.option.OptionOption.flatten o5 = ok need)
    {lld gap : Bool} (test : (if lld = true then do
        let i4 := Slice.len names
        let i5 ← lift (core.convert.num.FromUsizeU16.from index)
        ok (decide (i4 > i5)) else ok false) = ok gap)
    (d : core.option.Option.or_else Dynsyms.symbol.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionNeededVersion need gap = ok o6)
    (give : core.option.Option.ok_or_else f o6 e = ok r1)
    (go : core.result.Result.Insts.CoreOpsTry.branch r1 = ok (.Continue nv)) : meant lld names.val index.val = some nv.«name».val := by
  obtain ⟨_,rfl,same_⟩ | ⟨_,_,no⟩ := branched.mp go
  case inr => cases no
  cases same_
  have is := supplied_else give
  subst is
  rw [get_index] at a
  have w : n.val = index.val := by
    rw [← same wide]
    show (index.bv.setWidth _).toNat = index.bv.toNat
    rw [BitVec.toNat_setWidth]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le index.bv.isLt (Nat.pow_le_pow_right (by decide) ?_))
    rcases System.Platform.numBits_eq with h | h <;> rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl,h] <;> decide
  have isHeld : need = held names.val index.val := by
    rw [← same c,held,← w,same a]
    cases o4 with
    | none => simp [core.option.Option.copied] at b; subst b; rfl
    | some x => simp [core.option.Option.copied] at b; subst b; rfl
  cases need with
  | some x => cases same d; exact meant_held isHeld.symm
  | none =>
    have isGap : gap = true := by
      cases gap with
      | true => rfl
      | false =>
        have : core.option.Option.or_else Dynsyms.symbol.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionNeededVersion none false = ok none := by
          simp [core.option.Option.or_else,Dynsyms.symbol.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionNeededVersion.call_once,
            core.bool.Bool.then]
        cases same (this.symm.trans d)
    subst isGap
    have empty_ : nv.«name».val = [] := by
      simp [core.option.Option.or_else,Dynsyms.symbol.closure_3.Insts.CoreOpsFunctionFnOnceTupleOptionNeededVersion.call_once,
        core.bool.Bool.then,P.Insts.CoreOpsFunctionFnOnceTupleNeededVersion.call_once,NeededVersion.Insts.CoreDefaultDefault.default] at d
      peel d with value made
      peel made with s empty
      cases same made
      cases same d
      show s.val = []
      rw [← same empty]; rfl
    rcases tested test with ⟨yes,test⟩ | ⟨_,test⟩
    · peel test with i5 wide'
      cases same (wide.symm.trans wide')
      have few : (Slice.len names).val > n.val := by simpa using same test
      have few : index.val < names.val.length := by rw [← w]; simpa using few
      rw [meant,← isHeld,ite_eq_left ⟨yes,few⟩,empty_]; rfl
    · cases same test

theorem refs_ok (host : Host σ) (joins : Joins σ) {d : Dynsyms (σ := σ)} {l : Lookup} (tables : Matches d l)
    {names}
    (reads : ∀ v, parse_verneed (σ := σ) d.library.data d.library.sections = ok v → v = names) {i : Std.Usize} {y : Sym}
    {part part' : DynsymPart} (run : d.symbol i y part = ok (.Ok (),part')) (cached : part.verneed_names = none ∨ part.verneed_names = some names) :
    Refs names (asksOf d.library.lld l names.val i.val y) part part' ∧
      (Wants l i.val y → 1 < versionOf l i.val → meant d.library.lld names.val (versionOf l i.val) ≠ none) := by
  have skip_ (no : ¬ Wants l i.val y) (p : DynsymPart) (c : p.verneed_names = part.verneed_names) (r : p.refs = part.refs) :
      Refs names (asksOf d.library.lld l names.val i.val y) part p ∧ (Wants l i.val y → 1 < versionOf l i.val → meant d.library.lld names.val (versionOf l i.val) ≠ none) :=
    ⟨⟨by rw [c]; exact cached,by simp [asksOf,no,r]⟩,fun h => absurd h no⟩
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
    refine skip_ (fun w => ?_) _ rfl rfl
    have := w.1
    rw [tables.first] at this
    exact absurd low (Nat.not_lt.mpr this)
  rcases tested run with ⟨yes,run⟩ | ⟨notReserved,run⟩
  · cases same run
    exact skip_ (fun w => w.2.1 (reserved.mp yes)) _ rfl rfl
  peel run with b binding
  obtain ⟨b',bound,isB⟩ := binding_exact y
  obtain rfl := same (bound.symm.trans binding)
  rcases tested run with ⟨local_,run⟩ | ⟨global,run⟩
  · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · reject run
    cases same run
    exact skip_ (fun w => w.2.2.1 (by rw [← isB,local_,bald_elf_types.STB_LOCAL]; rfl)) _ rfl rfl
  peel run with vis see
  cases same see
  peel run with hides which
  rcases tested run with ⟨hidden,run⟩ | ⟨seen,run⟩
  · cases same run
    refine skip_ (fun w => ?_) _ rfl rfl
    have one := w.2.2.2.1
    have two := w.2.2.2.2.1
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
    exact skip_ (fun w => w.2.2.2.2.2.2 (by rw [← spells]; exact empty.mp yes)) _ rfl rfl
  have full : name_.val ≠ [] := fun h => full (empty.mpr h)
  peel run with u undef
  have undef : u = true ↔ y.st_shndx = 0#u16 := by
    rw [← same undef]; simp [bald_elf_abi.SHN_UNDEF]
  rcases tested run with ⟨yes,run⟩ | ⟨here,run⟩
  · have wants : Wants l i.val y := by
      refine ⟨by rw [tables.first]; exact Nat.not_lt.mp high,fun h => notReserved (reserved.mpr h),?_,?_,?_,undef.mp yes,by rw [← spells]; exact full⟩
      · intro zero
        exact global (UScalar.eq_of_val_eq (by rw [isB,zero,bald_elf_types.STB_LOCAL]; rfl))
      · intro one; rw [one] at which; cases same which; exact seen rfl
      · intro two; rw [two] at which; cases same which; exact seen rfl
    peel run with o1 look
    peel run with index stripped
    have isIndex : index.val = versionOf l i.val := by
      rw [← versym_index,version,tables.versym]
      have strip (r : Std.U16) : Dynsyms.symbol.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U16.call_once () r = ok (r &&& ~~~ 32768#u16) := by
        unfold Dynsyms.symbol.closure_2.Insts.CoreOpsFunctionFnOnceTupleU16U16.call_once
        rw [bald_elf_types.VERSYM_HIDDEN]; exact Straight.pass rfl _
      cases h : d.library.versym with
      | none =>
        rw [h] at look
        cases same look
        rw [← same stripped]; show 0 = (0#16 &&& ~~~ 32768#16).toNat; rfl
      | some v =>
        rw [h] at look
        have := (show _ = ok (v.val[i.val]?) from by
          show Dynsyms.symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once i v = _
          unfold Dynsyms.symbol.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared4SliceU16OptionU16.call_once
          simp only [get_index,Std.bind_ok]
          simp [core.option.Option.copied]).symm.trans look
        rw [← same this] at stripped
        cases at_ : v.val[i.val]? with
        | none => rw [at_] at stripped; rw [← same stripped]; simp [at_]
        | some r => rw [at_] at stripped; rw [← same ((strip r).symm.trans stripped)]; simp [at_]
    have above : index > bald_elf_types.VER_NDX_GLOBAL ↔ 1 < versionOf l i.val := by
      rw [← isIndex,bald_elf_types.VER_NDX_GLOBAL]; exact Iff.rfl
    have kinds {b : Std.U8} (h : y.binding = ok b) {k}
        (h' : (if b = bald_elf_types.STB_WEAK then ok DsoRefKind.Weak else ok .Strong) = ok k) :
        k = if y.st_info.val / 16 = 2 then .Weak else .Strong := by
      obtain ⟨b',bound,isB⟩ := binding_exact y
      obtain rfl := same (bound.symm.trans h)
      rw [← isB]
      rcases tested h' with ⟨yes,is⟩ | ⟨no,is⟩ <;> cases same is
      · rw [yes,bald_elf_types.STB_WEAK]; rfl
      · rw [ite_eq_right fun z : b'.val = 2 => no (UScalar.eq_of_val_eq (by rw [z,bald_elf_types.STB_WEAK]; rfl))]
    rcases tested run with ⟨big,run⟩ | ⟨little,run⟩
    · have big := above.mp big
      peel run with o2 read
      have isNames : o2 = some names := by
        rcases cached with none_ | some_
        · rw [none_] at read
          peel read with v parsed
          cases same read
          rw [reads v parsed]
        · rw [some_] at read
          cases same read; rfl
      subst isNames
      peel run with o3 deref
      obtain rfl := same ((show _ = ok (some (alloc.vec.Vec.deref names)) from by
        simp only [core.option.Option.as_deref]; exact Straight.pass rfl _).symm.trans deref)
      peel run with ns some_
      simp only [core.option.Option.unwrap_or_default] at some_
      cases same some_
      peel run with gap test
      peel run with n wide
      peel run with o4 a
      peel run with o5 b
      peel run with need c
      peel run with o6 e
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
      | Continue nv =>
        have holds := need_ok wide a b c test e give go
        rw [isIndex,deref_val] at holds
        peel run with i5 bind_
        peel run with undefs x1
        peel run with i6 x2
        peel run with i7 x3
        peel run with s_ spell
        peel run with k kind_
        peel run with t x4
        peel run with rs push
        cases same run
        simp only [core.option.Option.map_or] at spell
        have text_ := spelled_ok joins spell
        refine ⟨⟨.inr rfl,?_⟩,fun _ _ => by rw [holds]; exact Option.some_ne_none _⟩
        rw [asksOf,ite_eq_left wants,ite_eq_left big,holds,named_refs,pushed push]
        simp [named_refs,text_,kinds bind_ kind_,← spells]
    · have little : ¬ 1 < versionOf l i.val := fun h => little (above.mpr h)
      peel run with i5 bind_
      peel run with undefs x1
      peel run with i6 x2
      peel run with i7 x3
      peel run with s_ spell
      cases same spell
      peel run with k kind_
      peel run with t x4
      peel run with rs push
      cases same run
      refine ⟨⟨cached,?_⟩,fun _ h => absurd h little⟩
      rw [asksOf,ite_eq_left wants,ite_eq_right little,named_refs,pushed push]
      simp [named_refs,kinds bind_ kind_,← spells]
  · have no : ¬ Wants l i.val y := fun w => here (undef.mpr w.2.2.2.2.2.1)
    peel run with kind_ typed
    peel run with common is_common
    peel run with o1 look
    peel run with raw take
    peel run with hide hide_
    peel run with mask mask_
    peel run with vndx strip
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    on_goal 1 => rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    on_goal 1 => rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    on_goal 1 =>
      -- LLD refuses a definition with version index 0.
      iterate 7 (replace run := bind_ok.mp run; obtain ⟨_,_,run⟩ := run)
      cases same run
    all_goals
      rcases tested run with ⟨big,run⟩ | ⟨little,run⟩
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
          peel run with held x1
          peel run with klb push
          peel run with b5 x2
          cases same run
          exact skip_ no _ rfl rfl
      · peel run with held x1
        peel run with klb push
        peel run with b5 x2
        cases same run
        exact skip_ no _ rfl rfl

open Classical in
/-- The versions that a library needs, if they can be read. -/
noncomputable def needsOf (l : Library (σ := σ)) : alloc.vec.Vec (Option NeededVersion) :=
  if h : ∃ v, parse_verneed (σ := σ) l.data l.sections = ok v then h.choose else alloc.vec.Vec.new _

theorem needsOf_ok {l : Library (σ := σ)} {v} (h : parse_verneed (σ := σ) l.data l.sections = ok v) : v = needsOf l := by
  have some_ : ∃ v, parse_verneed (σ := σ) l.data l.sections = ok v := ⟨v,h⟩
  rw [needsOf,dite_eq_left some_]
  exact same (h.symm.trans some_.choose_spec)

/-- What the symbol at an index asks for. -/
noncomputable def asksAt (lld : Bool) (l : Lookup) (names : List (Option NeededVersion)) (i : Nat) : List (List Std.U8 × DsoRefKind) :=
  (l.syms.val[i]?).elim [] (asksOf lld l names i)

/-- These symbols ask for these names, and the library says which version each index means. -/
structure Asked (lld : Bool) (l : Lookup) (names : List (Option NeededVersion)) (is : List Nat) (refs : List (List Std.U8 × DsoRefKind)) : Prop where
  refs : refs = is.flatMap (asksAt lld l names)
  known : ∀ i ∈ is, ∀ y, l.syms.val[i]? = some y → Wants l i y → 1 < versionOf l i → meant lld names (versionOf l i) ≠ none

theorem Asked.append {lld} {l : Lookup} {names is js xs ys} (a : Asked lld l names is xs) (b : Asked lld l names js ys) : Asked lld l names (is ++ js) (xs ++ ys) :=
  ⟨by rw [List.flatMap_append,a.refs,b.refs],fun i mem => (List.mem_append.mp mem).elim (a.known i) (b.known i)⟩

theorem Asked.none (lld) (l : Lookup) (names) : Asked lld l names [] [] := ⟨rfl,fun _ h => by cases h⟩

/-- A symbol asks for this, and not an entry of the dynamic section, which asks for a whole library. -/
def bySymbol (r : List Std.U8 × DsoRefKind) : Bool := match r.2 with
  | .Needed => false
  | _ => true

theorem Asked.symbols {lld} {l : Lookup} {names is xs} (a : Asked lld l names is xs) : xs.filter bySymbol = xs := by
  rw [List.filter_eq_self,a.refs]
  intro r mem
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
  unfold asksAt asksOf at mem
  cases h : l.syms.val[i]? with
  | none => rw [h] at mem; cases mem
  | some y =>
    rw [h] at mem
    dsimp only [Option.elim] at mem
    split at mem
    · obtain rfl := List.mem_singleton.mp mem
      by_cases weak : y.st_info.val / 16 = 2 <;> simp [bySymbol,weak]
    · cases mem

#print axioms refs_ok

end bald_dynamic
