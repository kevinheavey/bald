import DsoNames
import IteratorStream
import ParseRun

/-! The definitions of a shared library by name. A record says what the symbol table says, and a lookup finds the
same record in the library's hash table and in the map that Bald builds without one. -/
open Aeneas Aeneas.Std Result HashedNames
namespace bald_dynamic.bald_dso_definitions
open bald_dso_gnu_hash (Lookup GnuHash)
open bald_elf_abi (Sym Shdr)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Map := std.collections.hash.map.HashMap (Slice Std.U8) DsoSym

/-- The library has a slot for the record of each symbol, as `Definitions::lazy` makes them. -/
def Made (s : Source (σ := σ)) : Prop :=
  ∃ storage, records.Records.new (σ := σ) DsoSym.Insts.CoreMarkerCopy storage (Slice.len s.lookup.syms) = ok s.records

/-- What the proofs assume of `records.rs` and `cell.rs`, which fill memory behind a shared reference, and of the
library functions around them. A record is what the first caller made, and `Source::record` is the only
caller, so that each would make the same. A slot past the end would panic. A cell
holds a map or none. Without one, `get_or_init` returns the map that it was given to make. -/
structure Cells (σ : Type) [Foreign σ] [Calls σ] (content : cell.MapCell (σ := σ) → Option Map) : Prop where
  record : ∀ (s : Source (σ := σ)) (i : Std.Usize), Made s → i.val < s.lookup.syms.val.length →
    s.record i = Source.record.closure.Insts.CoreOpsFunctionFnOnceTupleDsoSym.call_once (s,i) ()
  get : ∀ c, cell.MapCell.get c = ok (content c)
  fill : ∀ {T : Type} (once : core.ops.function.FnOnce T Unit Map) c make,
    cell.MapCell.get_or_init once c make = match content c with | some m => ok m | none => once.call_once make ()
  empty : ∀ {S : Type} (d : core.default.Default S),
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) (Slice Std.U8) DsoSym d = ok ⟨[]⟩
  shared : ∀ {T : Type} (A : Type) (a : alloc.rcs.arc.Arc T), alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref (σ := σ) A a = ok a
  /-- The option that reports each such map is off. -/
  quiet : bald_env.defs_trace (σ := σ) = ok false

/-! # Records -/

/-- Whether the library cannot change the symbol once it is loaded. -/
def fixed (sections : List Shdr) (relro : List (Std.U64 × Std.U64)) (y : Sym) : Bool :=
  (sections[y.st_shndx.val]?).any (fun h => h.sh_flags.val % 2 = 0) ||
    relro.any fun (a,n) => a.val ≤ y.st_value.val ∧ y.st_value.val - a.val < n.val

/-- The record says about symbol `y` at index `i` what the library says. -/
structure Tells (s : Source (σ := σ)) (i : Nat) (y : Sym) (d : DsoSym) : Prop where
  weak : d.weak = decide (y.st_info.val / 16 = 2)
  hidden : d.«protected» = decide (y.st_other.val % 4 = 3)
  readonly : d.readonly = fixed s.sections.val s.relro.val y
  kind : d.sym_type.val = if y.st_info.val % 16 = 5 then 1 else y.st_info.val % 16
  sect : d.shndx = y.st_shndx
  size : d.size = y.st_size
  value : d.value = y.st_value
  version : d.version.map (·.val) = if 1 < versionOf s.lookup i then called s.lookup (versionOf s.lookup i) else none

private theorem remainder {t} (x m : UScalar t) (k : Nat) (isM : m.val = 2^k-1) : (x &&& m).val = x.val % 2^k := by
  show (x.bv &&& m.bv).toNat = _
  rw [BitVec.toNat_and,show m.bv.toNat = 2^k-1 from isM,Nat.and_two_pow_sub_one_eq_mod]; rfl

theorem versym_index (l : Lookup) (i : Nat) : (version l i &&& ~~~ 32768#u16).val = versionOf l i := by
  show ((version l i).bv &&& ~~~ 32768#16).toNat = (version l i).bv.toNat % 2^15
  rw [show ~~~ 32768#16 = 32767#16 from rfl,BitVec.toNat_and,show (32767#16).toNat = 2^15-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]

set_option linter.unusedSimpArgs false in
theorem readonly_ok (sections : Slice Shdr) (relro : Slice (Std.U64 × Std.U64)) (y : Sym) :
    readonly sections relro y = ok (fixed sections.val relro.val y) := by
  have wide : (UScalar.cast .Usize y.st_shndx : Std.Usize).val = y.st_shndx.val := by simp
  have first : core.option.Option.is_some_and readonly.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool
      (sections.val[y.st_shndx.val]?) () = ok ((sections.val[y.st_shndx.val]?).any fun h => h.sh_flags.val % 2 = 0) := by
    cases sections.val[y.st_shndx.val]? with
    | none => rfl
    | some h =>
      have low := remainder h.sh_flags 1#u64 1 rfl
      have one : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; rfl
      simp only [core.option.Option.is_some_and,readonly.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ShdrBool.call_once,one,lift,
        bind_ok,Option.any_some]
      congr 1
      rw [decide_eq_decide,show h.sh_flags.val % 2 = (h.sh_flags &&& 1#u64).val from low.symm]
      exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  unfold readonly fixed
  simp only [lift,bind_ok,get_index,wide,first]
  cases (sections.val[y.st_shndx.val]?).any (fun h => decide (h.sh_flags.val % 2 = 0)) with
  | true => rfl
  | false =>
    have each (p : Std.U64 × Std.U64) : readonly.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairU64U64Bool.call_mut y p =
        ok (decide (p.1.val ≤ y.st_value.val ∧ y.st_value.val - p.1.val < p.2.val),y) := by
      obtain ⟨a,n⟩ := p
      unfold readonly.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairU64U64Bool.call_mut
      by_cases above : a.val ≤ y.st_value.val
      · obtain ⟨z,run1,run2,isZ⟩ := Straight.minus64 y.st_value a above
        refine (ite_eq_left (show y.st_value ≥ a from above)).trans ?_
        simp only [run1,run2,lift,bind_ok,above,true_and,← isZ]
        rfl
      · refine (ite_eq_right (show ¬ y.st_value ≥ a from above)).trans ?_; simp [above]
    simp only [Bool.false_eq_true,ite_false,core.slice.Slice.iter,bind_ok,Bool.false_or]
    rw [core.slice.iter.IteratorSliceIter.any_eq readonly.closure_1.Insts.CoreOpsFunctionFnMutTupleShared3PairU64U64Bool y _ each]
    simp

omit [Calls σ] in
theorem make_ok (s : Source (σ := σ)) (i : Std.Usize) (y : Sym) (is : s.lookup.syms.val[i.val]? = some y) :
    ∃ d, s.make i = ok d ∧ Tells s i.val y d := by
  obtain ⟨inside,at_⟩ := List.getElem?_eq_some_iff.mp is
  obtain ⟨z,read,isZ⟩ := Straight.result (Slice.index_usize_spec s.lookup.syms i inside)
  have isZ : z = y := isZ.trans at_
  subst isZ
  have index := versym_index s.lookup i.val
  have above : (version s.lookup i.val &&& ~~~ 32768#u16) > 1#u16 ↔ 1 < versionOf s.lookup i.val := by rw [← index]; exact Iff.rfl
  obtain ⟨o,found,isO⟩ := name_exact s.lookup (version s.lookup i.val &&& ~~~ 32768#u16)
  rw [index] at isO
  obtain ⟨b,bind,isB⟩ := binding_exact z
  have low := remainder z.st_info 15#u8 4 rfl
  have seen := remainder z.st_other 3#u8 2 rfl
  obtain ⟨o',first,v,flat,isV⟩ : ∃ o', core.bool.Bool.then Source.make.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared1SliceU8
        (decide ((version s.lookup i.val &&& ~~~ 32768#u16) > 1#u16)) (s.lookup,version s.lookup i.val &&& ~~~ 32768#u16) = ok o' ∧
      ∃ v, core.option.OptionOption.flatten o' = ok v ∧
      v.map (·.val) = if 1 < versionOf s.lookup i.val then called s.lookup (versionOf s.lookup i.val) else none := by
    by_cases big : 1 < versionOf s.lookup i.val
    · refine ⟨some o,?_,o,rfl,by rw [isO,ite_eq_left big]⟩
      rw [decide_eq_true (above.mpr big)]
      exact Straight.pass found _
    · refine ⟨none,?_,none,rfl,by rw [ite_eq_right big]; rfl⟩
      rw [decide_eq_false (fun h => big (above.mp h))]
      rfl
  have weak : decide (b = bald_elf_types.STB_WEAK) = decide (z.st_info.val / 16 = 2) := by
    rw [decide_eq_decide,← isB,bald_elf_types.STB_WEAK]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have three : decide (z.st_other &&& 3#u8 = 3#u8) = decide (z.st_other.val % 4 = 3) := by
    rw [decide_eq_decide,show z.st_other.val % 4 = (z.st_other &&& 3#u8).val from seen.symm]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have five : z.st_info &&& 15#u8 = 5#u8 ↔ z.st_info.val % 16 = 5 := by
    rw [show z.st_info.val % 16 = (z.st_info &&& 15#u8).val from low.symm]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  refine ⟨⟨z.st_other,decide (b = bald_elf_types.STB_WEAK),decide (z.st_other &&& 3#u8 = 3#u8),fixed s.sections.val s.relro.val z,
    if z.st_info &&& 15#u8 = 5#u8 then 1#u8 else z.st_info &&& 15#u8,
    decide (version s.lookup i.val &&& ~~~ 32768#u16 ≤ 2#u16),z.st_shndx,z.st_size,z.st_value,v⟩,?_,
    ⟨weak,three,rfl,?_,rfl,rfl,rfl,isV⟩⟩
  · unfold Source.make
    simp only [Lookup.symbols,bind_ok,read,versym_exact,lift,bald_elf_types.VERSYM_HIDDEN,bald_elf_types.VER_NDX_GLOBAL]
    rw [first]
    simp only [bind_ok,flat,readonly_ok,DsoSym.new,bind,lift,bald_elf_abi.Sym.sym_type,bald_elf_types.STT_COMMON,bald_elf_types.STT_OBJECT]
    split <;> simp only [bind_ok]
  · by_cases h : z.st_info.val % 16 = 5
    · rw [ite_eq_left h]; dsimp only; rw [ite_eq_left (five.mpr h)]; rfl
    · rw [ite_eq_right h]; dsimp only; rw [ite_eq_right (fun x => h (five.mp x))]; exact low

/-- What a walk or a lookup gets for symbol `i`. -/
theorem filled_ok {content} (cells : Cells σ content) (s : Source (σ := σ)) (made : Made s) (i : Std.Usize) (inside : i.val < s.lookup.syms.val.length) :
    ∃ d, s.record i = ok d ∧ Tells s i.val s.lookup.syms.val[i.val] d := by
  obtain ⟨d,run,tells⟩ := make_ok s i _ (List.getElem?_eq_getElem inside)
  exact ⟨d,(cells.record s i made inside).trans run,tells⟩

/-! # The map -/

open Classical in
/-- The value of a key in a map. -/
noncomputable def look (m : Map) (key : Slice Std.U8) : Option DsoSym := (m.entries.find? fun e => key = e.1).map (·.2)

/-- What a key has after one more definition of it. -/
def put (before : Option DsoSym) (versioned : Bool) (d : DsoSym) : DsoSym := match before with
  | none => d
  | some c => if !versioned && c.weak && !d.weak then d else c

open Classical in
theorem same_text (q x : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 q x = ok (decide (q = x)) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  have : (q.val.map UScalar.val = x.val.map UScalar.val) ↔ q = x :=
    ⟨fun h => Slice.ext _ _ (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => by rw [h]⟩
  by_cases h : q = x <;> simp [h,this]

open Classical in
theorem get_look (m : Map) (key : Slice Std.U8) :
    std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m key =
      ok (look m key) := by
  rw [std.collections.hash.map.HashMap.get.spec _ _ m key id (fun _ _ => rfl) (same_text key)]
  rfl

open Classical in
theorem bind_look (m : Map) (key : Slice Std.U8) (versioned : Bool) (d : DsoSym) :
    ∃ m', bind m key versioned d = ok m' ∧ ∀ k, look m' k = if k = key then some (put (look m key) versioned d) else look m k := by
  obtain ⟨e,back,entry,insert,then_⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec
    (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) m key d (same_text key)
  unfold bind
  change e.or_insert d = ok ((look m key).getD d,back) at insert
  cases before : look m key with
  | none =>
    rw [before,Option.getD_none] at insert
    refine ⟨⟨(back d).entries⟩,(Straight.pass entry _).trans ((Straight.pass insert _).trans ?_),fun k => then_ d k⟩
    show (if versioned = true then (ok ⟨(back d).entries⟩ : Result Map) else if d.weak = true then
      if d.weak = true then ok ⟨(back d).entries⟩ else ok ⟨(back d).entries⟩ else ok ⟨(back d).entries⟩) = _
    simp
  | some c =>
    rw [before,Option.getD_some] at insert
    refine ⟨⟨(back (put (some c) versioned d)).entries⟩,(Straight.pass entry _).trans ((Straight.pass insert _).trans ?_),fun k => then_ _ k⟩
    show (if versioned = true then (ok ⟨(back c).entries⟩ : Result Map) else if c.weak = true then
      if d.weak = true then ok ⟨(back c).entries⟩ else ok ⟨(back d).entries⟩ else ok ⟨(back c).entries⟩) = _
    unfold put
    cases versioned <;> cases h1 : c.weak <;> cases d.weak <;> simp [h1]

open Classical in
/-- What the map has for a key after the definitions `rows`, of which the first has number `at_`. -/
noncomputable def bound (plain : Nat) (record : Nat → DsoSym) (key : Slice Std.U8) : Nat → List (Slice Std.U8 × Std.U32) → Option DsoSym → Option DsoSym
  | _, [], c => c
  | at_, (k,i) :: rest, c =>
    bound plain record key (at_+1) rest (if key = k then some (put c (decide (plain ≤ at_)) (record i.val)) else c)

/-- The key list has a symbol for each key. -/
def KeyList.rows (l : KeyList) : List (Slice Std.U8 × Std.U32) := l.keys.val.zip l.symbols.val

set_option linter.unusedSimpArgs false in
theorem bind_all_ok {T : Type} (f : core.ops.function.Fn T Std.Usize DsoSym) (state : T) (record : Nat → DsoSym) (l : KeyList) (count : Std.Usize)
    (paired : l.symbols.val.length = l.keys.val.length) (small : 2 * count.val ≤ Std.Usize.max)
    (makes : ∀ i ∈ l.symbols.val, f.call state (UScalar.cast .Usize i) = ok (record i.val))
    {content} (cells : Cells σ content) :
    ∃ m, bind_all (σ := σ) f l count state = ok m ∧ ∀ key, look m key = bound l.plain.val record key 0 l.rows none := by
  have walk (rest : List (Slice Std.U8 × Std.U32)) : ∀ (at_ : Std.Usize) (m : Map), at_.val ≤ l.keys.val.length → l.rows.drop at_.val = rest →
      ∃ m', bind_all_loop f ⟨at_,alloc.vec.Vec.len l.keys⟩ l.keys l.symbols l.plain state m = ok m' ∧
        ∀ key, look m' key = bound l.plain.val record key at_.val rest (look m key) := by
    have size : l.rows.length = l.keys.val.length := by simp [KeyList.rows,paired]
    induction rest with
    | nil =>
      intro at_ m _ over
      have over : l.keys.val.length ≤ at_.val := by rw [← size]; exact List.drop_eq_nil_iff.mp over
      refine ⟨m,?_,fun _ => rfl⟩
      unfold bind_all_loop
      refine LoopRounds.last ?_
      unfold bind_all_loop.body
      simp only [LoopRounds.noNumber at_ (alloc.vec.Vec.len l.keys) (by simpa using over),bind_ok]
      rfl
    | cons row rest ih =>
      intro at_ m _ here
      have inside : at_.val < l.keys.val.length := by
        rw [← size]; by_contra far; rw [List.drop_eq_nil_of_le (by omega)] at here; cases here
      have both := (List.drop_eq_getElem_cons (size.symm ▸ inside)).symm.trans here
      obtain ⟨is,left⟩ := List.cons.inj both
      have isRow : row = (l.keys.val[at_.val],l.symbols.val[at_.val]) := by rw [← is]; simp [KeyList.rows]
      obtain ⟨n,isN,step⟩ := LoopRounds.number at_ (alloc.vec.Vec.len l.keys) (by simpa using inside)
      obtain ⟨k,read1,isK⟩ := Straight.result (alloc.vec.Vec.index_usize_spec l.keys at_ inside)
      obtain ⟨x,read2,isX⟩ := Straight.result (alloc.vec.Vec.index_usize_spec l.symbols at_ (lt_of_lt_of_eq inside paired.symm))
      obtain ⟨m',run,looks⟩ := bind_look m k (decide (l.plain.val ≤ at_.val)) (record x.val)
      obtain ⟨last,rounds,found⟩ := ih n m' (by omega) (by rw [isN]; exact left)
      refine ⟨last,?_,fun key => ?_⟩
      · refine Eq.trans ?_ rounds
        unfold bind_all_loop
        refine LoopRounds.more ?_
        unfold bind_all_loop.body
        have made := makes x (by rw [isX]; exact List.getElem_mem _)
        refine (Straight.pass step _).trans ?_
        refine (Straight.pass ((alloc.vec.Vec.index_slice_index _ _).trans read1) _).trans ?_
        refine (Straight.pass ((alloc.vec.Vec.index_slice_index _ _).trans read2) _).trans ?_
        refine (Straight.pass (show lift (UScalar.cast .Usize x) = ok (UScalar.cast .Usize x) from rfl) _).trans ?_
        exact (Straight.pass made _).trans (Straight.pass run _)
      · rw [found,looks,isN,isRow]
        show _ = bound _ _ _ (at_.val+1) rest _
        rw [← isK,← isX]
        by_cases h : key = k
        · rw [ite_eq_left h,ite_eq_left h,h]
        · rw [ite_eq_right h,ite_eq_right h]
  obtain ⟨m,run,is⟩ := walk l.rows 0#usize ⟨[]⟩ (Nat.zero_le _) rfl
  refine ⟨m,?_,is⟩
  unfold bind_all
  rw [cells.empty]
  obtain ⟨twice,run1,run2,_⟩ := Straight.timesSize 2#usize count small
  simp only [bind_ok,run1,run2,lift,std.collections.hash.map.HashMap.reserve]
  exact run

theorem bound_append (plain : Nat) (record : Nat → DsoSym) (key : Slice Std.U8) (xs ys : List (Slice Std.U8 × Std.U32)) (at_ : Nat) (c) :
    bound plain record key at_ (xs ++ ys) c = bound plain record key (at_+xs.length) ys (bound plain record key at_ xs c) := by
  induction xs generalizing at_ c with
  | nil => rfl
  | cons x xs ih =>
    show bound plain record key (at_+1) (xs++ys) _ = _
    rw [ih,List.length_cons,show at_+1+xs.length = at_+(xs.length+1) by omega]; rfl

/-- The symbols of the rows with this text as their key. -/
def owners (rows : List (Slice Std.U8 × Std.U32)) (text : List Std.U8) : List Nat := (rows.filter fun r => r.1.val = text).map (·.2.val)

theorem owners_cons (key : Slice Std.U8) (x : Slice Std.U8 × Std.U32) (xs) :
    owners (x :: xs) key.val = if key = x.1 then x.2.val :: owners xs key.val else owners xs key.val := by
  unfold owners
  by_cases h : key = x.1
  · simp [h]
  · have : ¬ x.1.val = key.val := fun e => h (Slice.ext _ _ e.symm)
    simp [h,this]

/-- Among keys without a version, the first strong definition wins, or else the first weak one. -/
theorem bound_plain (plain : Nat) (record : Nat → DsoSym) (key : Slice Std.U8) (xs : List (Slice Std.U8 × Std.U32)) :
    ∀ at_ c, at_ + xs.length ≤ plain → bound plain record key at_ xs c = match c with
      | none => (((owners xs key.val).find? fun i => !(record i).weak).or (owners xs key.val).head?).map record
      | some c => some (if c.weak then (((owners xs key.val).find? fun i => !(record i).weak).map record).getD c else c) := by
  induction xs with
  | nil => intro at_ c _; cases c <;> simp [bound,owners]
  | cons x xs ih =>
    intro at_ c small
    rw [List.length_cons] at small
    have flag : decide (plain ≤ at_) = false := decide_eq_false (by omega)
    show bound plain record key (at_+1) xs _ = _
    rw [ih _ _ (by omega),owners_cons,flag]
    by_cases h : key = x.1
    · rw [ite_eq_left h,ite_eq_left h]
      cases c with
      | none => cases w : (record x.2.val).weak <;> simp [put,w]
      | some c => cases v : c.weak <;> cases w : (record x.2.val).weak <;> simp [put,v,w]
    · rw [ite_eq_right h,ite_eq_right h]

/-- Among keys with a version, the first definition wins, and only if there is no key without one. -/
theorem bound_versions (plain : Nat) (record : Nat → DsoSym) (key : Slice Std.U8) (xs : List (Slice Std.U8 × Std.U32)) :
    ∀ at_ c, plain ≤ at_ → bound plain record key at_ xs c = c.or ((owners xs key.val).head?.map record) := by
  induction xs with
  | nil => intro at_ c _; cases c <;> simp [bound,owners]
  | cons x xs ih =>
    intro at_ c big
    show bound plain record key (at_+1) xs _ = _
    rw [ih _ _ (by omega),owners_cons,decide_eq_true big]
    by_cases h : key = x.1
    · rw [ite_eq_left h,ite_eq_left h]; cases c <;> simp [put]
    · rw [ite_eq_right h,ite_eq_right h]

/-- The key list has the names of the visible definitions, and behind them the names with versions. No name has a zero byte. -/
structure Listed (l : Lookup) (k : KeyList) : Prop where
  paired : k.symbols.val.length = k.keys.val.length
  parts : k.plain.val ≤ k.keys.val.length
  inside : ∀ i ∈ k.symbols.val, i.val < l.syms.val.length
  plain : ∀ text, 0#u8 ∉ text → owners (k.rows.take k.plain.val) text = (List.range l.syms.val.length).filter (default l text)
  versions : ∀ text, 0#u8 ∉ text → owners (k.rows.drop k.plain.val) text = (List.range l.syms.val.length).filter (asked l text)

theorem bound_named (l : Lookup) (k : KeyList) (listed : Listed l k) (record : Nat → DsoSym)
    (weak : ∀ i, i < l.syms.val.length → (record i).weak = !strong l i) (key : Slice Std.U8) (clean : 0#u8 ∉ key.val) :
    bound k.plain.val record key 0 k.rows none = (named l key.val).map record := by
  have size : (k.rows.take k.plain.val).length = k.plain.val := by
    have := listed.parts; have := listed.paired; simp [KeyList.rows]; omega
  rw [← List.take_append_drop k.plain.val k.rows,bound_append,bound_versions _ _ _ _ _ _ (by rw [size]; omega),
    bound_plain _ _ _ _ _ _ (by rw [size]; omega),listed.plain _ clean,listed.versions _ clean]
  have agree : ((List.range l.syms.val.length).filter (default l key.val)).find? (fun i => !(record i).weak) =
      ((List.range l.syms.val.length).filter (default l key.val)).find? (strong l) := by
    refine List.find?_congr fun i h => ?_
    rw [weak i (List.mem_range.mp (List.mem_filter.mp h).1),Bool.not_not]
  unfold named choice
  rw [agree,← List.head?_filter (p := asked l key.val)]
  dsimp only
  rw [← Option.map_or]

#print axioms filled_ok
#print axioms bind_all_ok
#print axioms bound_named

end bald_dynamic.bald_dso_definitions
