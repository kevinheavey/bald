import DsoRecords
import IteratorStream

/-! A shared library's definition of a name. -/
open Aeneas Aeneas.Std Result HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup GnuHash)
namespace bald_dso_definitions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Definitions as the parser makes them. The cell may have got its map since. -/
structure Parsed (content : cell.MapCell (σ := σ) → Option Map) (d : Definitions (σ := σ)) (s : Source (σ := σ)) : Prop where
  source : d.source = some s
  made : Made s
  listed : Listed s.lookup s.list
  small : 2 * s.lookup.syms.val.length ≤ Std.Usize.max
  cell : ∀ m, content d.map = some m → s.build_map = ok m
  ended : s.lookup.strtab.val.getLast? = some 0#u8
  /-- The hash table leads to each visible definition. Bald uses it only if no name has an `@`. -/
  table : ∀ g, s.lookup.hash = some g → Table g ∧ 64#u8 ∉ s.lookup.strtab.val ∧ ∃ hash : List Std.U8 → Std.U32,
    (∀ t, bald_elf_hash.gnu_hash (σ := σ) t = ok (hash t.val)) ∧ ∀ text i, entry s.lookup text i ≠ none → i ∈ found g (hash text)

omit [Foreign σ] [Calls σ] in
theorem named_inside {l : Lookup} {text i} (h : named l text = some i) : i < l.syms.val.length := by
  have first {p : Nat → Bool} {xs : List Nat} (h : (xs.filter p).head? = some i) : i ∈ xs :=
    (List.mem_filter.mp (List.mem_of_head? h)).1
  refine List.mem_range.mp ?_
  unfold named choice at h
  rcases Option.or_eq_some_iff.mp h with h | ⟨_,h⟩
  · rcases Option.or_eq_some_iff.mp h with h | ⟨_,h⟩
    · exact (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
    · exact first h
  · exact List.mem_of_find?_eq_some h

theorem reached {content} (cells : Cells σ content) {d : Definitions (σ := σ)} {s : Source (σ := σ)} (source : d.source = some s) :
    core.option.Option.as_deref (alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref (Source (σ := σ)) alloc.alloc.Global) d.source = ok (some s) := by
  rw [source]; exact Straight.pass (cells.shared _ s) _

/-- The map of the definitions is the one that `build_map` makes, whether or not the cell has it already. -/
theorem map_of {content} (cells : Cells σ content) {d : Definitions (σ := σ)} {s : Source (σ := σ)} (source : d.source = some s) {m : Map}
    (held : ∀ m', content d.map = some m' → m' = m) (build : s.build_map = ok m) : Definitions.impl.map d = ok m := by
  unfold Definitions.impl.map
  refine (Straight.pass cells.quiet _).trans ?_
  refine (Straight.pass (ite_eq_right Bool.false_ne_true) _).trans ((cells.fill _ _ _).trans ?_)
  cases filled : content d.map with
  | some m' => exact congrArg ok (held m' filled)
  | none =>
    refine (Straight.pass (reached cells source) _).trans ?_
    refine (Straight.pass (show core.option.Option.map _ (some s) Source.build_map = ok (some m) from Straight.pass build _) _).trans ?_
    rfl

/-- The map can be built if the list is about symbols of the library. -/
theorem map_gives {content} (cells : Cells σ content) {d : Definitions (σ := σ)} {s : Source (σ := σ)} (source : d.source = some s) (made : Made s)
    (empty : content d.map = none) (paired : s.list.symbols.val.length = s.list.keys.val.length) (small : 2 * s.lookup.syms.val.length ≤ Std.Usize.max)
    (inside : ∀ i ∈ s.list.symbols.val, i.val < s.lookup.syms.val.length) : ∃ m, Definitions.impl.map d = ok m := by
  classical
  have count : s.lookup.syms.val.length ≤ Std.Usize.max := by scalar_tac
  have each (i : Nat) : ∃ r, i < s.lookup.syms.val.length → ∀ u : Std.Usize, u.val = i → s.record u = ok r := by
    by_cases h : i < s.lookup.syms.val.length
    · obtain ⟨r,run,_⟩ := filled_ok cells s made (Usize.ofNatCore i (by scalar_tac)) h
      exact ⟨r,fun _ u is => by rw [← run]; congr 1; exact UScalar.eq_of_val_eq is⟩
    · exact ⟨⟨0#u8,false,false,false,0#u8,false,0#u16,0#u64,0#u64,none⟩,fun x => absurd x h⟩
  choose record are using each
  have length : (Slice.len s.lookup.syms).val = s.lookup.syms.val.length := by simp
  obtain ⟨m,run,_⟩ := bind_all_ok Source.build_map.closure.Insts.CoreOpsFunctionFnTupleUsizeShared1DsoSym s record s.list
    (Slice.len s.lookup.syms) paired (by rw [length]; exact small) (fun i mem => are i.val (inside i mem) _ (by simp)) cells
  exact ⟨m,map_of cells source (fun _ h => by rw [empty] at h; cases h) ((Straight.pass (show Lookup.symbols s.lookup = ok s.lookup.syms from rfl) _).trans run)⟩

/-- For a name without a zero byte, a lookup finds the definition that a scan of all symbols chooses, in the hash table or in the map. -/
theorem get_ok {content} (cells : Cells σ content) (d : Definitions (σ := σ)) (s : Source (σ := σ)) (parsed : Parsed content d s) :
    ∃ record : Nat → DsoSym, (∀ i, ∀ h : i < s.lookup.syms.val.length, Tells s i s.lookup.syms.val[i] (record i)) ∧
      ∀ text, 0#u8 ∉ text.val → d.get text = ok ((named s.lookup text.val).map record) := by
  classical
  have count : s.lookup.syms.val.length ≤ Std.Usize.max := by scalar_tac
  have each (i : Nat) : ∃ r, ∀ h : i < s.lookup.syms.val.length, (∀ u : Std.Usize, u.val = i → s.record u = ok r) ∧ Tells s i s.lookup.syms.val[i] r := by
    by_cases h : i < s.lookup.syms.val.length
    · obtain ⟨r,run,tells⟩ := filled_ok cells s parsed.made (Usize.ofNatCore i (by scalar_tac)) h
      exact ⟨r,fun _ => ⟨fun u is => by rw [← run]; congr 1; exact UScalar.eq_of_val_eq is,tells⟩⟩
    · exact ⟨⟨0#u8,false,false,false,0#u8,false,0#u16,0#u64,0#u64,none⟩,fun x => absurd x h⟩
  choose record are using each
  refine ⟨record,fun i h => (are i h).2,fun text clean => ?_⟩
  have weak (i : Nat) (h : i < s.lookup.syms.val.length) : (record i).weak = !strong s.lookup i := by
    rw [(are i h).2.weak]; simp [strong,List.getElem?_eq_getElem h]
  have made : ∃ m, s.build_map = ok m ∧ ∀ key, 0#u8 ∉ key.val → look m key = (named s.lookup key.val).map record := by
    have length : (Slice.len s.lookup.syms).val = s.lookup.syms.val.length := by simp
    obtain ⟨m,run,looks⟩ := bind_all_ok Source.build_map.closure.Insts.CoreOpsFunctionFnTupleUsizeShared1DsoSym s record s.list
      (Slice.len s.lookup.syms) parsed.listed.paired (by rw [length]; exact parsed.small)
      (fun i mem => (are i.val (parsed.listed.inside i mem)).1 _ (by simp)) cells
    exact ⟨m,(Straight.pass (show Lookup.symbols s.lookup = ok s.lookup.syms from rfl) _).trans run,fun key clean => (looks key).trans (bound_named _ _ parsed.listed _ weak key clean)⟩
  obtain ⟨m,build,looks⟩ := made
  have held (m' : Map) (h : content d.map = some m') : m' = m := ParseRun.same ((parsed.cell m' h).symm.trans build)
  have mapped := map_of cells parsed.source held build
  have reach := reached cells parsed.source
  unfold Definitions.get Definitions.get_with
  refine (Straight.pass (cells.get _) _).trans ?_
  cases filled : content d.map with
  | some m' => rw [held m' filled]; exact (get_look m text).trans (congrArg ok (looks text clean))
  | none =>
    refine (Straight.pass reach _).trans ?_
    refine (Straight.pass (show core.option.Try.branch (some s) = ok (.Continue s) from rfl) _).trans ?_
    refine (Straight.pass (show Lookup.hashed s.lookup = ok s.lookup.hash.isSome from rfl) _).trans ?_
    cases has : s.lookup.hash with
    | none => exact (Straight.pass mapped _).trans ((get_look m text).trans (congrArg ok (looks text clean)))
    | some g =>
      obtain ⟨table,none_,hash,hashes,covers⟩ := parsed.table g has
      obtain ⟨r,run,isR⟩ := find_exact s.lookup g has table hash hashes text
      rw [parts_resolve s.lookup none_,scans_agree s.lookup g hash covers,← named_resolve parsed.ended none_ clean] at isR
      refine (Straight.pass (hashes text) _).trans ((Straight.pass run _).trans ?_)
      rw [← isR]
      cases r with
      | none => rfl
      | some i =>
        have inside : i.val < s.lookup.syms.val.length := named_inside (text := text.val) (by rw [← isR]; rfl)
        exact Straight.pass ((are i.val inside).1 i rfl) _

#print axioms get_ok
#print axioms map_gives
end bald_dso_definitions

/-! # Names with `@@` -/
open bald_dso_definitions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The place of the first `@@`. -/
def doubled (text : List Std.U8) : Option Nat :=
  (List.range text.length).find? fun i => text[i]? = some 64#u8 ∧ text[i+1]? = some 64#u8

set_option linter.unusedSimpArgs false in
theorem doubled_ok (text : Slice Std.U8) : ∃ it at_ rest, memchr_1.memchr.memchr_iter 64#u8 text = ok it ∧
    core.iter.traits.iterator.Iterator.find.default memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize
      SharedObject.default_version.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool it text = ok (at_,rest) ∧
    at_.map (·.val) = doubled text.val := by
  have reads (xs : List Std.Usize) : IteratorStream.Reads memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize.next xs xs := by
    induction xs with
    | nil => exact .nil (j := []) rfl
    | cons x xs ih => exact .cons (j := xs) rfl ih
  have small (i : Nat) (h : i < text.val.length) : (⟨BitVec.ofNat _ i⟩ : Std.Usize).val = i := by
    have : text.val.length ≤ Std.Usize.max := by scalar_tac
    show (BitVec.ofNat _ i).toNat = i
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  let xs : List Std.Usize := (List.range text.val.length).filterMap fun i => if text.val[i]? = some 64#u8 then some ⟨BitVec.ofNat _ i⟩ else none
  obtain ⟨rest,found⟩ := IteratorStream.findOn memchr_1.memchr.Memchr.Insts.CoreIterTraitsIteratorIteratorUsize
    SharedObject.default_version.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool text (fun i => decide (text.val[i.val+1]? = some 64#u8))
    (reads xs) (fun x mem => by
      obtain ⟨i,inside,is⟩ := List.mem_filterMap.mp mem
      have inside := List.mem_range.mp inside
      have isX : x.val = i := by
        split at is
        · rw [← Option.some.inj is]; exact small i inside
        · cases is
      obtain ⟨n,add1,add2,isN⟩ := Straight.plusSize x 1#usize (by rw [isX]; exact Nat.le_trans inside (by scalar_tac))
      have isN : n.val = x.val + 1 := isN
      have equal (o : Option Std.U8) : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) o (some 64#u8) =
          ok (decide (o = some 64#u8)) := by
        cases o with
        | none => rfl
        | some b => simp [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqShared.eq]
      show SharedObject.default_version.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut text x = _
      unfold SharedObject.default_version.closure.Insts.CoreOpsFunctionFnMutTupleShared3UsizeBool.call_mut
      simp only [add1,add2,lift,bind_ok,get_index,equal,isN])
  refine ⟨xs,_,rest,rfl,found,?_⟩
  unfold doubled
  rw [List.find?_filterMap]
  have same : (List.range text.val.length).find? (fun i => (if text.val[i]? = some 64#u8 then some (⟨BitVec.ofNat _ i⟩ : Std.Usize) else none).any
      fun i => decide (text.val[i.val+1]? = some 64#u8)) =
      (List.range text.val.length).find? fun i => decide (text.val[i]? = some 64#u8 ∧ text.val[i+1]? = some 64#u8) := by
    refine List.find?_congr fun i mem => ?_
    have := small i (List.mem_range.mp mem)
    by_cases h : text.val[i]? = some 64#u8 <;> simp only [h,ite_true,ite_false,Option.any_some,Option.any_none,true_and,false_and,this]
    simp
  rw [same]
  cases h : (List.range text.val.length).find? fun i => decide (text.val[i]? = some 64#u8 ∧ text.val[i+1]? = some 64#u8) with
  | none => rfl
  | some i =>
    have here : text.val[i]? = some 64#u8 := by have := List.find?_some h; simp only [decide_eq_true_eq] at this; exact this.1
    simp only [Option.bind_some,here,ite_true,Option.map_some]
    exact congrArg some (small i (List.mem_range.mp (List.mem_of_find?_eq_some h)))

theorem same_version (o : Option (Slice Std.U8)) (v : Slice Std.U8) :
    core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) o (some v) =
      ok (decide (o.map (·.val) = some v.val)) := by
  cases o with
  | none => simp [core.option.PartialEqOption.eq]
  | some y =>
    refine (same_text y v).trans (congrArg ok (decide_eq_decide.mpr ?_))
    simp [Slice.eq_iff]

/-- The definition that a name gets: `a@@V` is the default definition of `a` if it has version `V`. -/
noncomputable def answer (l : Lookup) (text : List Std.U8) : Option Nat :=
  (named l text).or <| (doubled text).bind fun at_ => (named l (text.take at_)).filter fun i =>
    1 < versionOf l i ∧ called l (versionOf l i) = some (text.drop (at_+2))

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- What `SharedObject::definition` returns for each name without a zero byte, whether or not the map has been built. -/
theorem definition_ok {content} (cells : Cells σ content) (u : SharedObject (σ := σ)) (s : Source (σ := σ)) (parsed : Parsed content u.defs s) :
    ∃ record : Nat → DsoSym, (∀ i, ∀ h : i < s.lookup.syms.val.length, Tells s i s.lookup.syms.val[i] (record i)) ∧
      ∀ text, 0#u8 ∉ text.val → u.definition text = ok ((answer s.lookup text.val).map record) := by
  obtain ⟨record,tells,gets⟩ := get_ok cells u.defs s parsed
  refine ⟨record,tells,fun text clean => ?_⟩
  unfold SharedObject.definition
  refine (Straight.pass (gets text clean) _).trans ?_
  unfold answer
  cases first : named s.lookup text.val with
  | some i => rfl
  | none =>
    show SharedObject.default_version u text = _
    obtain ⟨it,at_,rest,start,found,is⟩ := doubled_ok text
    unfold SharedObject.default_version
    refine (Straight.pass start _).trans ((Straight.pass found _).trans ?_)
    rw [← is]
    cases at_ with
    | none =>
      refine (Straight.pass (show core.option.Try.branch (none : Option Std.Usize) = ok (.Break none) from rfl) _).trans ?_
      rfl
    | some at_ =>
      have next : at_.val + 1 < text.val.length := by
        have := List.find?_some is.symm
        simp only [decide_eq_true_eq] at this
        exact (List.getElem?_eq_some_iff.mp this.2).1
      have cap : text.val.length ≤ Std.Usize.max := by scalar_tac
      obtain ⟨base,cut1,isBase⟩ : ∃ base, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) text ⟨at_⟩ = ok base ∧
          base.val = text.val.take at_.val := by
        refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]; exact ite_eq_left (by
          show at_.val ≤ text.val.length; omega),?_⟩
        simp [List.slice]
      obtain ⟨n,add1,add2,isN⟩ := Straight.plusSize at_ 2#usize (show at_.val + 2 ≤ _ by omega)
      have isN : n.val = at_.val + 2 := isN
      obtain ⟨version,cut2,isVersion⟩ : ∃ version, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) text ⟨n⟩ = ok version ∧
          version.val = text.val.drop (at_.val+2) := by
        refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]; exact ite_eq_left (by
          show n.val ≤ text.val.length; omega),?_⟩
        simp [isN]
      refine (Straight.pass (show core.option.Try.branch (some at_) = ok (.Continue at_) from rfl) _).trans ?_
      refine (Straight.pass cut1 _).trans ((Straight.pass (gets base (by rw [isBase]; exact fun mem => clean (List.mem_of_mem_take mem))) _).trans ?_)
      rw [isBase]
      show _ = ok (Option.map record (Option.filter _ (named s.lookup (text.val.take at_.val))))
      cases which : named s.lookup (text.val.take at_.val) with
      | none =>
        refine (Straight.pass (show core.option.Try.branch (none : Option DsoSym) = ok (.Break none) from rfl) _).trans ?_
        rfl
      | some i =>
        refine (Straight.pass (show core.option.Try.branch (some (record i)) = ok (.Continue (record i)) from rfl) _).trans ?_
        have version_is := (tells i (named_inside which)).version
        have equal : core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) (record i).version
            (some version) = ok (decide (1 < versionOf s.lookup i ∧ called s.lookup (versionOf s.lookup i) = some (text.val.drop (at_.val+2)))) := by
          have goal : (1 < versionOf s.lookup i ∧ called s.lookup (versionOf s.lookup i) = some (text.val.drop (at_.val+2))) ↔
              (record i).version.map (·.val) = some version.val := by
            rw [version_is,isVersion]
            by_cases big : 1 < versionOf s.lookup i <;> simp [big]
          rw [decide_eq_decide.mpr goal]
          exact same_version _ _
        have added : lift (Std.Usize.wrapping_add at_ 2#usize) = ok n := congrArg ok add2
        first
          | refine (Straight.pass add1 _).trans ?_
          | refine (Straight.pass added _).trans ?_
        refine (Straight.pass cut2 _).trans ((Straight.pass equal _).trans ?_)
        simp [Option.filter]

#print axioms definition_ok

end bald_dynamic
