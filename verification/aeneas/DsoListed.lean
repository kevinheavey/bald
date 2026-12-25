import DsoScan
import DsoLookup

/-! The finished list of names leads each name to the definition that a scan of all symbols chooses. -/
open Aeneas Aeneas.Std Result ParseRun HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_elf_abi (Sym)
open bald_dso_definitions bald_dso_tables

/-- What the list relies on. The string table ends with a zero byte, and the first symbol is no definition. -/
structure Plain (l : Lookup) : Prop where
  ended : l.strtab.val.getLast? = some 0#u8
  first : ∀ y, l.syms.val[0]? = some y → ¬ Shown l 0 y

variable {σ : Type} [Foreign σ] [Calls σ]

theorem owners_text (rows : List (Slice Std.U8 × Std.U32)) (text : List Std.U8) :
    owners rows text = ((rows.map fun r => (r.1.val,r.2.val)).filter fun r => r.1 = text).map (·.2) := by
  unfold owners
  rw [List.filter_map,List.map_map]; rfl

/-- The symbols of a range that add this text. -/
theorem owned (f : Nat → List (List Std.U8 × Nat)) (p : Nat → Bool) (text : List Std.U8)
    (each : ∀ i, ((f i).filter fun r => r.1 = text).map (·.2) = if p i then [i] else []) (is : List Nat) :
    ((is.flatMap f).filter fun r => r.1 = text).map (·.2) = is.filter p := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons,List.filter_append,List.map_append,ih,each,List.filter_cons]
    cases p i <;> rfl

/-- Each name of the list has a symbol of the library. -/
theorem list_inside (joins : Joins σ) {l : Lookup} {b : KeyListBuilder} {par storage} {list : KeyList}
    (run : b.finish (σ := σ) par storage = ok list) (sound : ∀ r ∈ b.runs, r.Sound)
    (names : b.runs.flatMap KeyListBuilder.names = (List.range' 1 (l.syms.val.length - 1)).flatMap (plainAt l))
    (written : b.runs.flatMap KeyListBuilder.written = (List.range' 1 (l.syms.val.length - 1)).flatMap (versionedAt l)) :
    list.symbols.val.length = list.keys.val.length ∧ ∀ i ∈ list.symbols.val, i.val < l.syms.val.length := by
  obtain ⟨paired,_,rows⟩ := finish_ok joins run sound
  refine ⟨paired,fun i mem => ?_⟩
  have mem : i.val ∈ (list.rows.map fun r => (r.1.val,r.2.val)).map (·.2) := by
    rw [List.map_map]
    have : list.rows.map (·.2) = list.symbols.val := List.map_snd_zip (Nat.le_of_eq paired)
    have := this ▸ mem
    obtain ⟨r,at_,rfl⟩ := List.mem_map.mp this
    exact List.mem_map.mpr ⟨r,at_,rfl⟩
  rw [rows,names,written] at mem
  obtain ⟨r,at_,is⟩ := List.mem_map.mp mem
  have own : ∃ j ∈ List.range' 1 (l.syms.val.length - 1), r.2 = j := by
    rcases List.mem_append.mp at_ with at_ | at_ <;> obtain ⟨j,here,at_⟩ := List.mem_flatMap.mp at_ <;> refine ⟨j,here,?_⟩
    · unfold plainAt plainOf at at_
      cases h : l.syms.val[j]? <;> rw [h] at at_
      · cases at_
      · dsimp only [Option.elim] at at_
        split at at_
        · rw [List.mem_singleton.mp at_]
        · cases at_
    · unfold versionedAt versionedOf at at_
      cases h : l.syms.val[j]? <;> rw [h] at at_
      · cases at_
      · dsimp only [Option.elim] at at_
        split at at_
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp at_; rfl
        · cases at_
  obtain ⟨j,here,own⟩ := own
  have := List.mem_range'_1.mp here
  rw [← is,own]; omega

/-- The list that the parser makes is the one that a lookup needs. -/
theorem listed_ok (joins : Joins σ) {l : Lookup} (plain : Plain l) {b : KeyListBuilder} {par storage} {list : KeyList}
    (run : b.finish (σ := σ) par storage = ok list) (sound : ∀ r ∈ b.runs, r.Sound)
    (names : b.runs.flatMap KeyListBuilder.names = (List.range' 1 (l.syms.val.length - 1)).flatMap (plainAt l))
    (written : b.runs.flatMap KeyListBuilder.written = (List.range' 1 (l.syms.val.length - 1)).flatMap (versionedAt l)) : Listed l list := by
  obtain ⟨paired,count,rows⟩ := finish_ok joins run sound
  have size : list.rows.length = list.keys.val.length := by simp [KeyList.rows,paired]
  have total : list.rows.length = (b.runs.flatMap KeyListBuilder.names).length + (b.runs.flatMap KeyListBuilder.written).length := by
    rw [← List.length_append,← rows,List.length_map]
  have front : (list.rows.take list.plain.val).map (fun r => (r.1.val,r.2.val)) = b.runs.flatMap KeyListBuilder.names := by
    rw [List.map_take,rows,count,List.take_left]
  have back : (list.rows.drop list.plain.val).map (fun r => (r.1.val,r.2.val)) = b.runs.flatMap KeyListBuilder.written := by
    rw [List.map_drop,rows,count,List.drop_left]
  -- The first symbol is no definition, so the scan leaves it out.
  have from0 (p : Nat → Bool) (zero : p 0 = false) :
      (List.range' 1 (l.syms.val.length - 1)).filter p = (List.range l.syms.val.length).filter p := by
    cases n : l.syms.val.length with
    | zero => rfl
    | succ n => rw [List.range_eq_range',List.range'_succ,List.filter_cons,zero]; rfl
  have zero (text : List Std.U8) (clean : 0#u8 ∉ text) : entry l text 0 = none := by
    cases is : l.syms.val[0]? with
    | none => simp [entry,is]
    | some y => rw [entry_iff plain.ended clean is,ite_eq_right fun h => plain.first y is h.1]
  refine ⟨paired,by omega,fun i mem => ?_,fun text clean => ?_,fun text clean => ?_⟩
  · exact (list_inside joins run sound names written).2 i mem
  · rw [owners_text,front,names,owned _ _ text (plain_at plain.ended clean)]
    exact from0 _ (by simp [HashedNames.default,zero text clean])
  · rw [owners_text,back,written]
    rw [owned _ _ text (asked_at l text)]
    refine from0 _ (decide_eq_false ?_)
    unfold versionedAt
    cases is : l.syms.val[0]? with
    | none => simp
    | some y => simp [versionedOf,plain.first y is]

#print axioms listed_ok

end bald_dynamic
