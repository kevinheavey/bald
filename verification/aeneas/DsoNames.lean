import HashedNames
import DsoStrings

/-! The names under which a reference finds a symbol of a library: `a` for the default version, and `a@V` for each. -/
open Aeneas Aeneas.Std Result HashedNames
namespace bald_dynamic
open bald_dso_gnu_hash (Lookup)
open bald_elf_abi (Sym)
open bald_dso_tables (spelled)

/-- The version index of symbol `i`, without the bit that hides it. -/
def versionOf (l : Lookup) (i : Nat) : Nat := (version l i).val % 2^15

/-- A visible definition with a name. -/
def Shown (l : Lookup) (i : Nat) (y : Sym) : Prop := Eligible l i y ∧ spelled l.strtab.val y.st_name.val ≠ []

open Classical in
/-- Its name, unless only a reference with a version can use it. -/
noncomputable def plainOf (l : Lookup) (i : Nat) (y : Sym) : List (List Std.U8 × Nat) :=
  if Shown l i y ∧ version l i &&& 32768#u16 = 0#u16 then [(spelled l.strtab.val y.st_name.val,i)] else []

open Classical in
/-- Its name with the version, if it has one. -/
noncomputable def versionedOf (l : Lookup) (i : Nat) (y : Sym) : List (List Std.U8 × Nat) :=
  if Shown l i y ∧ 1 < versionOf l i then (called l (versionOf l i)).toList.map fun v => (spelled l.strtab.val y.st_name.val ++ 64#u8 :: v,i) else []

noncomputable def plainAt (l : Lookup) (i : Nat) : List (List Std.U8 × Nat) := (l.syms.val[i]?).elim [] (plainOf l i)
noncomputable def versionedAt (l : Lookup) (i : Nat) : List (List Std.U8 × Nat) := (l.syms.val[i]?).elim [] (versionedOf l i)

/-- The string at an offset is this text, and a zero byte ends it. -/
theorem spelled_iff {t text : List Std.U8} {off : Nat} (ended : t.getLast? = some 0#u8) (some_ : text ≠ []) (clean : 0#u8 ∉ text) :
    (t.drop off).take (text.length+1) = text ++ [0#u8] ↔ spelled t off = text := by
  have none_ : ∀ b ∈ text, (b != 0#u8) = true := fun b mem => by
    simp only [bne_iff_ne]; rintro rfl; exact clean mem
  constructor
  · intro h
    have split := List.take_append_drop (text.length+1) (t.drop off)
    rw [h,List.append_assoc] at split
    rw [spelled,← split,List.takeWhile_append_of_pos none_]
    simp
  · intro h
    have split := List.takeWhile_append_dropWhile (p := fun b : Std.U8 => b != 0#u8) (l := t.drop off)
    change spelled t off ++ _ = _ at split
    rw [h] at split
    cases rest : (t.drop off).dropWhile (fun b : Std.U8 => b != 0#u8) with
    | nil =>
      rw [rest,List.append_nil] at split
      have inside : ¬ t.length ≤ off := fun far => some_ (by rw [split,List.drop_eq_nil_of_le far])
      have last := List.getLast?_drop (l := t) (i := off)
      rw [ite_eq_right inside,ended,← split] at last
      exact absurd (List.mem_of_getLast? last) clean
    | cons b bs =>
      have zero : b = 0#u8 := by
        have := List.head?_dropWhile_not (fun b : Std.U8 => b != 0#u8) (t.drop off)
        rw [rest] at this
        simpa using this
      rw [← split,rest,zero,List.take_append]
      simp

open Classical in
theorem entry_iff {l : Lookup} (ended : l.strtab.val.getLast? = some 0#u8) {text : List Std.U8} (clean : 0#u8 ∉ text) {i : Nat} {y : Sym} (is : l.syms.val[i]? = some y) :
    entry l text i = if Shown l i y ∧ spelled l.strtab.val y.st_name.val = text then some (version l i) else none := by
  unfold entry
  rw [is]
  dsimp only
  by_cases some_ : text = []
  · rw [ite_eq_right fun h => h.1 some_,ite_eq_right fun h => h.1.2 (h.2.trans some_)]
  · refine if_congr ?_ rfl rfl
    rw [spelled_iff ended some_ clean]
    exact ⟨fun ⟨_,a,b⟩ => ⟨⟨b,by rw [a]; exact some_⟩,a⟩,fun ⟨a,b⟩ => ⟨some_,b,a.1⟩⟩

/-- The names that symbol `i` adds, and the name itself. -/
theorem plain_at {l : Lookup} (ended : l.strtab.val.getLast? = some 0#u8) {text : List Std.U8} (clean : 0#u8 ∉ text) (i : Nat) :
    ((plainAt l i).filter fun r => r.1 = text).map (·.2) = if HashedNames.default l text i then [i] else [] := by
  unfold plainAt HashedNames.default
  cases is : l.syms.val[i]? with
  | none => simp [entry,is]
  | some y =>
    rw [entry_iff ended clean is]
    show ((plainOf l i y).filter _).map _ = _
    unfold plainOf
    by_cases shown : Shown l i y <;> by_cases open_ : version l i &&& 32768#u16 = 0#u16 <;>
      by_cases same_ : spelled l.strtab.val y.st_name.val = text <;> simp [shown,open_,same_]

theorem one_split {xs xs' ys ys' : List Std.U8} (no : 64#u8 ∉ xs) (no' : 64#u8 ∉ xs') :
    xs ++ 64#u8 :: ys = xs' ++ 64#u8 :: ys' ↔ xs = xs' ∧ ys = ys' := by
  induction xs generalizing xs' with
  | nil => cases xs' with
    | nil => simp
    | cons x xs' => simp only [List.nil_append,List.cons_append,List.cons.injEq,reduceCtorEq,false_and,iff_false]
                    exact fun h => no' (by rw [h.1]; exact List.mem_cons_self)
  | cons x xs ih => cases xs' with
    | nil => simp only [List.nil_append,List.cons_append,List.cons.injEq,reduceCtorEq,false_and,iff_false]
             exact fun h => no (by rw [h.1]; exact List.mem_cons_self)
    | cons x' xs' =>
      simp only [List.cons_append,List.cons.injEq,
        ih (fun m => no (List.mem_cons_of_mem _ m)) (fun m => no' (List.mem_cons_of_mem _ m)),and_assoc]

set_option linter.unusedSimpArgs false in
theorem versions_at {l : Lookup} (ended : l.strtab.val.getLast? = some 0#u8)
    (names : ∀ i y, l.syms.val[i]? = some y → Shown l i y → 64#u8 ∉ spelled l.strtab.val y.st_name.val) {text : List Std.U8} (clean : 0#u8 ∉ text) (i : Nat) :
    ((versionedAt l i).filter fun r => r.1 = text).map (·.2) = match text.findIdx? (· == 64#u8) with
      | none => []
      | some a => if versioned l (text.take a) (text.drop (a+1)) i then [i] else [] := by
  unfold versionedAt versioned
  cases is : l.syms.val[i]? with
  | none => cases text.findIdx? (· == 64#u8) <;> simp [entry,is]
  | some y =>
    show ((versionedOf l i y).filter _).map _ = _
    unfold versionedOf
    by_cases shown : Shown l i y
    · have no := names i y is shown
      cases at_ : text.findIdx? (· == 64#u8) with
      | none =>
        have none_ : 64#u8 ∉ text := fun mem => by simpa using List.findIdx?_eq_none_iff.mp at_ _ mem
        dsimp only
        split
        · rw [List.map_eq_nil_iff,List.filter_eq_nil_iff]
          intro r mem is_
          obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
          exact none_ (by rw [← of_decide_eq_true is_]; simp)
        · rfl
      | some a =>
        obtain ⟨inside,here,before⟩ := List.findIdx?_eq_some_iff_getElem.mp at_
        have here : text[a] = 64#u8 := by simpa using here
        have split_ : text = text.take a ++ 64#u8 :: text.drop (a+1) := by
          rw [← here,← List.drop_eq_getElem_cons inside,List.take_append_drop]
        have no' : 64#u8 ∉ text.take a := fun mem => by
          obtain ⟨j,hj,is_⟩ := List.getElem_of_mem mem
          rw [List.length_take] at hj
          rw [List.getElem_take] at is_
          exact before j (by omega) (by simp [is_])
        dsimp only
        rw [entry_iff ended (fun mem => clean (List.mem_of_mem_take mem)) is]
        have key (v : List Std.U8) : (spelled l.strtab.val y.st_name.val ++ 64#u8 :: v = text) ↔
            spelled l.strtab.val y.st_name.val = text.take a ∧ v = text.drop (a+1) := by
          conv_lhs => rw [split_]
          exact one_split no no'
        show _ = if Option.any (fun raw : Std.U16 => decide (1 < raw.val % 2^15 ∧ _)) _ then _ else _
        by_cases big : 1 < versionOf l i
        · rw [ite_eq_left ⟨shown,big⟩]
          have big' : 1 < (version l i).val % 32768 := big
          cases name_ : called l (versionOf l i) with
          | none =>
            have name' : called l ((version l i).val % 32768) = none := name_
            by_cases nm : spelled l.strtab.val y.st_name.val = text.take a <;> simp [shown,nm,name']
          | some v =>
            have name' : called l ((version l i).val % 32768) = some v := name_
            have k := key v
            rw [Option.toList_some,List.map_cons,List.map_nil,List.filter_cons,List.filter_nil]
            by_cases nm : spelled l.strtab.val y.st_name.val = text.take a <;> by_cases vs : v = text.drop (a+1) <;>
              simp only [nm,vs,true_and,and_true,false_and,and_false,iff_true,iff_false] at k <;> simp [shown,name',big',nm,vs,k]
        · have big' : ¬ 1 < (version l i).val % 32768 := big
          rw [ite_eq_right fun h => big h.2]
          by_cases nm : spelled l.strtab.val y.st_name.val = text.take a <;> simp [shown,nm,big']
    · cases text.findIdx? (· == 64#u8) with
      | none => simp [shown]
      | some a =>
        dsimp only
        rw [entry_iff ended (fun mem => clean (List.mem_of_mem_take mem)) is]
        simp [shown]

open Classical in
/-- Whether a reference finds symbol `i` under this text as its name with the version. -/
noncomputable def asked (l : Lookup) (text : List Std.U8) (i : Nat) : Bool := decide (text ∈ (versionedAt l i).map (·.1))

theorem asked_at (l : Lookup) (text : List Std.U8) (i : Nat) :
    ((versionedAt l i).filter fun r => r.1 = text).map (·.2) = if asked l text i then [i] else [] := by
  have one : versionedAt l i = [] ∨ ∃ t, versionedAt l i = [(t,i)] := by
    unfold versionedAt versionedOf
    cases l.syms.val[i]? with
    | none => exact .inl rfl
    | some y =>
      dsimp only [Option.elim]
      split
      · cases called l (versionOf l i) with
        | none => exact .inl rfl
        | some v => exact .inr ⟨_,rfl⟩
      · exact .inl rfl
  unfold asked
  rcases one with h | ⟨t,h⟩ <;> rw [h]
  · simp
  · by_cases e : t = text
    · simp [e]
    · simp [e,Ne.symm e]

/-- The definition of a name, among all symbols: the first strong one with a default version, or else the first weak one, or else
the first that has the text as its name with the version. -/
noncomputable def named (l : Lookup) (text : List Std.U8) : Option Nat :=
  (choice l text (List.range l.syms.val.length)).or ((List.range l.syms.val.length).find? (asked l text))

/-- If no name has an `@`, the part before the first one is the name that a text asks for. -/
theorem named_resolve {l : Lookup} (ended : l.strtab.val.getLast? = some 0#u8) (none_ : 64#u8 ∉ l.strtab.val) {text : List Std.U8}
    (clean : 0#u8 ∉ text) : named l text = resolve l (fun _ => List.range l.syms.val.length) text := by
  have names : ∀ i y, l.syms.val[i]? = some y → Shown l i y → 64#u8 ∉ spelled l.strtab.val y.st_name.val :=
    fun _ _ _ _ mem => none_ (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset mem))
  have each (i : Nat) := (asked_at l text i).symm.trans (versions_at ended names clean i)
  unfold named resolve
  congr 1
  cases at_ : text.findIdx? (· == 64#u8) with
  | none =>
    refine List.find?_eq_none.mpr fun i _ h => ?_
    have := each i
    rw [at_,ite_eq_left h] at this; cases this
  | some a =>
    refine List.find?_congr fun i _ => ?_
    have := each i
    rw [at_] at this
    dsimp only at this
    cases h : asked l text i <;> cases k : versioned l (text.take a) (text.drop (a+1)) i <;> simp [h,k] at this <;> rfl

#print axioms named_resolve
end bald_dynamic
