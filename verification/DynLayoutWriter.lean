import DynLayout
import DynWriter

/-! Bridge from layout's one-pass numbering through the MIR-derived
little-endian version writer to physical readback. Provider identities
and script node ordinals are inputs, as in build_requirements. -/
namespace Relr.Dynamic.LayoutWriter

open Layout Store

inductive Item where
  | imported (d : Demand)
  | bare (key : Key)
  | definition (empty defaultAlias : Bool) (lookup script : Option Nat)
  | localSlot

def demand : Item → Option Demand
  | .imported d => some d
  | .bare k => some ⟨k,false⟩
  | _ => none

def demands (xs : List Item) := xs.filterMap demand

def final (count : Nat) (xs : List Item) := run count (demands xs)

/-- A bare RELR or mark-PLT requirement updates the allocation state
without consuming a symbol ordinal. -/
def emit (t : State) : List Item → List Nat
  | [] => []
  | .imported d :: xs => (assign t d).1 :: emit (insert t d) xs
  | .bare k :: xs => emit (insert t ⟨k,false⟩) xs
  | .localSlot :: xs => 0 :: emit t xs
  | .definition e a l s :: xs =>
    Mir.explicitIndex e a (l.map Mir.node) (s.map Mir.node) :: emit t xs

def present (count : Nat) (base : Bool) (xs : List Item) :=
  (final count xs).next > 2 || base

def words (count : Nat) (base : Bool) (xs : List Item) :=
  if present count base xs then 0 :: emit (start count) xs else []

def readbackAt (f : File) (p : Nat) (ws : List Nat) :=
  readWords 2 false ws.length
    (read (queue f (Writer.stores (Writer.Mir.syms p 0 ws))) p (ws.length*2))

/-- The specification consults the final requirement table. A script
fallback uses its own ordinal, and no match means index 1. -/
def expected (t : State) : Item → Option Nat
  | .imported d => some (((t.rows d.key).map Prod.fst).getD 0)
  | .bare _ => none
  | .localSlot => some 0
  | .definition e a l s => some (
    if e && !a then 32769 else
    match (if e then none else l) with
    | some i => if a then 2+i else (2+i) ||| 32768
    | none => (s.map (2+·)).getD 1)

def admissible (count : Nat) : Item → Prop
  | .definition _ _ l s => (∀ i, l = some i → i < count) ∧ (∀ i, s = some i → i < count)
  | _ => True

private theorem definition_exact (t : State) (e a : Bool) (l s : Option Nat) :
    expected t (.definition e a l s) =
      some (Mir.explicitIndex e a (l.map Mir.node) (s.map Mir.node)) := by
  rw [show Mir.node = (2+·) from by funext i; simp [Mir.node]]
  cases e <;> cases a <;> cases l <;> cases s <;> rfl

private theorem stable (count : Nat) (ds rest : List Demand) (d : Demand) :
    ∃ flags, (run count (ds ++ d::rest)).rows d.key =
      some ((assign (run count ds) d).1,flags) := by
  have here : (run count (ds ++ [d])).rows d.key =
      some ((assign (run count ds) d).1,(assign (run count ds) d).2.1) := by
    simp [run,Layout.insert]
  obtain ⟨⟨index,flags⟩,h,eq⟩ := never_renumber count _ rest _ _ here
  dsimp only at eq
  subst index
  exact ⟨flags,by simpa using h⟩

/-- Earlier words emitted before the last demand agree with a single
projection of the final table, including changes to weak flags. -/
theorem stream (count : Nat) (ds : List Demand) (xs : List Item) :
    emit (run count ds) xs = xs.filterMap (expected (run count (ds ++ demands xs))) := by
  induction xs generalizing ds with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | localSlot =>
      simpa only [List.filterMap_cons,demands,demand,emit,expected] using
        congrArg (List.cons 0) (ih ds)
    | definition e a l s =>
      simp only [emit,List.filterMap_cons,definition_exact,demands,demand]
      exact congrArg (List.cons _) (ih ds)
    | imported d =>
      obtain ⟨flags,h⟩ := stable count ds (demands xs) d
      have tail := ih (ds ++ [d])
      rw [show run count (ds ++ [d]) = Layout.insert (run count ds) d by simp [run]] at tail
      simp [emit,demands,demand,expected,tail,
        show (run count (ds ++ d::xs.filterMap demand)).rows d.key = _ from h]
    | bare k =>
      have tail := ih (ds ++ [⟨k,false⟩])
      rw [show run count (ds ++ [⟨k,false⟩]) = Layout.insert (run count ds) ⟨k,false⟩ by simp [run]] at tail
      simpa [List.filterMap_cons,emit,demands,demand,expected] using tail

variable {count : Nat} {xs : List Item}

private theorem fits_definition {t : State} {e a : Bool} {l s : Option Nat} {n : Nat}
    (lo : count + 2 ≤ 32768)
    (ok : admissible count (.definition e a l s))
    (eq : expected t (.definition e a l s) = some n) : n < 65536 := by
  have high (i : Nat) (hi : i < count) : (2+i) ||| 32768 < 65536 :=
    Nat.or_lt_two_pow (n := 16) (by omega) (by decide)
  cases e <;> cases a <;> cases l <;> cases s <;>
    simp [expected,admissible] at ok eq <;> subst n <;> first | omega | exact high _ (by omega)

private theorem fits_words (ok : ∀ x ∈ xs, admissible count x)
    (fit : Mir.fits (final count xs).next) (n : Nat)
    (hn : n ∈ xs.filterMap (expected (final count xs))) : n < 65536 := by
  obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp hn
  have valid := indices count (demands xs)
  have lo := valid.lower
  have limit : (run count (demands xs)).next ≤ 32768 := of_decide_eq_true fit
  cases x with
  | localSlot => simp [expected] at h; omega
  | bare => simp [expected] at h
  | definition => exact fits_definition (by omega) (ok _ hx) h
  | imported d =>
    cases r : (run count (demands xs)).rows d.key with
    | none => simp [expected,final,r] at h; omega
    | some f =>
      have hi := (valid.range _ _ r).2
      simp [expected,final,r] at h
      omega

/-- The final table specifies the exact list read from the old file
after MIR-derived copies, or the empty list for a suppressed section. -/
theorem readback (base : Bool) (f : File) (p : Nat)
    (ok : ∀ x ∈ xs, admissible count x) (fit : Mir.fits (final count xs).next) :
    readbackAt f p (words count base xs) =
      if present count base xs then 0 :: xs.filterMap (expected (final count xs)) else [] := by
  have same : emit (start count) xs = xs.filterMap (expected (final count xs)) :=
    stream count [] xs
  unfold readbackAt
  rw [Writer.symbols_roundtrip]
  · simp only [words,same]
  · intro n hn
    simp only [words,same] at hn
    split at hn
    · rcases List.mem_cons.mp hn with rfl | h
      · decide
      · exact fits_words ok fit _ h
    · contradiction

def slots (xs : List Item) : Nat :=
  (xs.filterMap (fun x => match x with | .bare _ => none | _ => some ())).length

private theorem length_slots (xs : List Item) (t : State) :
    (xs.filterMap (expected t)).length = slots xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp only [slots, List.filterMap_cons,expected,List.length_cons] at ih ⊢ <;>
      simp only [ih]

theorem ordinal (base : Bool) (f : File) (p : Nat) (before after : List Item)
    (x : Item) (n : Nat) (shape : xs = before ++ x::after)
    (ok : ∀ y ∈ xs, admissible count y) (fit : Mir.fits (final count xs).next)
    (live : present count base xs) (value : expected (final count xs) x = some n) :
    (readbackAt f p (words count base xs))[1 + slots before]? = some n := by
  rw [readback base f p ok fit,ite_eq_left live,Nat.add_comm,List.getElem?_cons_succ]
  subst xs
  rw [List.filterMap_append,
    List.getElem?_append_right (by rw [length_slots]; exact Nat.le_refl _),length_slots,
    Nat.sub_self,List.filterMap_cons,value]
  simp

private theorem selected {d : Demand} (count : Nat) (base : Bool)
    (h : d ∈ demands xs) :
    present count base xs ∧ ∃ i, (final count xs).rows d.key =
      some (i,if strength (demands xs) d.key then 2 else 0) ∧ count + 2 ≤ i := by
  have eq := requirements count (demands xs) d.key
  rw [ite_eq_left (List.mem_map.mpr ⟨d,h,rfl⟩)] at eq
  cases r : (run count (demands xs)).rows d.key with
  | none => simp [r] at eq
  | some pair =>
    have range := (indices count (demands xs)).range _ _ r
    simp [r] at eq
    constructor
    · have gt : 2 < (run count (demands xs)).next := by omega
      simp [present,final,gt]
    · exact ⟨pair.1,by rw [← eq]; exact r,range.1⟩

/-- A request's on-disk word is the index of its final requirement,
even if later uses cause a weak-to-strong change. -/
theorem imported (base : Bool) (f : File) (p : Nat) (before after : List Item)
    (d : Demand) (shape : xs = before ++ .imported d::after)
    (ok : ∀ y ∈ xs, admissible count y) (fit : Mir.fits (final count xs).next) :
    ∃ i, (final count xs).rows d.key =
      some (i,if strength (demands xs) d.key then 2 else 0) ∧ count + 2 ≤ i ∧
      (readbackAt f p (words count base xs))[1 + slots before]? = some i := by
  have hd : d ∈ demands xs :=
    List.mem_filterMap.mpr ⟨.imported d,by simp [shape],rfl⟩
  obtain ⟨live,i,row,bound⟩ := selected count base hd
  exact ⟨i,row,bound,ordinal base f p before after (.imported d) i shape ok fit live
    (by simp [expected,row])⟩

/-- A bare demand always creates or strengthens its requirement. It
can force emission of the section, but never contributes a symbol word. -/
theorem bare (base : Bool) (f : File) (p : Nat) (before after : List Item)
    (k : Key) (shape : xs = before ++ .bare k::after)
    (ok : ∀ y ∈ xs, admissible count y) (fit : Mir.fits (final count xs).next) :
    (∃ i, (final count xs).rows k = some (i,0)) ∧
      (readbackAt f p (words count base xs)).length = 1 + slots (before ++ after) := by
  have hd : Demand.mk k false ∈ demands xs :=
    List.mem_filterMap.mpr ⟨.bare k,by simp [shape],rfl⟩
  obtain ⟨live,i,row,_⟩ := selected count base hd
  have strong : ¬ strength (demands xs) k := by
    intro bad
    have := List.all_eq_true.mp bad _ hd
    simp at this
  constructor
  · exact ⟨i,by simpa [strong] using row⟩
  · rw [readback base f p ok fit,ite_eq_left live,List.length_cons,length_slots]
    simp [shape,slots,Nat.add_comm]

-- Two named definitions reserve indices 2 and 3. The bare demand for
-- the first key clears its weak flag. The second bare demand is fresh
-- and consumes index 5. The next symbol therefore uses index 6.
private def sample : List Item :=
  [.localSlot, .definition false false (some 0) (some 1),
   .imported ⟨(10,[65]),true⟩, .bare (10,[65]), .bare (10,[66]),
   .definition false true none (some 1), .definition true false none none,
   .imported ⟨(11,[65]),false⟩, .imported ⟨(10,[65]),true⟩]

#guard readbackAt (fun _ => 255) 17 (words 2 true sample) == [0,0,32770,4,3,32769,6,4]
#guard (final 2 sample).rows (10,[65]) == some (4,0)
#guard (final 2 sample).rows (10,[66]) == some (5,0)
#guard words 0 false [.localSlot] == []
#guard words 0 false [.bare (4,[67])] == [0]

end Relr.Dynamic.LayoutWriter
