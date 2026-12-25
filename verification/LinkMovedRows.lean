import LinkStaticRows

/-! The relocations of loaded sections stay the same when the reference edits a file, but for the numbers of their symbols. `Edited.moved` only
checks which symbols a table uses. Bald reads the file as it was, so a proof about Bald needs each row. -/
namespace LinkReference.Edited
open LinkObjects LinkCrel Relr.Elf Relr.Elf.Objects

/-- A loaded section with contents that is not .eh_frame. The editor merges records there, so their relocations can become fewer. -/
def patched (b : ByteArray) (f : FileInfo) (s : Section) : Bool :=
  s.flags &&& 2 != 0 && s.kind != 8 && lasting s && !unwinds b f s

/-- The rows of a table in any of its three forms, with their addends. -/
def rowsIn (b : ByteArray) (f : FileInfo) (t : Section) : Option (List Record) :=
  if t.kind == 4 then
    if t.stride == 24 then some ((List.range (t.size/24)).map fun i => StaticRelocations.row b (t.start+24*i)) else none
  else (StaticRelocations.records b f t).toOption

def tablesIn (b : ByteArray) (f : FileInfo) : Option (List (Nat × List Record)) :=
  (f.sections.toList.filter fun t => t.relocations && (f.sections[t.info]?).any fun s => s.index == t.info && patched b f s).mapM fun t => do
    return (t.info,← rowsIn b f t)

/-- The tables for such sections, each with the number of its section. Their symbols are in the table of symbols. -/
def relocated (b : ByteArray) (f : FileInfo) : Option (List (Nat × List Record)) :=
  (tablesIn b f).filter fun xs => xs.all fun x => x.2.all fun r => r.symbol < f.symbols.size

/-- All rows for section `n`. -/
def rowsAt (tables : List (Nat × List Record)) (n : Nat) : List Record := (tables.filter (·.1 == n)).flatMap Prod.snd

def renamed (symbol : Nat → Nat) (r : Record) : Record := {r with symbol := symbol r.symbol}

def sameRows (place symbol : Nat → Nat) (b new : ByteArray) (f g : FileInfo) : Bool :=
  match relocated b f, relocated new g with
  | some xs, some ys =>
    let zs := xs.map fun x => (place x.1,x.2.map (renamed symbol))
    let filled := fun l : List (Nat × List Record) => l.filter (!·.2.isEmpty)
    -- Almost all tables are in the order of their sections, and each section has one.
    (filled zs == filled ys || f.sections.toList.all fun s => !patched b f s || rowsAt ys (place s.index) == rowsAt zs (place s.index)) &&
      (f.sections.toList.all fun s => !patched b f s || (g.sections[place s.index]?).any fun t =>
        t.size == s.size && new.extract t.start (t.start+t.size) == b.extract s.start (s.start+s.size))
  | _, _ => false

/-- A symbol keeps its name, and one with a name does not become undefined. -/
def sameNames (symbol : Nat → Nat) (f g : FileInfo) : Bool :=
  (List.range f.symbols.size).all fun i => (f.symbols[i]?).all fun s => (g.symbols[symbol i]?).any fun t =>
    t.name == s.name && (t.sect != 0 || s.sect == 0 || s.name.isEmpty)

/-- The same for two files. -/
def keptRows (b new : ByteArray) : Bool :=
  match readInfoAs 8 1 b, readInfoAs 8 1 new with
  | .ok f, .ok g => sameRows (placeIn (numbers f g)) (symbolIn f g) b new f g && sameNames (symbolIn f g) f g
  | _, _ => true

/-- What `sameRows` checks. `place` and `symbol` give the new numbers. -/
structure Rows (b new : ByteArray) (f g : FileInfo) (place symbol : Nat → Nat) : Prop where
  rows : ∃ xs ys, relocated b f = some xs ∧ relocated new g = some ys ∧ ∀ s ∈ f.sections.toList, patched b f s = true →
    rowsAt ys (place s.index) = (rowsAt xs s.index).map (renamed symbol)
  code : ∀ s ∈ f.sections.toList, patched b f s = true → ∃ t, g.sections[place s.index]? = some t ∧ t.size = s.size ∧
    new.extract t.start (t.start+t.size) = b.extract s.start (s.start+s.size)

theorem sameNames_sound {symbol : Nat → Nat} {f g : FileInfo} (ok : sameNames symbol f g = true) :
    ∀ i s, f.symbols[i]? = some s → ∃ t, g.symbols[symbol i]? = some t ∧ t.name = s.name ∧ (t.sect = 0 → s.sect = 0 ∨ s.name = []) := by
  intro i s at_
  have := List.all_eq_true.mp ok i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp at_).1)
  rw [at_,Option.all_some,Option.any_eq_true] at this
  obtain ⟨t,there,same⟩ := this
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,List.isEmpty_iff] at same
  exact ⟨t,there,same.1,fun zero => (same.2.imp_left fun h => h.resolve_left fun no => no zero)⟩

private theorem filled_rows (l : List (Nat × List Record)) (n : Nat) : rowsAt (l.filter (!·.2.isEmpty)) n = rowsAt l n := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold rowsAt at ih ⊢
    cases e : x.2 with
    | nil =>
      by_cases h : x.1 == n <;> simp [-List.filter_filter,e,h,ih]
    | cons r rs =>
      by_cases h : x.1 == n <;> simp [-List.filter_filter,e,h,ih]

private theorem placed_rows (place symbol : Nat → Nat) (l : List (Nat × List Record)) (n : Nat) (own : ∀ m, place m = place n → m = n) :
    rowsAt (l.map fun x => (place x.1,x.2.map (renamed symbol))) (place n) = (rowsAt l n).map (renamed symbol) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    unfold rowsAt at ih ⊢
    by_cases h : x.1 = n
    · simp [h,ih]
    · have : place x.1 ≠ place n := fun e => h (own _ e)
      simp [h,this,ih]

theorem sameRows_sound {place symbol : Nat → Nat} {b new : ByteArray} {f g : FileInfo} (ok : sameRows place symbol b new f g = true)
    (own : ∀ s ∈ f.sections.toList, lasting s = true → ∀ n, place n = place s.index → n = s.index) : Rows b new f g place symbol := by
  unfold sameRows at ok
  split at ok
  case h_2 => cases ok
  rename_i xs ys old next
  simp only [Bool.and_eq_true] at ok
  obtain ⟨rows,code⟩ := ok
  refine ⟨⟨xs,ys,old,next,fun s ms on => ?_⟩,fun s ms on => ?_⟩
  · have ls : lasting s = true := by unfold patched at on; simp only [Bool.and_eq_true] at on; exact on.1.2
    rw [← placed_rows place symbol xs s.index (own s ms ls)]
    rcases (Bool.or_eq_true _ _).mp rows with same | each
    · rw [← filled_rows ys,← eq_of_beq same,filled_rows]
    · have := List.all_eq_true.mp each s ms
      rw [on] at this
      simpa using this
  · have := List.all_eq_true.mp code s ms
    simpa [on,Option.any_eq_true] using this

#print axioms sameRows_sound
end LinkReference.Edited
