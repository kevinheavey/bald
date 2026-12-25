import LinkMoved
import LinkEditNames

/-! The new numbers of symbols with `--wrap`. A reference to `foo` becomes one to `__wrap_foo`. If the file has an entry with that name already,
for example the definition, it takes the place of the reference. So the numbers come from the names here. -/
namespace LinkReference.Edited
open Relr.Elf Relr.Elf.Objects

def spelling (s : Symbol) : ByteArray := ⟨(s.name.map Nat.toUInt8).toArray⟩

/-- The name of a symbol after the edit. -/
def newName (names : List ByteArray) (s : Symbol) : ByteArray :=
  if s.binding == 0 || s.sect != 0 then spelling s else LinkEdit.wrapped names (spelling s)

/-- Every global symbol has the name that `--wrap` gives it. Its visibility is not weaker than before, except that LLD leaves that of
a renamed reference with the old name. -/
def Named (names : List ByteArray) (lld : Bool) (f g : FileInfo) (symbol : Nat → Nat) : Prop :=
  ∀ (i : Nat) (s : Symbol), f.symbols[i]? = some s → s.binding ≠ 0 → ∃ t, g.symbols[symbol i]? = some t ∧ spelling t = newName names s ∧
    (LinkEdit.strictness s.other ≤ LinkEdit.strictness t.other ∨ (lld = true ∧ newName names s ≠ spelling s))

def named (names : List ByteArray) (lld : Bool) (f g : FileInfo) (symbol : Nat → Nat) : Bool :=
  (List.range f.symbols.size).all fun i => (f.symbols[i]?).all fun s => s.binding == 0 ||
    (g.symbols[symbol i]?).any fun t => spelling t == newName names s &&
      (decide (LinkEdit.strictness s.other ≤ LinkEdit.strictness t.other) || (lld && newName names s != spelling s))

/-- Local symbols move behind the marker of the file, if it has one. Global ones are found by name. -/
def symbolTable (names : List ByteArray) (marked : Bool) (f g : FileInfo) : Array Nat :=
  let first := (List.range g.symbols.size).foldl (init := (Std.HashMap.emptyWithCapacity : Std.HashMap ByteArray Nat)) fun m i =>
    match g.symbols[i]? with
    | some t => if t.binding == 0 then m else m.insertIfNew (spelling t) i
    | none => m
  f.symbols.mapIdx fun i s =>
    if i == 0 then 0 else if s.binding == 0 then (if marked then i+1 else i) else first.getD (newName names s) 0

/-- `moved` for an edit with `--wrap`. -/
def movedNames (names : List ByteArray) (lld marked : Bool) (b new : ByteArray) : Bool :=
  match readInfoAs 8 1 b, readInfoAs 8 1 new with
  | .ok f, .ok g =>
    let table := symbolTable names marked f g
    movedBy names (numbers f g) (table.getD · 0) b new f g && named names lld f g (table.getD · 0)
  | .error _, .ok _ => false
  | _, .error _ => true

theorem movedNames_sound {names : List ByteArray} {lld marked : Bool} {b new : ByteArray} {f g : FileInfo} (ok : movedNames names lld marked b new = true)
    (old : readInfoAs 8 1 b = .ok f) (read : readInfoAs 8 1 new = .ok g) :
    ∃ symbol, Moved names b new f g (places f g) symbol ∧ Named names lld f g symbol := by
  unfold movedNames at ok
  rw [old,read] at ok
  simp only [Bool.and_eq_true] at ok
  refine ⟨_,movedBy_sound ok.1,fun i s here global => ?_⟩
  have := List.all_eq_true.mp ok.2 i (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp here).1)
  rw [here] at this
  simp only [Option.all_some,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,global,false_or,Option.any_eq_true,decide_eq_true_eq,bne_iff_ne] at this
  exact this

theorem movedNames_reads {names : List ByteArray} {lld marked : Bool} {b new : ByteArray} {g : FileInfo}
    (ok : movedNames names lld marked b new = true) (read : readInfoAs 8 1 new = .ok g) : ∃ f, readInfoAs 8 1 b = .ok f := by
  unfold movedNames at ok
  rw [read] at ok
  split at ok
  · rename_i old _
    exact ⟨_,old⟩
  · cases ok
  · rename_i bad
    cases bad

#print axioms movedNames_sound
end LinkReference.Edited
