import WasmLinkTables

/-! Read a module together with the places of its parts in the file. Object
files refer to sections by number and to fields by their offset in a
section, and `Module` keeps neither. `Tables.decode` reads the module. -/
namespace WasmLink
open CoreLink Tables

/-- One section as the file stores it. -/
structure Section where
  id : UInt8
  /-- The section takes the file's bytes from `first` up to `stop`,
  starting with its id and size. -/
  first : Nat
  stop : Nat
  /-- After the size. The contents of a custom section start with its name. -/
  contents : ByteArray
  deriving Inhabited

def readSection (b : ByteArray) (p : Nat) : Result Section :=
  match (Codec.pair .byte .blob).get b p with
  | .ok ((id, contents), stop) => .ok { id, first := p, stop, contents }
  | .error e => .error e

/-- The sections from `p` to the end. The first argument bounds their number. -/
def readSections (b : ByteArray) : Nat → Nat → Array Section → Result (Array Section)
  | 0, _, _ => .error "too many sections"
  | n+1, p, found =>
    if p = b.size then .ok found else
      match readSection b p with
      | .error e => .error e
      | .ok s => readSections b n s.stop (found.push s)

/-- Read a module and its sections in file order. -/
def readLayout (b : ByteArray) : Result (Module × Array Section) := do
  let module ← decode b
  return (module, ← readSections b b.size header.size #[])

/-- A count and that many values. -/
def vec (g : Get α) : Get (Array α) := do g.many (← Codec.u32.get) #[]

/-- Read all of `b`, leaving nothing over. -/
def whole (g : Get α) (b : ByteArray) : Result α :=
  match g b 0 with
  | .ok (v, stop) => if stop = b.size then .ok v else .error s!"unexpected data at {stop}"
  | .error e => .error e

def each (check : α → Result Unit) : List α → Result Unit
  | [] => .ok ()
  | x :: xs => match check x with
    | .ok () => each check xs
    | .error e => .error e

/-- A value that ends with some bytes, and the position where they start. -/
def ending (g : Get α) (bytes : α → ByteArray) : Get Nat := fun b p =>
  match g b p with
  | .ok (v, stop) => .ok (stop-(bytes v).size, stop)
  | .error e => .error e

/-- An item stands in its section's contents at `start`. -/
def Stands (contents item : ByteArray) (start : Nat) : Prop :=
  contents.extract start (start+item.size) = item

/-- Where each of a section's items starts in the section's contents. -/
def itemStarts (g : Get Nat) (contents : ByteArray) (items : Array ByteArray) : Result (Array Nat) := do
  let starts ← whole (vec g) contents
  require (starts.size == items.size) "wrong number of items"
  each (fun x : Nat × ByteArray => require (contents.extract x.1 (x.1+x.2.size) == x.2) "misplaced item")
    (starts.toList.zip items.toList)
  return starts

/-! No byte of a module goes unread, and items are where the starts say. -/

/-- These sections follow one another from `p` to the end of the file. -/
def Tiles (b : ByteArray) : Nat → List Section → Prop
  | p, [] => p = b.size
  | p, s :: rest => readSection b p = .ok s ∧ Tiles b s.stop rest

private theorem readSections_tiles {b : ByteArray} {n p : Nat} {found all : Array Section}
    (h : readSections b n p found = .ok all) :
    ∃ more, all.toList = found.toList ++ more ∧ Tiles b p more := by
  induction n generalizing p found with
  | zero => simp [readSections] at h
  | succ n ih =>
    rw [readSections] at h
    split at h
    · rename_i done
      simp only [Except.ok.injEq] at h
      exact ⟨[], by simp [h], done⟩
    · split at h
      · simp at h
      · rename_i s read
        obtain ⟨more, same, tiles⟩ := ih h
        exact ⟨s :: more, by simp [same], read, tiles⟩

/-- The module is the one that `Tables.encode_exact` is about, and the
sections take every byte after the header in turn. -/
theorem readLayout_ok {b : ByteArray} {m : Module} {sections : Array Section}
    (h : readLayout b = .ok (m, sections)) : decode b = .ok m ∧ Tiles b header.size sections.toList := by
  unfold readLayout at h
  obtain ⟨module, read, h⟩ := bind_ok.1 h
  obtain ⟨all, walked, h⟩ := bind_ok.1 h
  simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨more, same, tiles⟩ := readSections_tiles walked
  exact ⟨read, by simpa [same] using tiles⟩

theorem each_ok {check : α → Result Unit} {xs : List α} (h : each check xs = .ok ()) :
    ∀ x ∈ xs, check x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [each] at h
    split at h
    · rename_i first
      simpa using ⟨first, ih h⟩
    · simp at h

theorem itemStarts_ok {g : Get Nat} {contents : ByteArray} {items : Array ByteArray} {starts : Array Nat}
    (h : itemStarts g contents items = .ok starts) :
    starts.size = items.size ∧ ∀ x ∈ starts.toList.zip items.toList, Stands contents x.2 x.1 := by
  unfold itemStarts at h
  obtain ⟨found, _, h⟩ := bind_ok.1 h
  obtain ⟨_, size, h⟩ := bind_ok.1 h
  obtain ⟨_, stand, h⟩ := bind_ok.1 h
  simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
  subst h
  exact ⟨by simpa using require_ok.1 size, fun x mem => by
    simpa [Stands] using require_ok.1 (each_ok stand x mem)⟩

end WasmLink
