import MachoLinkReadTbd

/-! What Bald's reader of text stubs has of a whole file, and what its driver makes of that. Both say what the Lean linker's libraries do. -/
namespace MachoLink.Bald.Stub

/-- A library of a file. The numbers are where its names start in the lists of the file. -/
structure Place where
  installName : String
  current : Nat
  compatibility : Nat
  exports : Nat
  weak : Nat
  threads : Nat
  reexports : Nat
  limited : Bool
  deriving DecidableEq

/-- The names of all libraries together, and the libraries in the order of the file. The clients and the umbrella are those of the first one. -/
structure File where
  exports : List String
  weak : List String
  threads : List String
  reexports : List String
  libraries : List Place
  clients : List String
  umbrella : Option String

def part {α : Type} (l : List α) (i j : Nat) : List α := (l.drop i).take (j-i)

/-- The names of library `i`, up to where the next one's start. -/
def File.owned (f : File) (names : List String) (starts : Place → Nat) (i : Nat) (p : Place) : List String := part names (starts p) ((f.libraries[i+1]?.map starts).getD names.length)

/-- Names of Bald's say the same as a library. It only keeps the `asked` ones. -/
structure Names (asked : String → Bool) (exports weak threads : List String) (l : Library) : Prop where
  exports : ∀ x, x ∈ exports ↔ asked x = true ∧ ∃ y ∈ l.exports.toList, y.name = x
  weak : ∀ x, x ∈ weak ↔ ∃ y ∈ l.exports.toList, y.name = x ∧ y.weak = true
  threads : ∀ x, x ∈ threads ↔ asked x = true ∧ ∃ y ∈ l.exports.toList, y.name = x ∧ y.threadLocal = true

/-- Bald and the Lean linker say the same about a library. -/
structure SameLibrary (asked : String → Bool) (f : File) (i : Nat) (p : Place) (l : Library) : Prop where
  name_ : p.installName = l.installName
  current : p.current = l.current
  compatibility : p.compatibility = l.compatibility
  names : Names asked (f.owned f.exports (·.exports) i p) (f.owned f.weak (·.weak) i p) (f.owned f.threads (·.threads) i p) l
  reexports : ∀ x, x ∈ f.owned f.reexports (·.reexports) i p ↔ x ∈ l.reexports
  limited : l.clients ≠ [] → p.limited = true

/-- They say the same about a file. -/
structure SameFile (asked : String → Bool) (f : File) (ls : List Library) : Prop where
  count : f.libraries.length = ls.length
  libraries : ∀ (i : Nat) p l, f.libraries[i]? = some p → ls[i]? = some l → SameLibrary asked f i p l
  clients : ∀ l ∈ ls.head?, ∀ x, x ∈ f.clients ↔ x ∈ l.clients
  umbrella : ∀ l ∈ ls.head?, f.umbrella = l.umbrella
  /-- The first library's names are the first ones, and the others' follow in order. -/
  start : ∀ p ∈ f.libraries.head?, p.exports = 0 ∧ p.weak = 0 ∧ p.threads = 0 ∧ p.reexports = 0
  order : ∀ (i j : Nat) p q, i ≤ j → f.libraries[i]? = some p → f.libraries[j]? = some q → p.reexports ≤ q.reexports
  inside : ∀ p ∈ f.libraries, p.reexports ≤ f.reexports.length

theorem named_inj {a b : String} (h : CoreLink.named a = CoreLink.named b) : a = b := by
  have h := congrArg CoreLink.letters h
  unfold CoreLink.named CoreLink.spell at h
  rw [CoreLink.letters_exact fun _ m => by obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact x.toNat_lt,
    CoreLink.letters_exact fun _ m => by obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact x.toNat_lt] at h
  have inj : ∀ {l m : List UInt8}, l.map UInt8.toNat = m.map UInt8.toNat → l = m := by
    intro l
    induction l with
    | nil => intro m h; cases m <;> simp_all
    | cons x l ih =>
      intro m h
      cases m with
      | nil => simp at h
      | cons y m =>
        simp only [List.map_cons,List.cons.injEq] at h
        rw [UInt8.toNat_inj.mp h.1,ih h.2]
  exact String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp (inj h)))

/-! The driver's record -/

/-- What the driver keeps of a library after the first. -/
structure Inner where
  installName : String
  current : Nat
  compatibility : Nat
  exports : List String
  weak : List String
  threads : List String
  limited : Bool
  /-- Whether the first library passes it on. -/
  passed : Bool

/-- What the driver keeps of a stub. -/
structure Record where
  installName : String
  current : Nat
  compatibility : Nat
  exports : List String
  weak : List String
  threads : List String
  clients : List String
  umbrella : Option String
  inner : List Inner
  /-- The libraries outside of the file that the first one passes on. -/
  outside : List String

/-- The names that the first library passes on, directly or through others of the file. The first with a name counts. -/
inductive Passed (l : Library) (others : List Library) : String → Prop
  | first {x} : x ∈ l.reexports → Passed l others x
  | more {x y o} : Passed l others y → y ≠ l.installName → others.find? (·.installName == y) = some o → x ∈ o.reexports → Passed l others x

/-- The driver's record says what the libraries of the file do. -/
structure Record.Means (asked : String → Bool) (r : Record) (l : Library) (others : List Library) : Prop where
  name_ : r.installName = l.installName
  current : r.current = l.current
  compatibility : r.compatibility = l.compatibility
  names : Names asked r.exports r.weak r.threads l
  clients : ∀ x, x ∈ r.clients ↔ x ∈ l.clients
  umbrella : r.umbrella = l.umbrella
  count : r.inner.length = others.length
  inner : ∀ (i : Nat) n o, r.inner[i]? = some n → others[i]? = some o →
    n.installName = o.installName ∧ n.current = o.current ∧ n.compatibility = o.compatibility ∧ Names asked n.exports n.weak n.threads o ∧ (o.clients ≠ [] → n.limited = true)
  passed : ∀ (i : Nat) n, r.inner[i]? = some n → (n.passed = true ↔ ∃ x, Passed l others x ∧ x ≠ l.installName ∧ others.findIdx? (·.installName == x) = some i)
  outside : ∀ x, x ∈ r.outside ↔ Passed l others x ∧ x ≠ l.installName ∧ ∀ o ∈ others, o.installName ≠ x

end MachoLink.Bald.Stub
