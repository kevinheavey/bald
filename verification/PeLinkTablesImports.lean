import PeLinkTablesRead

/-! Write the tables that tell the loader what to import, at startup and
at the first call. Reading them back gives the same imports. -/
namespace PeLink.Tables
open CoreLink

/-- Names with hints start at even addresses. -/
def padEven (x : List UInt8) : List UInt8 := if x.length%2 = 0 then x else x ++ [0]

theorem holds_padEven {m : Memory} {a : Nat} {x : List UInt8} (h : m.Holds a (padEven x)) :
    m.Holds a x := by
  unfold padEven at h; split at h
  · exact h
  · exact (Memory.holds_append.mp h).1

def hintedName : ImportName → List UInt8
  | .ordinal _ => []
  | .named s hint => padEven (leBytes 2 hint ++ ended s)

/-- Each name with its value in the lookup table, when the hinted names
are written from `q`. -/
def lookups (w : Nat) : Nat → List ImportName → List (ImportName × Nat)
  | _, [] => []
  | q, .ordinal n :: r => (.ordinal n,2^(8*w-1)+n) :: lookups w q r
  | q, .named s hint :: r =>
    (.named s hint,q) :: lookups w (q+(hintedName (.named s hint)).length) r

/-- The lookup table. The slots start with the same bytes. -/
def lookupBytes (w q : Nat) (names : List ImportName) : List UInt8 :=
  (lookups w q names).flatMap (fun x => leBytes w x.2) ++ leBytes w 0

def _root_.PeLink.Import.names (i : Import) : List ImportName := i.slots.toList.map (·.2)

/-- The address of the first slot. -/
def _root_.PeLink.Import.first (i : Import) : Nat := (i.slots[0]?.map (·.1)).getD 0

/-- A library's names, which end with its own. -/
def _root_.PeLink.Import.strings (i : Import) : List UInt8 := i.names.flatMap hintedName ++ padEven (ended i.library)

/-- Where the parts of one library's import are written. -/
structure Placed (α : Type) where
  item : α
  lookup : Nat
  strings : Nat

/-- Lookup tables from `l` and names from `q`. -/
def place (w : Nat) (get : α → Import) : Nat → Nat → List α → List (Placed α)
  | _, _, [] => []
  | l, q, x :: r =>
    ⟨x,l,q⟩ :: place w get (l+w*((get x).names.length+1)) (q+(get x).strings.length) r

def Placed.name (get : α → Import) (p : Placed α) : Nat :=
  p.strings+((get p.item).names.flatMap hintedName).length

/-- Whether an import can be written in the slots it names. -/
def _root_.PeLink.Import.valid (w : Nat) (delayed : Bool) (i : Import) : Bool :=
  i.delayed == delayed && writable i.library && 0 < i.first && i.first < 2^32
  && i.slots == slotsAt w i.first i.names
  && i.names.all fun
    | .ordinal n => n < 65536
    | .named s hint => writable s && hint < 65536

/-- Whether the addresses of a library's parts fit in the table. The top
bit of a lookup table entry marks an ordinal. -/
def Placed.fits (w : Nat) (get : α → Import) (p : Placed α) : Bool :=
  0 < p.lookup && p.lookup < 2^32 && 0 < p.strings && p.name get < 2^31
  && (lookups w p.strings (get p.item).names).all fun
    | (.ordinal _,_) => true
    | (.named .., v) => 0 < v && v < 2^31

/-- Lookup tables, then the directory, then names. Returns the address of
the directory and all of the bytes. -/
def importBytes (w stride : Nat) (get : α → Import) (row : Placed α → List UInt8)
    (address : Nat) (xs : List α) : Nat × List (Placed α) × List UInt8 :=
  let directory := address+(xs.map fun x => w*((get x).names.length+1)).sum
  let placed := place w get address (directory+stride*(xs.length+1)) xs
  (directory,placed,placed.flatMap (fun p => lookupBytes w p.strings (get p.item).names)
    ++ (placed.flatMap row ++ leBytes stride 0) ++ xs.flatMap (fun x => (get x).strings))

def importRowBytes (p : Placed Import) : List UInt8 :=
  leBytes 4 p.lookup ++ leBytes 8 0 ++ leBytes 4 (p.name id) ++ leBytes 4 p.item.first

def checkImports (w : Nat) (delayed : Bool) (get : α → Import) (address : Nat)
    (xs : List α) (placed : List (Placed α)) : Result Unit := do
  require (address%8 = 0) "import tables are not aligned"
  each xs (fun x => (get x).valid w delayed) fun x => s!"cannot import from {(get x).library}"
  each placed (·.fits w get) fun p => s!"imports from {(get p.item).library} are out of range"

/-- The import directory and everything it points to, with the initial
contents of each slot. -/
def writeImports (machine : Machine) (address : Nat) (imports : List Import) : Result Table := do
  let w := machine.width
  let (directory,placed,bytes) := importBytes w 20 id importRowBytes address imports
  checkImports w false id address imports placed
  return ⟨(directory,20*(imports.length+1)),
    .ofList address bytes :: placed.map fun p =>
      .ofList p.item.first (lookupBytes w p.strings p.item.names)⟩

/-- Space for the lookup tables, directory and names, which does not
depend on where they go. -/
def importSize (machine : Machine) (imports : List Import) : Nat :=
  (importBytes machine.width 20 id importRowBytes 0 imports).2.2.length

def delayRowBytes (p : Placed DelayImport) : List UInt8 :=
  leBytes 4 1 ++ leBytes 4 (p.name (·.imports)) ++ leBytes 4 p.item.handle ++ leBytes 4 p.item.imports.first
    ++ leBytes 4 p.lookup ++ leBytes 12 0

def DelayImport.valid (w base : Nat) (d : DelayImport) : Bool :=
  d.handle < 2^32 && d.stubs.length == d.imports.names.length
  && d.stubs.all fun s => base+s < 256^w

/-- The delay import directory and everything it points to. Each slot
starts with the absolute address of its stub, which needs a base
relocation. The writer leaves the word for the module handle alone. -/
def writeDelayImports (machine : Machine) (base address : Nat) (imports : List DelayImport) :
    Result Table := do
  let w := machine.width
  let (directory,placed,bytes) := importBytes w 32 (·.imports) delayRowBytes address imports
  checkImports w true (·.imports) address imports placed
  each imports (·.valid w base) fun d => s!"bad stubs for {d.imports.library}"
  return ⟨(directory,32*(imports.length+1)),
    .ofList address bytes :: imports.map fun d =>
      .ofList d.imports.first (d.stubs.flatMap fun s => leBytes w (base+s))⟩

/-- As `importSize`. -/
def delayImportSize (machine : Machine) (imports : List DelayImport) : Nat :=
  (importBytes machine.width 32 (·.imports) delayRowBytes 0 imports).2.2.length

end PeLink.Tables
