import WasmLinkMeaning

/-! What Bald fills into the fields of code and data, in plain terms. See clanker-docs/wasm-link-claim.md.

`Records` has the tables that `Patcher` reads: who a symbol resolves to, and the numbers that layout gave out. `Records.field` is the
number that `Patcher::value` makes of them for one relocation; verification/aeneas/WasmPatchValue.lean proves that it does.
`Records.Fits` says what each table has to mean for a `Link` and an `Image`. That is for selection and layout to prove. `field_holds`
then shows that each number is what the claim asks of the field, so nobody else has to look at relocation types. -/
namespace WasmLink.Meaning
open CoreLink

/-- What the patcher looks up about the symbol that a reference resolves to. -/
structure Resolved where
  func : Bool
  undefined : Bool
  /-- An undefined data symbol. Its address takes no addend. -/
  missing : Bool
  /-- Part of a data segment. -/
  placed : Bool
  /-- And that segment is thread-local. -/
  threadLocal : Bool
  /-- Marked as thread-local, whether or not it is defined. -/
  marked : Bool
  /-- A number, which stays the same wherever a loader places the module. -/
  absolute : Bool
  deriving Repr, DecidableEq, Inhabited

/-- Rows here are Bald's: an object in its list, which also has objects of its own, and a symbol. -/
structure Records where
  /-- The place of a file of the link in Bald's list of objects. -/
  object : Nat → Nat
  type : Nat → Nat → Option Nat
  resolve : Row → Row
  symbol : Row → Resolved
  /-- The import that calls of a replaceable function go through. -/
  call : Row → Option Nat
  value : Row → Option Nat
  /-- The global that holds a symbol's address. -/
  got : Row → Option Nat
  /-- Whether that global is an import. -/
  dynamic : Row → Bool
  /-- The table entry of a function, from its symbol and its number. -/
  slot : Row → Nat → Option Nat
  /-- Functions that only trap. -/
  stub : Nat → Bool
  address : Nat → Nat → Option Nat
  limit : Nat
  tlsBase : Nat
  tableBase : Nat
  /-- A loader places the module. -/
  pic : Bool
  /-- Memory is shared between threads. -/
  shared : Bool
  /-- Each thread has thread-locals of its own, in shared memory or not. -/
  threads : Bool

namespace Records

/-- What the field stores for a table entry. -/
def fromSlot (r : Records) (relative : Bool) (n : Nat) : Int := if relative then (n : Int)-r.tableBase else n

/-- The numbers that a field for an address may hold. -/
def inRange (r : Records) (f : Format) (role : Role) (v : Int) : Bool :=
  if f.encoding = .uleb then decide (0 ≤ v ∧ v < 2^f.bits ∧ v ≤ r.limit) else
    f.bits = 64 || decide (r.limit < 2^32) ||
      decide ((if f.encoding = .sleb ∨ role = .fromHere then -2^31 else 0) ≤ v ∧ v < 2^32)

/-- The base that an address counts from. -/
def base (r : Records) (role : Role) (o : Nat) (data : Option Nat) (offset : Nat) (threadLocal : Bool) : Option Int :=
  match role with
  | .fromThread => some r.tlsBase
  | .fromHere => do
    let place ← r.address o (← data)
    some ((if threadLocal && r.shared then (r.tlsBase : Int) else 0)+place+offset)
  | _ => some (if threadLocal && r.shared then r.tlsBase else 0)

/-- What a loader stores in place of the field. The patcher leaves zero there. -/
def loaded (r : Records) (t : Row) (role : Role) (fixed : Bool) (data : Bool) : Bool :=
  let s := r.symbol t
  fixed && data && (role = .slot || role = .address) &&
    if r.pic then
      (r.dynamic t && !(role = .address && !s.undefined)) || s.undefined || s.marked ||
        (role = .slot && ((r.value t).any fun n => (r.slot t n).isNone || r.stub n))
    else r.dynamic t

/-- The number that a field for a table entry gets. -/
def slotField (r : Records) (t : Row) (relative fixed : Bool) (data : Option Nat) : Option Int :=
  if fixed && r.pic && data.isNone then none
  else if r.loaded t (if relative then .slotFromBase else .slot) fixed data.isSome then some 0
  else match r.value t with
    | none => if !relative && (r.symbol t).func && (r.symbol t).undefined then some 0 else none
    | some n =>
      if r.dynamic t && !(relative && !(r.symbol t).undefined) then none
      else if r.stub n then some (r.fromSlot relative 0) else (r.slot t n).map (r.fromSlot relative)

/-- The number that a field for an address gets. -/
def addressField (r : Records) (o : Nat) (t : Row) (format : Format) (role : Role) (data : Option Nat) (offset : Nat)
    (addend : Int) : Option Int :=
  let s := r.symbol t
  let absolute := format.encoding = .fixed ∧ role = .address
  if absolute ∧ r.pic = true ∧ data = none then none
  else if role = .fromThread ∧ s.undefined = true then none
  else if r.loaded t role (format.encoding = .fixed) data.isSome then some 0
  else (r.value t).bind fun n =>
    if r.dynamic t = true ∧ ¬(absolute ∧ r.pic = true ∧ s.undefined = false) ∧ ¬(role ≠ .address ∧ s.undefined = false) then none
    else if s.missing then some n
    else if role ≠ .address ∧ r.pic = true ∧ s.absolute = true then none
    else if role = .fromThread ∧ r.threads = true ∧ s.placed = true ∧ s.threadLocal = false then none
    else (r.base role o data offset s.threadLocal).bind fun base =>
      if r.inRange format role (n+addend-base) then some (n+addend-base) else none

/-- The number that goes into the field of `fx`, in object `o`, before the field drops what it has no room for. `data` is the segment
that the field is in, if it is in data. None means that Bald refuses the link. -/
def field (r : Records) (o : Nat) (data : Option Nat) (fx : Fixup) : Option Int :=
  (field? fx.kind).bind fun (format, role) =>
  match fx.target with
  | .type n => if role = .type then (r.type o n).map Int.ofNat else none
  | .symbol i =>
    let t := r.resolve (o, i)
    let fixed := format.encoding = .fixed
    let named := (r.value t).map Int.ofNat
    match role with
    | .type => none
    | .func => ((r.call t).or (r.value t)).map Int.ofNat
    | .global => ((r.got t).or (r.value t)).map Int.ofNat
    | .table => named
    | .tag => if r.dynamic t then none else named
    | .slot => r.slotField t false fixed data
    | .slotFromBase => r.slotField t true fixed data
    | role => r.addressField o t format role data fx.offset fx.addend

/-- The same for a reference from file `f` of the link. -/
abbrev at_ (r : Records) (f i : Nat) : Row := r.resolve (r.object f, i)

/-- Function `n` is the one that a call means, or traps if the call does. -/
def Reaches (out : Module) (im : Image) (n : Nat) : Referent → Prop
  | .thing t _ => im.at t = some n
  | .trap type => Traps out n type
  | _ => True

/-- One of these fields, which are given by file, uses symbol `i` in this role. -/
def Uses (fields : Nat → Fixup → Prop) (f i : Nat) (role : Role) : Prop :=
  ∃ fx format, fields f fx ∧ fx.target = .symbol i ∧ field? fx.kind = some (format, role)

/-- One of them names symbol `i`. -/
def Names (fields : Nat → Fixup → Prop) (f i : Nat) : Prop := ∃ fx, fields f fx ∧ fx.target = .symbol i

/-- One of them holds the table entry of function `i`. In code that can be loaded anywhere, it counts from the base. -/
def Addressed (fields : Nat → Fixup → Prop) (f i : Nat) (near : Bool) : Prop :=
  Uses fields f i (if near then .slotFromBase else .slot)

/-- What the tables have to say for a link and its numbers. Selection owes who a symbol resolves to, and layout the numbers. Each
condition is about one table and one symbol, and mentions no type of relocation. `fields` has the fields of everything that is kept. The
tables need not say anything of what no field uses: Bald gives it no numbers. -/
structure Fits (r : Records) (l : Link) (out : Module) (im : Image) (fields : Nat → Fixup → Prop) : Prop where
  movable : r.pic = l.options.movable
  shared : r.shared = l.options.shared
  threads : r.shared = true → r.threads = true
  tlsBase : r.tlsBase = im.threadBase
  tableBase : r.tableBase = im.tableBase
  types : ∀ f fx n t o, fields f fx → fx.target = .type n → r.type (r.object f) n = some t → l.files[f]? = some o →
    typeAt o.module n ≠ none →
    t < 2^32 ∧ typeAt out t = typeAt o.module n
  /-- Calls go to the function that a symbol means, or to one that traps. -/
  calls : ∀ f i c n, Uses fields f i .func → l.callee f i = .ok c → ((r.call (r.at_ f i)).or (r.value (r.at_ f i))) = some n →
    n < 2^32 ∧ Reaches out im n c
  /-- A global that stands for a symbol, or holds its address. -/
  globals : ∀ f i c n, Uses fields f i .global → ((r.got (r.at_ f i)).or (r.value (r.at_ f i))) = some n →
    l.claim im f none ⟨0, 7, .symbol i, 0⟩ = .ok c → n < 2^32 ∧ c.Holds out im 32 n
  tables : ∀ f i t offset s n, Uses fields f i .table → l.symbol? (f, i) = some s → s.kind = .table → l.referent f i = .ok (.thing t offset) →
    r.value (r.at_ f i) = some n → im.at (l.used f i t) = some n
  tags : ∀ f i t n, Uses fields f i .tag → l.tag f i = .ok t → r.dynamic (r.at_ f i) = false → r.value (r.at_ f i) = some n →
    im.at t = some n
  /-- The table entry of a function whose address is taken. -/
  slots : ∀ f i near t offset n, Addressed fields f i near → l.address f i near = .ok (.thing (.slot t) offset) →
    r.value (r.at_ f i) = some n →
    offset = 0 ∧ r.stub n = false ∧ ∀ s, r.slot (r.at_ f i) n = some s → im.at (.slot t) = some s
  /-- Only a missing function has no number, if nobody calls it. A loader knows the address of any other. -/
  numbered : ∀ f i near x s, Addressed fields f i near → l.symbol? (f, i) = some s → s.kind = .func → l.address f i near = .ok x →
    x ≠ .null → r.pic = false → r.value (r.at_ f i) = none → (r.symbol (r.at_ f i)).undefined = false
  /-- A function without an address has none in the table, unless it is one with the wrong type. -/
  noSlot : ∀ f i near n s, Addressed fields f i near → l.symbol? (f, i) = some s → s.kind = .func → l.address f i near = .ok .null →
    r.value (r.at_ f i) = some n → r.stub n = false → r.slot (r.at_ f i) n = none
  trapSlots : ∀ f i near type n, Addressed fields f i near → l.address f i near = .ok (.trap type) → r.value (r.at_ f i) = some n →
    if r.stub n then (l.symbol? (f, i)).any Symbol.weak = true
    else ∀ s, r.slot (r.at_ f i) n = some s → 0 < s ∧ r.tableBase ≤ s ∧ s < 2^32 ∧ ∃ j, entryAt out im.table s = some j ∧ Traps out j type
  /-- The address of data. `offset` counts from the start of its segment or string. -/
  addresses : ∀ f i near t offset n s, Names fields f i → l.symbol? (f, i) = some s → s.kind = .data →
    l.address f i near = .ok (.thing t offset) →
    t.isLoaderAddress = false → r.value (r.at_ f i) = some n →
    (∀ m, im.at t = some m → n = m+offset) ∧ (r.symbol (r.at_ f i)).threadLocal = l.threadLocal t ∧ (r.symbol (r.at_ f i)).missing = false
  numbers : ∀ f i near a n, Names fields f i → l.address f i near = .ok (.number a) → r.value (r.at_ f i) = some n →
    n = a ∧ (r.symbol (r.at_ f i)).threadLocal = false ∧ (r.symbol (r.at_ f i)).missing = false ∧ (r.symbol (r.at_ f i)).absolute = true
  /-- Data that a loader supplies has no number of its own, or is imported. -/
  outside : ∀ f i t offset n s, Names fields f i → l.symbol? (f, i) = some s → s.kind = .data → l.address f i true = .ok (.thing t offset) →
    t.isLoaderAddress = true → r.value (r.at_ f i) = some n → r.dynamic (r.at_ f i) = true ∧ (r.symbol (r.at_ f i)).undefined = true
  /-- Missing data has address zero. In a movable module only whole addresses in data may refer to it. -/
  absent : ∀ f i near n s fx format role, fields f fx → fx.target = .symbol i → field? fx.kind = some (format, role) →
    l.symbol? (f, i) = some s → s.kind = .data → l.address f i near = .ok .null → r.value (r.at_ f i) = some n →
    n = 0 ∧ (r.symbol (r.at_ f i)).missing = true ∧ (r.symbol (r.at_ f i)).undefined = true ∧
      (r.pic = true → role = .address ∧ format.encoding = .fixed)
  /-- Only what another module supplies is imported by address, unless the module is movable. -/
  own : ∀ f i near x, Names fields f i → l.address f i near = .ok x → l.options.movable = false → x ≠ .null →
    (∀ t offset, x = .thing t offset → t.isLoaderAddress = false) → r.dynamic (r.at_ f i) = false
  /-- The place of a field in data. -/
  places : ∀ f s n, im.at (.data f s 0) = some n → r.address (r.object f) s = some n
  /-- What the module stores before the program runs is where it should be. That is about code of the linker's own. -/
  stores : ∀ f s n info bytes fixups fx c, im.at (.data f s 0) = some n → l.segment? f s = some (info, bytes, fixups) → fx ∈ fixups →
    l.claim im f (some n) fx = .ok c → c.at?.isSome = true → ∀ bits v, (field? fx.kind).map (·.1.bits) = some bits → c.Holds out im bits v

end Records
end WasmLink.Meaning
