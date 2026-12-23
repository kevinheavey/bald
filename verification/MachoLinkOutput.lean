import MachoLinkLayout

/-! What the finished image has to say, now that everything has its
address: the meaning of each symbol, the pointers for dyld, the symbol
table and the rows for the unwinder. The writer encodes these and the audit looks for
them in the bytes. -/
namespace MachoLink
open CoreLink
open Std

/-- A pointer into this image. C++ sets the top bit of the pointers to some
type names, and any program may put a tag there. -/
def Pointer.to (address : Nat) (target : Int) (auth : Option Auth) : Pointer :=
  let word := (target%2^64).toNat
  { address, word := .rebase (word%2^56), high := word/2^56, auth }

structure Output where
  plan : Plan
  layout : Layout
  deriving Inhabited

namespace Output
variable (x : Output)

def job : Job := x.plan.job
def files : Array ObjectFile := x.plan.job.resolved.files

/-- Where a piece went, and an offset from there. -/
def spot : Nat × Nat → Option Nat
  | (i,offset) => (x.layout.places[i]?).join.map (· + offset)

/-- The address of a cell or stub, counted in its section. -/
def cell (segment name : String) (size : Nat) (n : Numbered Referent) (r : Referent) : Option Nat := do
  let s ← x.layout.find? segment name
  return s.address+size*(← n.index[r]?)

def slot (r : Referent) : Option Nat :=
  x.cell (if Options.protects x.job.platform then "__DATA_CONST" else "__DATA") "__got" 8 x.plan.slots r

def stub (r : Referent) : Option Nat := x.cell "__TEXT" "__stubs" (Tables.stubSize x.job.arch) x.plan.stubs r

def thread (r : Referent) : Option Nat := x.cell "__DATA" "__thread_ptrs" 8 x.plan.threads r

/-- Whether an object's section holds descriptors of thread-local variables. -/
def describes (file section_ : Nat) : Bool := ((x.files[file]?).bind (·.sections[section_]?)).any fun s => s.type == 0x13

def shared : Referent → Bool
  | .global name => x.job.shared name
  | .own .. => false

/-- What the relocation formulas need to know about a symbol. -/
def resolve (r : Referent) : Option Reloc.Resolved :=
  let made : Reloc.Resolved := { home := .outside, stub := (x.stub r).map Int.ofNat, slot := (x.slot r).map Int.ofNat
                                 thread := (x.thread r).map Int.ofNat, coalesced := x.shared r }
  match x.job.resolved.home r with
  | .missing => none
  | .outside p => some { made with descriptor := p.threadLocal }
  | .absolute v => some { made with home := .constant v }
  | .header => some { made with home := .image x.layout.base }
  | h => do
    let a ← x.spot (← x.plan.pieces.of x.job.resolved h)
    return { made with home := .image a, descriptor := match h with | .inside f k _ => x.describes f k | _ => false }

def context (file : Nat) : Reloc.Context where
  arch := x.job.arch
  symbol := fun i => x.resolve (x.job.resolved.referent file i)
  start := fun k => ((x.files[file]?).bind (·.sections[k]?)).elim 0 (Int.ofNat ·.address)
  inside := fun k a => if a < 0 then none else
    ((x.plan.pieces.locate x.job.resolved file k a.toNat).bind x.spot).map Int.ofNat
  apart := fun i addend =>
    match x.job.resolved.home (x.job.resolved.referent file i) with
    | .inside f k _ =>
      if ((x.files[f]?).bind (·.sections[k]?)).any isStrings then
        ((x.plan.pieces.reach x.job.resolved file (.symbol i,addend)).bind x.spot).map fun a => (a : Int)
      else none
    | _ => none

/-- A field of a live piece. -/
structure Field where
  piece : Nat
  file : Nat
  address : Nat
  fixup : Fixup
  deriving Inhabited

def fields : List Field :=
  (List.range x.plan.pieces.all.size).flatMap fun i =>
    let p := x.plan.pieces.all[i]!
    match (x.layout.places[i]?).join, p.file with
    | some a, some file => p.fixups.toList.map fun q => ⟨i,file,a+q.offset,q⟩
    | _, _ => []

/-- Where a call of a symbol has to arrive: at its stub or, without one, at the symbol. -/
def landing (r : Referent) : Option Nat :=
  match x.resolve r with
  | none => none
  | some d => match d.stub, d.home with
    | some a, _ => some a.toNat
    | none, .image a => some a.toNat
    | none, _ => none

/-- Whether a `bl` at one address can reach another: 128 MB either way. -/
def reaches (source target : Nat) : Bool := Reloc.fits 26 (((target : Int)-source)/4)

/-- The thunk that a call has to go through because the symbol is too far away. -/
def Field.detour (f : Field) (r : Referent) : Option Nat :=
  if f.fixup.kind.code != 2 then none else
  match x.layout.thunks[r]?, x.landing r with
  | some all, some a => if reaches f.address a then none else all.find? (reaches f.address)
  | _, _ => none

/-- The file's context, where a thunk takes the place of a stub. -/
def Field.context (f : Field) : Reloc.Context :=
  let symbol := fun i =>
    let r := x.job.resolved.referent f.file i
    (x.resolve r).map fun d => match f.detour x r with
      | some a => { d with stub := some (a : Int) }
      | none => d
  { x.context f.file with symbol }

def Field.source (f : Field) : Piece := x.plan.pieces.all[f.piece]!

def Field.site (f : Field) : Reloc.Site where
  address := f.address
  source := (f.source x).address+f.fixup.offset
  template := if (f.source x).flags%256 == 0x13 then x.layout.template else none

/-- The formula's result: bytes for the field, or a pointer for dyld. -/
def Field.result (f : Field) : Result Reloc.Output :=
  Reloc.apply (f.context x) (f.site x) f.fixup (f.source x).data

/-- The pointers that make dyld store a symbol's address plus an addend.
Chained fixups say it once. The older streams fill in this image's
own choice or a library's, and then the one that all images share. -/
def ask (address : Nat) (r : Referent) (addend : Int) : Result (List Pointer) :=
  let weak := fun name optional => (Word.bind .weak name addend optional)
  match r, x.job.resolved.home r with
  | .global name, .outside p =>
    let optional := x.plan.optional name
    let plain := Word.bind (x.plan.origin p) name addend optional
    if !p.weak then .ok [{ address, word := plain }]
    else if x.plan.chained then .ok [{ address, word := weak name optional }]
    else .ok [{ address, word := plain },{ address, word := weak name optional, stage := .shared }]
  | _, _ =>
    match (x.resolve r).map Reloc.Resolved.home with
    | some (.image a) =>
      let here := Pointer.to address (a+addend) none
      match r, x.shared r with
      | .global name, true =>
        .ok (if x.plan.chained then [{ address, word := weak name false }]
          else [here,{ address, word := weak name false, stage := .shared }])
      | _, _ => .ok [here]
    | _ => .error "a pointer to a symbol without an address"

/-- What a field or cell puts into the image: pointers for dyld, and numbers
with their addresses and widths. -/
structure Effect where
  pointers : List Pointer
  stored : List (Nat × Nat × Nat)
  deriving Inhabited

def Field.effect (f : Field) : Result Effect :=
  label s!"{x.files[f.file]!.path}: {(f.source x).segment},{(f.source x).name}+{(f.source x).start+f.fixup.offset}"
    (f.result x >>= fun
      | .store patches => return ⟨[],patches.map fun q => (f.address-f.fixup.offset+q.offset,q.width,q.value)⟩
      | .pointer p => match p.to with
        | .here a => return ⟨[.to f.address a p.auth],[]⟩
        | .bound i addend => do return ⟨← x.ask f.address (x.job.resolved.referent f.file i) addend,[]⟩)

/-- A cell of an absolute symbol holds a number. dyld fills in the others. -/
def fill (c : Nat × Referent) : Result Effect :=
  match (x.resolve c.2).map Reloc.Resolved.home with
  | some (.constant v) => .ok ⟨[],[(c.1,8,(v%2^64).toNat)]⟩
  | _ => do return ⟨← x.ask c.1 c.2 0,[]⟩

/-- The cells, with their addresses. -/
def cells : List (Nat × Referent) :=
  x.plan.slots.all.toList.filterMap (fun r => (x.slot r).map (·,r)) ++
    x.plan.threads.all.toList.filterMap (fun r => (x.thread r).map (·,r))

/-- Everything that fields and cells put into the image. -/
def effects : Result (List Effect) := do
  return (← x.fields.mapM (Field.effect x)) ++ (← x.cells.mapM x.fill)

/-! ### Tables -/

/-- LC_MAIN names the program's own function, or the stub of a library's. -/
def entry : Result (Option Entry) := do
  if x.job.options.kind != .program then return none
  let r := x.job.resolved.named x.job.options.entry
  let some a := (match (x.resolve r).map Reloc.Resolved.home with
    | some (.image a) => some a.toNat
    | _ => x.stub r) | throw s!"the entry point {x.job.options.entry} is not a function"
  return some (.main a x.job.options.stack)

/-- N_NO_DEAD_STRIP and other instructions to the static linker stay behind. -/
def keptBits (desc : Nat) : Nat := desc &&& 0x10

def sectionAt (address : Nat) (within : String × String) : Option Nat :=
  x.layout.sections.findIdx? fun s => (s.segment,s.name) == within && s.address ≤ address && address ≤ s.address+s.size

/-- A definition's row, by the piece that holds it. -/
def row (name : String) (spot : Nat × Nat) (external : Bool) (desc : Nat) : Option OutputSymbol := do
  let a ← x.spot spot
  let p ← x.plan.pieces.all[spot.1]?
  let k ← x.sectionAt a (Layout.target (Options.protects x.job.platform) p)
  return { name, place := .inside k a, external, hidden := false, desc }

/-- Names for the assembler, which start with `l` or `L`. -/
def temporary (name : String) : Bool := name.isEmpty || name.startsWith "l" || name.startsWith "L"

/-- Names that this image keeps to itself, for debuggers. -/
def localRows : List OutputSymbol := Id.run do
  if x.job.options.stripLocals then return []
  let mut out := []
  for i in [0:x.plan.pieces.all.size] do
    let p := x.plan.pieces.all[i]!
    let some file := p.file | continue
    if !x.plan.live[i]! then continue
    for k in p.symbols do
      let s := x.files[file]!.symbols[k]!
      if s.external || temporary s.name then continue
      if let some r := x.row s.name (i,s.value-p.address) false (keptBits s.desc) then out := r :: out
  return out.reverse

/-- The global definitions that this image contains, and whether others see them. -/
def globalRows : List (Bool × OutputSymbol) := Id.run do
  let mut out := []
  for g in x.job.resolved.table.globals do
    let some c := g.chosen | continue
    let seen := x.job.visible g.name
    let h := x.job.resolved.home (x.job.resolved.named g.name)
    -- An alias is as weak as its target.
    let weak := (x.job.resolved.chosen (x.job.resolved.follow g.name)).any (·.claim.weak)
    let desc := keptBits (((x.files[c.file]?).bind (·.symbols[c.symbol]?)).elim 0 (·.desc)) + if weak && seen then 0x80 else 0
    match h with
    | .header => out := (seen,{ name := g.name, place := .inside 0 x.layout.base, external := seen, hidden := false, desc }) :: out
    | .absolute v => out := (seen,{ name := g.name, place := .absolute v, external := seen, hidden := false, desc }) :: out
    | _ =>
      if let some s := x.plan.pieces.of x.job.resolved h then
        if x.plan.live[s.1]! then
          if let some r := x.row g.name s seen desc then out := (seen,r) :: out
  if x.job.options.kind == .program then
    let name := "__mh_execute_header"
    let o := x.job.options
    let any := fun (ps : List String) => ps.any (Options.matches_ · name)
    let seen := if o.exported.isEmpty && o.exportedFiles.isEmpty then !any o.unexported else any o.exported
    out := (seen,{ name, place := .inside 0 x.layout.base, external := seen, hidden := false, desc := 0x10 }) :: out
  return out.mergeSort fun a b => a.2.name ≤ b.2.name

/-- The library's number as the high byte of `n_desc`. -/
def ordinal : Origin → Nat
  | .library k => k+1
  | .self | .weak => 0
  | .main => 0xff
  | .flat => 0xfe

/-- One row for each name that dyld looks up elsewhere. -/
def importRows : List OutputSymbol :=
  x.plan.imports.all.toList.filterMap fun name =>
    match x.job.resolved.home (.global name) with
    | .outside p =>
      let origin := x.plan.origin p
      let optional := x.plan.optional name
      some { name, place := .undefined origin optional, external := true, hidden := false
             desc := 256*ordinal origin+(if optional then 0x40 else 0)+if p.weak then 0x80 else 0 }
    | _ => none

/-- Local definitions, then external ones, then imports, as LC_DYSYMTAB requires. -/
def symbols : List OutputSymbol × List OutputSymbol × List OutputSymbol :=
  let globals := x.globalRows
  (x.localRows ++ (globals.filter (!·.1)).map (·.2) |>.filter fun s => !x.job.options.stripLocals || s.external,
    (globals.filter (·.1)).map (·.2),x.importRows)

/-- The function that chooses what a name stands for, if there is one. -/
def resolver (name : String) : Option Nat := do
  let c ← x.job.resolved.chosen (x.job.resolved.follow name)
  let (_,function) ← (← x.files[c.file]?).resolvers.find? (·.1 == c.symbol)
  x.spot (← x.plan.pieces.of x.job.resolved (x.job.resolved.home (.own c.file function)))

/-- The names that dyld finds here but takes from a library. -/
def reexports : List Export :=
  x.job.reexports.filterMap fun (name,target,p) =>
    match x.plan.origin p with
    | .library k => some ⟨name,.reexport k target p.threadLocal,p.weak⟩
    | _ => none

/-- The export trie lists every external definition. -/
def exports : Result (List Export) := do
  let own ← x.symbols.2.1.mapM fun s =>
    let weak := s.desc &&& 0x80 != 0
    match s.place with
    | .absolute v => return ⟨s.name,.absolute v,weak⟩
    | .inside k a =>
      let target := match x.resolver s.name with
        | some f => .resolver a f
        | none => if (x.layout.sections[k]?).any (·.flags%256 == 0x13) then .threadLocal a else .regular a
      return ⟨s.name,target,weak⟩
    | _ => throw s!"{s.name} has no address to export"
  return (own ++ x.reexports).mergeSort fun a b => a.name ≤ b.name

/-- The names of stubs and cells, in the order of the sections that hold them. -/
def named : List Referent := x.plan.stubs.all.toList ++ x.plan.slots.all.toList ++ x.plan.threads.all.toList

def indirect : List Indirect :=
  let (locals,externals,imports) := x.symbols
  let rows : HashMap String Nat := ((externals ++ imports).zipIdx locals.length).foldl (fun m (s,i) => m.insert s.name i) {}
  x.named.map fun
    | .global name => (rows[name]?).elim .unnamed .symbol
    | .own .. => .unnamed

/-- What the unwinder has to find from each address between the row's start and `stop`. -/
structure Rule where
  row : Unwind
  stop : Nat
  /-- The unwind program, if it is in `__eh_frame`. -/
  program : Option ByteArray
  deriving DecidableEq, Inhabited

/-- The encoding of a function whose record in `__eh_frame` is this piece. It
has 24 bits for the record's place. Zero makes the unwinder search all records. -/
def deferring (encoding record : Nat) : Result Nat := do
  let some a := x.spot (record,0) | throw "an unwind record is not in the output"
  let some s := x.layout.find? "__TEXT" "__eh_frame" | throw "there is no __eh_frame"
  let offset := a-s.address
  return encoding+if offset < 2^24 then offset else 0

/-- A rule for each function, and rules without an encoding between them. -/
def unwindRows : Result (List Rule × Nat) := do
  let rows ← x.plan.functions.toList.mapM fun f => do
    let some start := x.spot (f.piece,f.offset) | throw "an unwind record is about a function that is not in the output"
    let personality ← match f.personality with
      | none => pure none
      | some r => match x.slot r with
        | some a => pure (some a)
        | none => throw "a personality function has no cell"
    let lsda ← match f.lsda with
      | none => pure none
      | some s => match x.spot s with
        | some a => pure (some a)
        | none => throw "an exception table is not in the output"
    let encoding ← match f.frame with
      | none => pure f.encoding
      | some (record,_) => x.deferring f.encoding record
    return (⟨⟨start,encoding,personality,lsda⟩,start+f.length,f.frame.map (·.2)⟩ : Rule)
  let sorted := rows.mergeSort fun a b => a.row.start ≤ b.row.start
  let mut out := []
  let mut finish := 0
  for r in sorted do
    require (finish ≤ r.row.start) s!"two unwind records are about the code at {r.row.start}"
    if finish != 0 && finish < r.row.start then out := ⟨⟨finish,0,none,none⟩,r.row.start,none⟩ :: out
    out := r :: out
    finish := r.stop
  return (out.reverse,finish)

/-- Starts of functions, for debuggers: whatever a symbol names in the code, and what has an unwind record. -/
def functionStarts : List Nat := Id.run do
  let mut out := []
  for i in [0:x.plan.pieces.all.size] do
    let p := x.plan.pieces.all[i]!
    let some a := (x.layout.places[i]?).join | continue
    if p.flags &&& 0x80000400 == 0 || p.size == 0 then continue
    let some file := p.file | continue
    for k in p.symbols do
      let s := x.files[file]!.symbols[k]!
      if s.value < p.address+p.size && s.desc &&& 0x200 == 0 then out := (a+(s.value-p.address)) :: out
  let records := x.plan.functions.toList.filterMap fun f => x.spot (f.piece,f.offset)
  return ((records ++ out).mergeSort (· ≤ ·)).eraseReps

/-- LC_DATA_IN_CODE: ranges in the file that are not instructions. -/
def dataInCode : List DataInCode := Id.run do
  let mut out := []
  for file in [0:x.files.size] do
    let f := x.files[file]!
    for d in f.dataInCode do
      let some k := f.sections.findIdx? fun s => s.address ≤ d.address && d.address < s.address+s.size | continue
      let some a := (x.plan.pieces.locate x.job.resolved file k d.address).bind x.spot | continue
      out := ⟨a-x.layout.base,d.length,d.kind⟩ :: out
  return out.mergeSort fun a b => a.address ≤ b.address

/-- Names whose strong definition here replaces a library's weak one. -/
def replacing : List String :=
  x.symbols.2.1.filterMap fun s =>
    if s.desc &&& 0x80 == 0 && ((x.job.resolved.offered[s.name]?).any (·.provider.weak)) then some s.name else none

end Output
end MachoLink
