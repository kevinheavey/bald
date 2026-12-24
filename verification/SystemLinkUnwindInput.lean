import SystemLinkSight
import LinkReferenceDynamicSource
import LinkReferenceCfaProofs

/-! The frame descriptions and exception tables of the inputs, by the places where the inputs have
them. No address is involved, so that every file made from the same plan can be compared with
the same list. Each fact about an input comes with its proof. -/
namespace SystemLink.Unwinding
open Relr.Elf LinkReference.Frames
open LinkReference.Dynamic.Exceptions (Language lsda)

/-- The decoder's form of an exception table. -/
abbrev Lsda := LinkReference.Dynamic.RuntimeCompare.Unwind.Source

/-- One frame description in an input section, with its header. The instructions of both are
decoded. `lsda` and `routine` are the places of the two pointers for exceptions, counted from the
start of the record and of the header. -/
structure Recipe (c : Contribution) where
  start : Nat
  size : Nat
  cie : Nat
  csize : Nat
  /-- Where the instructions start in the record and in the header. -/
  first : Nat
  rules : Nat
  /-- The size of the described code. -/
  span : Nat
  lsda : Option Nat
  routine : Option Nat
  ops : List Cfa.Op
  opening : List Cfa.Op
  inside : start+size ≤ c.data.size ∧ cie+csize ≤ c.data.size
  sizes : number c.data start 4+4 = size ∧ number c.data cie 4+4 = csize
  back : number c.data (cie+4) 4 = 0 ∧ cie+number c.data (start+4) 4 = start+4
  spanned : number c.data (start+12) 4 = span ∧ 0 < span
  bounds : 16 ≤ first ∧ first ≤ size ∧ 8 ≤ rules ∧ rules ≤ csize
  pointers : (∀ f ∈ lsda, 16 ≤ f ∧ f+4 ≤ first) ∧ ∀ f ∈ routine, 8 ≤ f ∧ f+4 ≤ rules
  program : Cfa.decode (Relr.Store.read (bytes c.data) (start+first) (size-first)) = some ops
  runs : (Cfa.interpret ops span).isSome = true
  opens : Cfa.decode (Relr.Store.read (bytes c.data) (cie+rules) (csize-rules)) = some opening

/-- What the letters of a header say: where its instructions start, whether its records have an
exception table, and where the pointer to the personality routine is. -/
structure Letters where
  rules : Nat
  sized : Bool := false
  table : Bool := false
  routine : Option Nat := none

/-- Read the header at `p`. Pointers take four bytes and count from their own place, which is what
compilers write for code that can move. -/
def readLetters (b : ByteArray) (p : Nat) : Result Letters := do
  let version := bytes b (p+8)
  require (version == 1 || version == 3) "unsupported frame header version"
  let text := View.text b (p+9)
  let q := p+10+text.length
  -- The decoder of the instructions has these factors built in.
  require (bytes b q == 1 && bytes b (q+1) == 0x78 && bytes b (q+2) == 16) "unsupported frame header"
  match text with
  | [] => throw "unsupported frame address encoding"
  | z::rest =>
    require (z == 0x7a) "unsupported frame header"
    let (n,start) := Frames.leb b (q+3)
    let mut out : Letters := {rules := start+n-p, sized := true}
    let mut at_ := start
    let mut code := 0
    for c in rest do
      match Char.ofNat c with
      | 'R' => code := bytes b at_; at_ := at_+1
      | 'L' =>
        require (bytes b at_ == 0x1b || bytes b at_ == 0xff) "unsupported encoding of exception tables"
        out := {out with table := bytes b at_ == 0x1b}
        at_ := at_+1
      | 'P' =>
        require (bytes b at_ == 0x9b) "unsupported encoding of a personality routine"
        out := {out with routine := some (at_+1-p)}
        at_ := at_+5
      | 'S' | 'B' => pure ()
      | _ => throw "unsupported frame header"
    require (code == 0x1b) "unsupported frame address encoding"
    return out

/-- Read a record and its header. A record can leave its pointer to an exception table empty. -/
def recipe (c : Contribution) (r header : Frames.Record) : Result (Recipe c) := do
  let l ← readLetters c.data header.start
  let (n,q) := if l.sized then Frames.leb c.data (r.start+16) else (0,r.start+16)
  require (!l.table || n ≥ 4) "frame record without the exception data that its header announces"
  let first := q+n-r.start
  let lsda := if l.table && r.relocs.any (·.offset == q) then some (q-r.start) else none
  let some ops := Cfa.decode (Relr.Store.read (bytes c.data) (r.start+first) (r.size-first)) | throw "unsupported frame instruction"
  let some opening := Cfa.decode (Relr.Store.read (bytes c.data) (header.start+l.rules) (header.size-l.rules))
    | throw "unsupported frame instruction"
  let inside ← CoreLink.need _ "truncated frame record"
  let sizes ← CoreLink.need _ "invalid frame record size"
  let back ← CoreLink.need _ "invalid frame header pointer"
  let spanned ← CoreLink.need _ "empty frame record"
  let bounds ← CoreLink.need _ "invalid frame record"
  let pointers ← CoreLink.need _ "invalid frame pointer"
  let program ← CoreLink.need _ "unsupported frame instruction"
  let runs ← CoreLink.need _ "invalid frame instructions"
  let opens ← CoreLink.need _ "unsupported frame instruction"
  return ⟨r.start,r.size,header.start,header.size,first,l.rules,number c.data (r.start+12) 4,lsda,l.routine,ops,opening,
    inside.down,sizes.down,back.down,spanned.down,bounds.down,pointers.down,program.down,runs.down,opens.down⟩

variable {x : Image} (m : Atoms x)

/-- An exception table that the C++ or Rust decoder understands. Each entry of `types` has the
index of a type, the word that leads to it and the symbol that the word names. -/
structure Known (at_ : InputPlace) (span : Nat) where
  language : Language
  payload : List Nat
  types : List (Nat × InputPlace × Key)
  table : LinkReference.Dynamic.Exceptions.Table
  copied : at_.2+payload.length ≤ x.plan.atoms[at_.1]!.data.data.size ∧
    Relr.Store.read (bytes x.plan.atoms[at_.1]!.data.data) at_.2 payload.length = payload
  typed : ∀ t ∈ types, 0 < t.1 ∧ 4*t.1 ≤ payload.length ∧
    m.points (at_.1,at_.2+(payload.length-4*t.1)) = some t.2.1 ∧ x.refers t.2.1 = some (t.2.2,0)
  valid : LinkReference.Dynamic.RuntimeCompare.Unwind.Source.Valid ⟨language,0,0,⟨⟨⟨0,span⟩,0⟩,0,payload,[],types.map fun t => ⟨t.1,0,letters (x.plan.label t.2.2)⟩⟩⟩ table

variable {m} in
/-- The table in the form that the search for a handler reads. It has no addresses, so those
fields are zero. -/
def Known.source {at_ span} (k : Known m at_ span) : Lsda :=
  ⟨k.language,0,0,⟨⟨⟨0,span⟩,0⟩,0,k.payload,[],k.types.map fun t => ⟨t.1,0,letters (x.plan.label t.2.2)⟩⟩⟩

/-- The languages whose personality routines have a model here. -/
def language (routine : String) : Option Language :=
  if routine == "__gxx_personality_v0" then some .cxx
  -- Rust mangles the name, except in older versions.
  else if routine.endsWith "rust_eh_personality" then some .staticRust else none

def known (at_ : InputPlace) (span : Nat) (routine : Key) : Result (Known m at_ span) := do
  let some lang := language (x.plan.label routine) | throw "unknown personality routine"
  let c := x.plan.atoms[at_.1]!.data
  let (payload,_) ← lsda lang c.data at_.2 c.data.size span
  let n := payload.length
  let count := (n+3)/4
  -- Entries count down from the end of the table. A catch-all has no relocation.
  let types := if lang.rustStd then [] else (List.range' 1 count).filterMap fun i => do
    guard (4*i ≤ n)
    let slot ← m.points (at_.1,at_.2+(n-4*i))
    let (k,_) ← x.refers slot
    return (i,slot,k)
  let source : Lsda := ⟨lang,0,0,⟨⟨⟨0,span⟩,0⟩,0,payload,[],types.map fun t => ⟨t.1,0,letters (x.plan.label t.2.2)⟩⟩⟩
  let some table := source.table | throw "unsupported exception table"
  let copied ← CoreLink.need _ "truncated exception table"
  let typed ← CoreLink.need _ "invalid type in an exception table"
  let valid ← CoreLink.need _ "unsupported exception table"
  return ⟨lang,payload,types,table,copied.down,typed.down,valid.down⟩

/-- The word that leads to a personality routine. -/
structure Routine (i : Nat) (r : Recipe x.plan.atoms[i]!.data) where
  field : Nat
  slot : InputPlace
  key : Key
  listed : r.routine = some field ∧ m.points (i,r.cie+field) = some slot ∧ x.refers slot = some (key,0)

/-- The exception table of a frame. If this is an error, the table has a form without a model. -/
structure Handler (i : Nat) (r : Recipe x.plan.atoms[i]!.data) where
  field : Nat
  table : InputPlace
  listed : r.lsda = some field ∧ m.points (i,r.start+field) = some table
  known : Result (Known m table r.span)

/-- A frame description of the plan and the function that it describes. -/
structure Described where
  atom : Nat
  recipe : Recipe x.plan.atoms[atom]!.data
  code : InputPlace
  names : m.points (atom,recipe.start+8) = some code
  routine : Option (Routine m atom recipe)
  handler : Option (Handler m atom recipe)
  /-- No pointer of the record is left out. -/
  all : routine.isSome = recipe.routine.isSome ∧ handler.isSome = recipe.lsda.isSome

private def routine (i : Nat) (r : Recipe x.plan.atoms[i]!.data) : Result (Option (Routine m i r)) := do
  let some field := r.routine | return none
  let some slot := m.points (i,r.cie+field) | throw "unsupported pointer to a personality routine"
  let some (key,_) := x.refers slot | throw "unsupported pointer to a personality routine"
  let listed ← CoreLink.need _ "unsupported pointer to a personality routine"
  return some ⟨field,slot,key,listed.down⟩

private def handler (i : Nat) (r : Recipe x.plan.atoms[i]!.data) (owner : Option (Routine m i r)) : Result (Option (Handler m i r)) := do
  let some field := r.lsda | return none
  let some table := m.points (i,r.start+field) | throw "unsupported pointer to an exception table"
  let listed ← CoreLink.need _ "unsupported pointer to an exception table"
  let known : Result (Known m table r.span) := match owner with
    | some o => known m table r.span o.key
    | none => .error "an exception table without a personality routine"
  return some ⟨field,table,listed.down,known⟩

/-- All frame descriptions of the plan, except those of empty functions. -/
def described : Result (List (Described m)) := do
  let mut out := []
  for i in [:x.plan.atoms.size] do
    let a := x.plan.atoms[i]!
    if !Frames.named a.data then continue
    let mut headers : Std.HashMap Nat Frames.Record := {}
    for r in ← Frames.records a.data do
      let some start := r.cie | do
        headers := headers.insert r.start r
        continue
      if number a.data.data (r.start+12) 4 == 0 then continue
      let some header := headers[start]? | throw "missing CIE"
      match h : m.points (i,r.start+8) with
      | none => throw s!"unsupported frame without a function in {x.plan.link.source.files[a.file]!.path}"
      | some code =>
        let q ← recipe x.plan.atoms[i]!.data r header
        if same : q.start = r.start then
          let owner ← routine m i q
          let handler ← handler m i q owner
          let all ← CoreLink.need _ "unsupported pointer in a frame"
          out := ⟨i,q,code,same ▸ h,owner,handler,all.down⟩ :: out
        else throw "invalid frame record"
  return out.reverse

end SystemLink.Unwinding
