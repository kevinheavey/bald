import WasmLinkCustoms

/-! What `-r` promises. It joins object files into one that means the same
to a later link. `Moves` says where each part went, and `Combined` that every
part of the inputs is there: the same bytes outside fields, and the same relocations, whose
targets are what the input's symbols mean. -/
namespace WasmLink.Meaning
open CoreLink

deriving instance DecidableEq for Symbol, WasmLink.Segment, Comdat

/-- Where the parts of the input files are in the combined file. -/
structure Moves where
  /-- The index of each function, segment, global, table and tag. -/
  place : Std.HashMap Thing Nat := {}
  /-- For a file and a custom section of it, the combined section and where the part starts. -/
  customs : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
  symbols : Std.HashMap Row Nat := {}
  /-- For each combined symbol, the input symbol that it got its flags from. -/
  origins : Array Row := #[]
  deriving Inhabited

/-! ## Symbols -/

/-- What becomes of an input symbol. -/
inductive Sense where
  /-- It means the definition of this symbol. -/
  | own (r : Row)
  /-- No input defines it, so a later link has to. -/
  | missing
  /-- A function that is called with another type than its own, which traps. -/
  | trap (type : FuncType)
  /-- It is in a discarded group. -/
  | gone
  deriving DecidableEq, Repr

/-- The type of a call through a function symbol that does not agree with
the type of the definition `c`. A file that only takes an address
need not know the type. -/
def Link.clash (l : Link) (r c : Row) : Option FuncType :=
  if l.declared r.1 r.2 != l.declared c.1 c.2 && l.calls r.1 r.2 then l.declared r.1 r.2 else none

def Link.sense (l : Link) (r : Row) : Sense :=
  match l.symbol? r with
  | none => .gone
  | some s =>
    if Symbol.isLocal s then if l.defines r then .own r else .gone
    else match l.chosen[s.name]? with
      | none => if s.definition = .undefined then .missing else .gone
      | some c =>
        if (l.symbol? c).map (·.kind) ≠ some s.kind then .gone
        else if s.kind = .func then match l.clash r c with
          | some t => .trap t
          | none => .own c
        else .own c

/-- A definition of file `f` in the numbers of the combined file. -/
def Moves.definition (mv : Moves) (f : Nat) (k : SymbolKind) : Definition → Option Definition
  | .index n => match k with
    | .func => mv.place[Thing.func f n]?.map .index
    | .global => mv.place[Thing.global f n]?.map .index
    | .table => mv.place[Thing.table f n]?.map .index
    | .tag => mv.place[Thing.tag f n]?.map .index
    | _ => none
  | .data s offset size => mv.place[Thing.data f s 0]?.map (.data · offset size)
  | .absolute a size => some (.absolute a size)
  | .custom c => mv.customs[(f, c)]?.map (.custom ·.1)
  | .undefined => none

def ObjectFile.import? (o : ObjectFile) (s : Symbol) : Option Import := s.import_.bind (o.module.imports[·]?)

/-- Import `y` of the combined file asks for what `x` does. The table of
functions may need another size. -/
def Link.SameImport (l : Link) (file o : ObjectFile) (r : Row) (s : Symbol) : Option Import → Option Import → Prop
  | none, none => True
  | some x, some y => y.module = x.module ∧ y.name = x.name ∧
      (shape? o.module y.item == shape? file.module x.item && (shape? file.module x.item).isSome ||
        s.kind == .func && !l.calls r.1 r.2 || s.kind == .table && s.name == tableName) = true
  | _, _ => False

instance : Decidable (Link.SameImport l file o r s x y) := by
  unfold Link.SameImport; split <;> infer_instance

/-- Symbol `j` of the combined file means what symbol `r` of an input does. -/
def Link.Stands (l : Link) (o : ObjectFile) (mv : Moves) (r : Row) (j : Nat) : Prop :=
  match l.sense r with
  | .own c => ∃ d e, l.symbol? c = some d ∧ mv.definition c.1 d.kind d.definition = some e ∧
      o.symbols[j]? = some {d with definition := e}
  | .missing => ∃ file s e q d, l.files[r.1]? = some file ∧ l.symbol? r = some s ∧ o.symbols[j]? = some e ∧
      e.kind = s.kind ∧ e.name = s.name ∧ e.definition = .undefined ∧
      l.SameImport file o r s (ObjectFile.import? file s) (ObjectFile.import? o e) ∧
      -- It is weak only if every input is content without it.
      (Symbol.weak e = true → Symbol.weak s = true) ∧
      mv.symbols[q]? = some j ∧ l.symbol? q = some d ∧ e.flags = d.flags
  | .trap t => ∃ s n, o.symbols[j]? = some s ∧ s.kind = .func ∧ Symbol.isLocal s = true ∧
      s.definition = .index n ∧ Traps o.module n t
  | .gone => False

/-- Whether an input symbol needs a counterpart. -/
def Link.needs (l : Link) (mv : Moves) (r : Row) (s : Symbol) : Bool :=
  match s.definition with
  | .custom c => mv.customs.contains (r.1, c)
  | _ => l.sense r ≠ .gone

/-! ## Contents -/

/-- How far a relocation's target moved within its section. -/
def Link.shift (l : Link) (mv : Moves) (r : Row) : Nat :=
  match l.symbol? r with
  | some {definition := .custom c, ..} => (mv.customs[(r.1, c)]?.map (·.2)).getD 0
  | _ => 0

/-- Relocation `gx` does for the combined file what `fx` does for file `f`,
whose part of the section starts at `start`. -/
def Link.Renamed (l : Link) (o : ObjectFile) (mv : Moves) (f start : Nat) (fx gx : Fixup) : Prop :=
  gx.offset = fx.offset+start ∧ gx.kind = fx.kind ∧
  match fx.target, gx.target with
  | .type n, .type m => gx.addend = fx.addend ∧ (typeAt o.module m).isSome = true ∧
      typeAt o.module m = (l.files[f]?).bind fun file => typeAt file.module n
  | .symbol i, .symbol j => mv.symbols[(f, i)]? = some j ∧ gx.addend = fx.addend+l.shift mv (f, i)
  | _, _ => False

instance : Decidable (Link.Renamed l o mv f start fx gx) := by
  unfold Link.Renamed; split <;> infer_instance

/-- Whether a relocation of file `f` has a target in the combined file. -/
def Moves.keeps (mv : Moves) (f : Nat) (fx : Fixup) : Bool :=
  match fx.target with
  | .type _ => true
  | .symbol i => mv.symbols.contains (f, i)

def fieldOf (b : ByteArray) (fx : Fixup) : List UInt8 :=
  (b.extract fx.offset (fx.offset+((rule fx.kind).map (·.field.width)).getD 0)).toList

/-- The field can be read, so that a later link can fill it in. In a custom
section, one that names something discarded is filled in for good. -/
def Link.Open (l : Link) (mv : Moves) (f : Nat) (section_ : Option String) (output : ByteArray) (fx : Fixup) : Prop :=
  if mv.keeps f fx then ((rule fx.kind).any fun r => (r.field.read (fieldOf output fx)).isSome) = true
  else match section_, fx.target with
    | some name, .symbol i => ({kind := fx.kind, target := (l.symbol? (f, i)).map (·.kind), addend := fx.addend
                                found := .dropped, custom := some name} : Request).check (fieldOf output fx) = true
    | _, _ => False

instance : Decidable (Link.Open l mv f name output fx) := by
  unfold Link.Open; split
  · infer_instance
  · split <;> infer_instance

/-- `output` and its relocations are `input` and its, in file `f`. -/
def Link.Carried (l : Link) (o : ObjectFile) (mv : Moves) (f start : Nat) (section_ : Option String)
    (input : ByteArray) (fixups : List Fixup) (output : ByteArray) (outs : List Fixup) : Prop :=
  let kept := fixups.filter (mv.keeps f)
  output.size = input.size ∧ Patch.wipe output (Meaning.spans fixups) = Patch.wipe input (Meaning.spans fixups) ∧
  kept.length = outs.length ∧ (∀ p ∈ kept.zip outs, l.Renamed o mv f start p.1 p.2) ∧
  ∀ fx ∈ fixups, l.Open mv f section_ output fx

instance : Decidable (Link.Carried l o mv f start name input fixups output outs) := by
  unfold Link.Carried; infer_instance

/-- The combined file has thing `t` at number `n`. -/
def Link.Moved (l : Link) (o : ObjectFile) (mv : Moves) (n : Nat) : Thing → Prop
  | .func f i => ∃ file g fixups type h outs, l.files[f]? = some file ∧
      defined? file.module isFunc file.module.functions i = some g ∧
      defined? file.module isFunc file.code i = some fixups ∧ typeAt file.module g.type = some type ∧
      defined? o.module isFunc o.module.functions n = some h ∧
      defined? o.module isFunc o.code n = some outs ∧ typeAt o.module h.type = some type ∧
      l.Carried o mv f 0 none g.body fixups.toList h.body outs.toList
  | .data f s start => start = 0 ∧ ∃ info bytes fixups d outs, l.segment? f s = some (info, bytes, fixups) ∧
      o.segments[n]? = some info ∧ o.module.data[n]? = some d ∧ o.data[n]? = some outs ∧
      l.Carried o mv f 0 none bytes fixups d.bytes outs.toList
  | .global f i => ∃ file g h, l.files[f]? = some file ∧
      defined? file.module isGlobal file.module.globals i = some g ∧
      defined? o.module isGlobal o.module.globals n = some h ∧ h.type = g.type ∧ h.init = g.init ∧
      (constant? g.init).isSome = true
  | .table f i => ∃ file t, l.files[f]? = some file ∧
      defined? file.module isTable file.module.tables i = some t ∧
      defined? o.module isTable o.module.tables n = some t
  | .tag f i => ∃ file t u type, l.files[f]? = some file ∧
      defined? file.module isTag file.module.tags i = some t ∧ typeAt file.module t = some type ∧
      defined? o.module isTag o.module.tags n = some u ∧ typeAt o.module u = some type
  | _ => False

/-- The kinds of thing that must not share a number. -/
def Thing.shelf : Thing → Nat
  | .func .. => 0
  | .data .. => 1
  | .global .. => 2
  | .table .. => 3
  | .tag .. => 4
  | _ => 5

/-! ## Custom sections -/

/-- The input sections to join. Those in a COMDAT group stay on their own, so that
a later link can still discard them. -/
def Link.bundles (l : Link) (strip : Strip) : Array Join :=
  let grouped (x : Part) := (l.files[x.file]?).any fun o => o.comdats.any (·.parts.contains (.custom x.custom))
  let size (x : Part) := ((l.custom? x.file x.custom).map (·.1.data.size)).getD 0
  (l.joins strip).flatMap fun j =>
    let alone := (j.parts.filter grouped).map fun x => ⟨j.name, #[{x with start := 0}]⟩
    let rest := (j.parts.filter (!grouped ·)).foldl (fun (out, at_) x => (out.push {x with start := partStart j.name at_}, partStart j.name at_+size x)) (#[], 0)
    if rest.1.isEmpty then alone else #[⟨j.name, rest.1⟩] ++ alone

/-- Part `x` of the combined section `k`, whose relocations are `outs`. -/
def Link.HasPart (l : Link) (o : ObjectFile) (mv : Moves) (k : Nat) (c : Custom) (x : Part) (outs : List Fixup) : Prop :=
  mv.customs[(x.file, x.custom)]? = some (k, x.start) ∧
  ∃ d fixups, l.custom? x.file x.custom = some (d, fixups) ∧
    l.Carried o mv x.file x.start (some c.name) d.data fixups (c.data.extract x.start (x.start+d.data.size)) outs

/-- The parts, one after the other, have all of the relocations. -/
inductive Link.HasParts (l : Link) (o : ObjectFile) (mv : Moves) (k : Nat) (c : Custom) : List Part → List Fixup → Prop where
  | nil : HasParts l o mv k c [] []
  | cons : l.HasPart o mv k c x outs → HasParts l o mv k c xs rest → HasParts l o mv k c (x :: xs) (outs ++ rest)

def Link.HasJoin (l : Link) (o : ObjectFile) (mv : Moves) (k : Nat) (j : Join) : Prop :=
  ∃ c outs, o.module.customs[k]? = some c ∧ o.custom[k]? = some outs ∧ c.name = j.name ∧
    l.HasParts o mv k c j.parts.toList outs.toList

/-! ## The rest -/

/-- The constructors, without the local ones of discarded groups. -/
def Link.movedInits (l : Link) (mv : Moves) : List (Nat × Nat) :=
  l.listed.flatMap fun f => ((l.files[f]?.map (·.inits)).getD []).filterMap fun (priority, s) =>
    if l.lists (f, s) then mv.symbols[(f, s)]?.map (priority, ·) else none

/-- Each group from the file that keeps it. Its custom sections may be stripped. -/
def Link.movedComdats (l : Link) (mv : Moves) : List Comdat :=
  l.listed.flatMap fun f => ((l.files[f]?.map (·.comdats)).getD []).filterMap fun c =>
    if l.groups[c.name]? ≠ some f then none else some {c with parts := c.parts.filterMap fun
      | .func i => mv.place[Thing.func f i]?.map .func
      | .data i => mv.place[Thing.data f i 0]?.map .data
      | .custom i => mv.customs[(f, i)]?.map (.custom ·.1)}

/-- The names that `export_name` attributes give to functions. -/
def Link.movedExports (l : Link) (mv : Moves) : List Export :=
  l.listed.flatMap fun f => ((l.files[f]?.map (·.module.exports.toList)).getD []).filterMap fun e =>
    if e.space = .func ∧ l.keeps f (.func e.index) then mv.place[Thing.func f e.index]?.map fun n => {e with index := n}
    else none

/-- The combined file `o` is all of the input files. -/
structure Combined (l : Link) (strip : Strip) (o : ObjectFile) (mv : Moves) : Prop where
  chosen : Chosen l
  placed : ∀ t n, mv.place[t]? = some n → l.Moved o mv n t
  /-- Nothing is lost, other than what is in a discarded group. -/
  whole : ∀ t ∈ l.everything, t ∈ mv.place
  distinct : ∀ (t u : Thing) (n : Nat), mv.place[t]? = some n → mv.place[u]? = some n → t.shelf = u.shelf → t = u
  symbols : ∀ r j, mv.symbols[r]? = some j → l.Stands o mv r j
  named : ∀ r ∈ l.rows, ∀ s, l.symbol? r = some s → l.needs mv r s = true → r ∈ mv.symbols
  customs : ∀ x ∈ (l.bundles strip).toList.zipIdx, l.HasJoin o mv x.2 x.1
  inits : o.inits = l.movedInits mv
  comdats : o.comdats = l.movedComdats mv
  exports : o.module.exports.toList = l.movedExports mv
  /-- Older code calls through table 0 without a relocation. -/
  table : ∀ file ∈ l.files, (importsOf file.module isTable).size ≠ 0 → file.symbols.all (·.kind != .table) = true →
    ((importsOf o.module isTable)[0]?).any (·.name == tableName) = true

/-! ## The check -/

local macro "Proof" p:term:max : term => `(Result (PLift $p))

/-- A value that must exist, with the reason why it is the right one. -/
def get? (o : Option α) (reason : String) : Result {a : α // o = some a} :=
  match o with
  | some a => .ok ⟨a, rfl⟩
  | none => .error reason

/-- Check every member of a list, keeping the proofs. -/
def proveAll {p : α → Prop} (check : (a : α) → Proof (p a)) : (l : List α) → Proof (∀ a ∈ l, p a)
  | [] => .ok ⟨fun _ h => nomatch h⟩
  | a :: l => do
    let ⟨h⟩ ← check a
    let ⟨t⟩ ← proveAll check l
    return ⟨by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨h, t⟩⟩

def Link.proveMoved (l : Link) (o : ObjectFile) (mv : Moves) (n : Nat) : (t : Thing) → Proof (l.Moved o mv n t)
  | .func f i => do
    let ⟨file, h1⟩ ← get? l.files[f]? "no such file"
    let ⟨g, h2⟩ ← get? (defined? file.module isFunc file.module.functions i) "no such function"
    let ⟨fixups, h3⟩ ← get? (defined? file.module isFunc file.code i) "no such function"
    let ⟨type, h4⟩ ← get? (typeAt file.module g.type) "unsupported type"
    let ⟨h, h5⟩ ← get? (defined? o.module isFunc o.module.functions n) "function is missing"
    let ⟨outs, h6⟩ ← get? (defined? o.module isFunc o.code n) "function is missing"
    let ⟨h7⟩ ← CoreLink.need (typeAt o.module h.type = some type) "function has another type"
    let ⟨h8⟩ ← CoreLink.need (l.Carried o mv f 0 none g.body fixups.toList h.body outs.toList) "function differs"
    return ⟨file, g, fixups, type, h, outs, h1, h2, h3, h4, h5, h6, h7, h8⟩
  | .data f s start => do
    let ⟨h0⟩ ← CoreLink.need (start = 0) "part of a segment"
    let ⟨(info, bytes, fixups), h1⟩ ← get? (l.segment? f s) "no such segment"
    let ⟨h2⟩ ← CoreLink.need (o.segments[n]? = some info) "segment has other properties"
    let ⟨d, h3⟩ ← get? o.module.data[n]? "segment is missing"
    let ⟨outs, h4⟩ ← get? o.data[n]? "segment is missing"
    let ⟨h5⟩ ← CoreLink.need (l.Carried o mv f 0 none bytes fixups d.bytes outs.toList) "segment differs"
    return ⟨h0, info, bytes, fixups, d, outs, h1, h2, h3, h4, h5⟩
  | .global f i => do
    let ⟨file, h1⟩ ← get? l.files[f]? "no such file"
    let ⟨g, h2⟩ ← get? (defined? file.module isGlobal file.module.globals i) "no such global"
    let ⟨h, h3⟩ ← get? (defined? o.module isGlobal o.module.globals n) "global is missing"
    let ⟨h4⟩ ← CoreLink.need (h.type = g.type ∧ h.init = g.init ∧ (constant? g.init).isSome = true) "global differs"
    return ⟨file, g, h, h1, h2, h3, h4⟩
  | .table f i => do
    let ⟨file, h1⟩ ← get? l.files[f]? "no such file"
    let ⟨t, h2⟩ ← get? (defined? file.module isTable file.module.tables i) "no such table"
    let ⟨h3⟩ ← CoreLink.need (defined? o.module isTable o.module.tables n = some t) "table differs"
    return ⟨file, t, h1, h2, h3⟩
  | .tag f i => do
    let ⟨file, h1⟩ ← get? l.files[f]? "no such file"
    let ⟨t, h2⟩ ← get? (defined? file.module isTag file.module.tags i) "no such tag"
    let ⟨type, h3⟩ ← get? (typeAt file.module t) "unsupported type"
    let ⟨u, h4⟩ ← get? (defined? o.module isTag o.module.tags n) "tag is missing"
    let ⟨h5⟩ ← CoreLink.need (typeAt o.module u = some type) "tag differs"
    return ⟨file, t, u, type, h1, h2, h3, h4, h5⟩
  | _ => .error "unexpected number"

def Link.proveStands (l : Link) (o : ObjectFile) (mv : Moves) (r : Row) (j : Nat) : Proof (l.Stands o mv r j) :=
  match h : l.sense r with
  | .own c => do
    let ⟨d, h1⟩ ← get? (l.symbol? c) "no such symbol"
    let ⟨e, h2⟩ ← get? (mv.definition c.1 d.kind d.definition) s!"{d.name} is not in the output"
    let ⟨h3⟩ ← CoreLink.need (o.symbols[j]? = some {d with definition := e}) s!"symbol {d.name} differs"
    return ⟨by simp only [Link.Stands, h]; exact ⟨d, e, h1, h2, h3⟩⟩
  | .missing => do
    let ⟨file, h1⟩ ← get? l.files[r.1]? "no such file"
    let ⟨s, h2⟩ ← get? (l.symbol? r) "no such symbol"
    let ⟨e, h3⟩ ← get? o.symbols[j]? s!"symbol {s.name} is missing"
    let ⟨h4⟩ ← CoreLink.need (e.kind = s.kind ∧ e.name = s.name ∧ e.definition = .undefined) s!"symbol {s.name} differs"
    let ⟨h5⟩ ← CoreLink.need (l.SameImport file o r s (ObjectFile.import? file s) (ObjectFile.import? o e))
      s!"{file.path}: undefined symbol {s.name} has another type or import in another file"
    let ⟨h6⟩ ← CoreLink.need (Symbol.weak e = true → Symbol.weak s = true) s!"{s.name} became weak"
    let ⟨q, _⟩ ← get? mv.origins[j]? "symbol without an origin"
    let ⟨h7⟩ ← CoreLink.need (mv.symbols[q]? = some j) "wrong origin"
    let ⟨d, h8⟩ ← get? (l.symbol? q) "no such symbol"
    let ⟨h9⟩ ← CoreLink.need (e.flags = d.flags) s!"{s.name} has other flags"
    return ⟨by
      simp only [Link.Stands, h]
      exact ⟨file, s, e, q, d, h1, h2, h3, h4.1, h4.2.1, h4.2.2, h5, h6, h7, h8, h9⟩⟩
  | .trap t => do
    let ⟨s, h1⟩ ← get? o.symbols[j]? "symbol is missing"
    let ⟨h2⟩ ← CoreLink.need (s.kind = .func ∧ Symbol.isLocal s = true) "wrong symbol for a call with the wrong type"
    match h3 : s.definition, h4 : checkTrap o.module (match s.definition with | .index n => n | _ => 0) t with
    | .index n, .ok _ => return ⟨by
        simp only [h3] at h4
        simp only [Link.Stands, h]
        exact ⟨s, n, h1, h2.1, h2.2, h3, checkTrap_sound h4⟩⟩
    | _, _ => throw "a call with the wrong type does not trap"
  | .gone => .error "a discarded symbol has a counterpart"

def Link.proveParts (l : Link) (o : ObjectFile) (mv : Moves) (k : Nat) (c : Custom) :
    (parts : List Part) → (outs : List Fixup) → Proof (l.HasParts o mv k c parts outs)
  | [], [] => .ok ⟨.nil⟩
  | [], _ :: _ => .error "too many relocations"
  | x :: xs, outs => do
    let ⟨h1⟩ ← CoreLink.need (mv.customs[(x.file, x.custom)]? = some (k, x.start)) "wrong place"
    let ⟨(d, fixups), h2⟩ ← get? (l.custom? x.file x.custom) "no such section"
    let n := (fixups.filter (mv.keeps x.file)).length
    let ⟨h3⟩ ← CoreLink.need (l.Carried o mv x.file x.start (some c.name) d.data fixups
      (c.data.extract x.start (x.start+d.data.size)) (outs.take n)) "section differs"
    let ⟨h4⟩ ← l.proveParts o mv k c xs (outs.drop n)
    return ⟨by
      rw [← List.take_append_drop n outs]
      exact .cons ⟨h1, d, fixups, h2, h3⟩ h4⟩

def Link.proveJoin (l : Link) (o : ObjectFile) (mv : Moves) (k : Nat) (j : Join) : Proof (l.HasJoin o mv k j) := label j.name do
  let ⟨c, h1⟩ ← get? o.module.customs[k]? "missing section"
  let ⟨outs, h2⟩ ← get? o.custom[k]? "missing section"
  let ⟨h3⟩ ← CoreLink.need (c.name = j.name) "another section"
  let ⟨h4⟩ ← l.proveParts o mv k c j.parts.toList outs.toList
  return ⟨c, outs, h1, h2, h3, h4⟩

def Moves.proveDistinct (mv : Moves) :
    Proof (∀ (t u : Thing) (n : Nat), mv.place[t]? = some n → mv.place[u]? = some n → t.shelf = u.shelf → t = u) := do
  let inverse : Std.HashMap (Nat × Nat) Thing := mv.place.fold (fun m t n => m.insert (t.shelf, n) t) {}
  let ⟨h⟩ ← needAll mv.place.toList (fun x => inverse[(x.1.shelf, x.2)]? = some x.1) fun x => s!"{repr x.1} shares a number"
  return ⟨fun t u n ht hu same => by
    have h1 := h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ht)
    have h2 := h _ (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hu)
    simp only [same] at h1
    simp only [h1] at h2
    exact Option.some.inj h2⟩

/-- Check a combined file against the inputs. -/
def Link.prove (l : Link) (strip : Strip) (o : ObjectFile) (mv : Moves) : Proof (Combined l strip o mv) := do
  let ⟨chosen⟩ ← CoreLink.need (l.chosenOk = true) "wrong choice of definitions"
  let ⟨placed⟩ ← proveAll (p := fun x => l.Moved o mv x.2 x.1)
    (fun x => label s!"{repr x.1}" (l.proveMoved o mv x.2 x.1)) mv.place.toList
  let ⟨whole⟩ ← needAll l.everything (· ∈ mv.place) fun t => s!"{repr t} is lost"
  let ⟨distinct⟩ ← mv.proveDistinct
  let ⟨symbols⟩ ← proveAll (p := fun x => l.Stands o mv x.1 x.2) (fun x => l.proveStands o mv x.1 x.2) mv.symbols.toList
  let ⟨named⟩ ← needAll l.rows (fun r => (l.symbol? r).all (fun s => !l.needs mv r s || mv.symbols.contains r) = true)
    fun r => s!"symbol {((l.symbol? r).map (·.name)).getD ""} is lost"
  let ⟨customs⟩ ← proveAll (p := fun x => l.HasJoin o mv x.2 x.1) (fun x => l.proveJoin o mv x.2 x.1) (l.bundles strip).toList.zipIdx
  let ⟨inits⟩ ← CoreLink.need (o.inits = l.movedInits mv) "wrong constructors"
  let ⟨comdats⟩ ← CoreLink.need (o.comdats = l.movedComdats mv) "wrong COMDAT groups"
  let ⟨exports⟩ ← CoreLink.need (o.module.exports.toList = l.movedExports mv) "wrong exports"
  let ⟨table⟩ ← needAll l.files.toList (fun file => (importsOf file.module isTable).size ≠ 0 →
      file.symbols.all (·.kind != .table) = true →
      ((importsOf o.module isTable)[0]?).any (·.name == tableName) = true)
    fun file => s!"{file.path} needs function addresses in table 0"
  return ⟨{
    chosen := Link.chosen_sound chosen
    placed := fun t n h => placed (t, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    whole, distinct
    symbols := fun r j h => symbols (r, j) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h)
    named := fun r mem s h f => by simpa [h, f] using named r mem
    customs, inits, comdats, exports
    table := fun file mem => table file (Array.mem_toList_iff.mpr mem) }⟩

end WasmLink.Meaning
