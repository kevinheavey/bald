import SystemLinkCompareDebugPlace

/-! Compare the debug sections of a finished file with those of the inputs. Each
section of the file is the inputs' sections in order. Merged strings can have any
order. Every other byte is an input byte or belongs to a relocated field, which
must hold the place of its target. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- Values that tell a debugger to skip something that is not in the program.
Zero would end some lists, so linkers use other values there. -/
def tombstones (width : Nat) : List Nat := [0,1,2^(8*width)-1,2^(8*width)-2]

/-- What a field has to hold. -/
inductive Aim where
  /-- An address, offset or number. -/
  | value (n : Nat)
  /-- The position of this string in a merged table. -/
  | string (table : ByteArray) (s : Name)
  /-- Nothing that is in the file. -/
  | gone

def Aim.Is (t : Aim) (width v : Nat) : Prop :=
  match t with
  | .value n => v = n%2^64%2^(8*width) ∧ fits width n = true
  | .string table s => stringAt table v = some s
  | .gone => v ∈ tombstones width

/-- Count from a position in the file instead. -/
def Aim.less (t : Aim) (p : Nat) : Aim :=
  match t with
  | .value n => .value (n+2^64-p)
  | t => t

instance (t : Aim) (w v) : Decidable (t.Is w v) := by unfold Aim.Is; split <;> infer_instance

/-- A relocated field of a finished debug section. -/
structure Field (data : ByteArray) where
  pos : Nat
  width : Nat
  target : Aim
  inside : pos+width ≤ data.size
  holds : target.Is width (number data pos width)

/-- Two files have the same bytes from `p` up to `stop`. -/
def equal (a b : ByteArray) (p stop : Nat) : Bool := (List.range (stop-p)).all fun i => a.get! (p+i) == b.get! (p+i)

/-- They differ only in fields, which come in order and do not overlap. -/
def between (own data : ByteArray) : Nat → List (Field data) → Bool
  | p, [] => equal data own p data.size
  | p, f::fs => p ≤ f.pos && equal data own p f.pos && between own data (f.pos+f.width) fs

/-- A finished debug section, against the sections of the inputs in a row. Zeros
between two of them are part of `own`. -/
structure Joined where
  name : Name
  data : ByteArray
  own : ByteArray
  fields : List (Field data)
  same : data.size = own.size
  copied : between own data 0 fields = true

/-- A table of strings: those of the inputs and no others. -/
structure Pool where
  name : Name
  data : ByteArray
  count : Nat

structure Compared where
  joined : Array Joined := #[]
  pools : Array Pool := #[]

theorem equal_exact {a b : ByteArray} {p stop q : Nat} (ok : equal a b p stop = true) (low : p ≤ q) (high : q < stop) :
    a.get! q = b.get! q := by
  have at_ := List.all_eq_true.mp ok (q-p) (List.mem_range.mpr (by omega))
  rw [show p+(q-p) = q by omega] at at_
  exact eq_of_beq at_

theorem between_exact {own data : ByteArray} {fs : List (Field data)} {p q : Nat} (ok : between own data p fs = true)
    (low : p ≤ q) (inside : q < data.size) (outside : ∀ f ∈ fs, q < f.pos ∨ f.pos+f.width ≤ q) :
    data.get! q = own.get! q := by
  induction fs generalizing p with
  | nil => exact equal_exact ok low inside
  | cons f fs ih =>
    simp only [between,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases outside f (.head _) with h | h
    · exact equal_exact ok.1.2 low h
    · exact ih ok.2 h fun g mem => outside g (.tail _ mem)

/-- Every byte outside the fields is the input's. -/
theorem Joined.byte_exact (j : Joined) {q : Nat} (inside : q < j.data.size)
    (outside : ∀ f ∈ j.fields, q < f.pos ∨ f.pos+f.width ≤ q) : j.data.get! q = j.own.get! q :=
  between_exact j.copied (Nat.zero_le _) inside outside

/-! ## Reading the finished sections -/

/-- All sections with debug information, comments and tool notes, expanded. -/
def File.carried (f : File) : Check (List LinkEdit.Section) :=
  (f.rows.toList.filter fun r => !r.allocated && (r.kind == 1 || r.kind == 7) && r.name != ascii ".gnu_debuglink").mapM fun r => do
    let s : LinkEdit.Section := ⟨r.name,r.kind,r.flags,r.align,r.stride,r.size,f.data r,none,#[],none⟩
    (expand s).mapError fun e =>
      if e.startsWith "unsupported zstd " then .unsupported s!"{text r.name}: {e}"
      else .wrong "debug information" s!"{text r.name}: {e}"

private def merged (o : Output) : Bool := o.flags &&& 0x30 == 0x30

/-- The strings of a finished table. Linkers may put a string at the end of a
longer one, or repeat it, but not add or lose one. -/
def pool (name : Name) (inputs : Array Name) (data : ByteArray) : Check Pool := do
  let part := "debug information"
  let some out := strings data | wrong part s!"unterminated string in {text name}"
  let known := Std.HashSet.ofArray inputs
  let found := Std.HashSet.ofArray out
  if name != ascii ".comment" then
    for s in out do must (known.contains s) part s!"{text name} has a string of no input: {text s}"
  let mut missing := inputs.filter (!found.contains ·)
  if !missing.isEmpty then
    let mut ends : Std.HashSet Name := {}
    let lengths := Std.HashSet.ofArray (missing.map ByteArray.size)
    for s in out do
      for n in lengths do if n ≤ s.size then ends := ends.insert (s.extract (s.size-n) s.size)
    missing := missing.filter (!ends.contains ·)
  if let some s := missing[0]? then wrong part s!"{text name} lacks a string of the inputs: {text s}"
  return ⟨name,data,out.size⟩

/-! ## Fields -/

/-- Where the debug sections of the inputs went. -/
structure Sheet (c : Context) where
  /-- The inputs in a row. -/
  own : Combined
  /-- The finished contents, in the order of `own.outputs`. -/
  data : Array ByteArray

def Sheet.make (c : Context) (strip : Bool) (sections : List LinkEdit.Section) : Check (Sheet c) := do
  let own := combine c.units strip
  let part := "debug information"
  let mut data := #[]
  for o in own.outputs do
    let [s] := sections.filter (·.name == o.name) | wrong part s!"missing or repeated {text o.name}"
    must (s.kind == o.kind && s.flags &&& 0x30 == o.flags && s.align % o.align == 0) part s!"{text o.name} has another type or alignment"
    data := data.push s.data
  for s in sections do
    if s.size == 0 || own.index.contains s.name then continue
    -- LLD keeps the messages that GNU ld prints and drops.
    if hasPrefix s.name ".gnu.warning." && c.units.any (·.object.sections.any fun t =>
        t.name == s.name && t.data == s.data) then continue
    if s.name == ascii ".gdb_index" then unsupported "an index for GDB"
    if s.name != ascii ".comment" then wrong part s!"{text s.name} comes from no input"
  return ⟨own,data⟩

/-- What a relocation can stand for. There are two answers for a dropped copy
of a group: GNU ld goes to the copy that stays, and LLD to none. -/
def Context.targets (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) (i : Nat) (u : Input) (r : Reloc) (act : Action) :
    Check (List Aim × Option (Key × Nat × Int)) := do
  let some s := u.object.symbols[r.sym]? | unsupported "bad debug relocation symbol"
  if let .size _ := act then return ([.value (s.size+r.addend)],none)
  let gone := ([.gone],none)
  let ownDebug := s.sect != 0 && s.sect < 0x100000000 && (u.object.sections[s.sect-1]?).any (!·.allocated)
  -- Names in the symbol table that no input section defines, such as common storage.
  let listed := fun (n : Name) => (c.rows.getD n #[]).toList.map fun t => Aim.value (t.value+r.addend)
  let found : Option (Nat × Symbol) := if s.isLocal || ownDebug then some (i,s) else c.owners[s.name]?
  let some (j,t) := found | return (listed s.name ++ [.gone],none)
  if t.sect == absolute then return ([.value (t.value+r.addend)],none)
  if t.sect == 0 then return gone
  if t.sect ≥ 0x100000000 then
    let rows := listed s.name
    if rows.isEmpty then
      if c.symbols.isEmpty then unsupported "common storage without a symbol table"
      return gone
    return (rows,none)
  let k := (j,t.sect-1)
  let some d := c.section? k | unsupported "bad debug relocation section"
  let (inside,after) := if t.kind == 3 then ((t.value+r.addend)%2^64,0) else (t.value,r.addend)
  let other := c.dead[k]?
  let keys := match other with | some (some k') => [k'] | some none => [] | none => [k]
  let rest := if other.isSome then [Aim.gone] else []
  if d.allocated then
    let tls := match act with | .dtprel .. => c.file.tlsBase | _ => 0
    if !solid d then
      if c.dead.contains k then return gone
      if d.flags &&& 0x10 == 0 then unsupported s!"debug information about {text d.name}"
      return ([],some (k,inside,after))
    match keys with
    | [k'] =>
      match at_[k']? with
      | some a => return (.value (a+inside+after+2^64-tls)::rest,none)
      | none => return if other.isSome then gone else ([.gone],some (k,0,0))
    | _ => return gone
  let here := keys.filterMap fun k' => do
    match ← sheet.own.spots[k']? with
    | .whole _ a => some (Aim.value (a+inside+after))
    | .strings out _ => do
      -- The string from the referenced byte on. An addend can only point into it.
      guard (after == 0)
      some (.string (← sheet.data[out]?) (← stringAt (← c.section? k').data inside))
  return (if here.isEmpty then [.gone] else here ++ rest,none)

/-- The width of a field, if the kind of relocation is one that x86-64 debug
information uses. -/
def plain (kind : Nat) : Check (Option (Nat × Action)) :=
  match action 62 kind with
  | some .skip => .ok none
  | some (.set n) => .ok (some (n,.set n))
  | some (.pcrel n) => .ok (some (n,.pcrel n))
  | some (.dtprel n b) => .ok (some (n,.dtprel n b))
  | some (.size n) => .ok (some (n,.size n))
  | _ => unsupported s!"debug relocation {kind}"

/-- The size of the merged constant at `first`: one entry, or a string with its end. -/
def constantSize (d : LinkEdit.Section) (first step : Nat) : Option Nat :=
  if d.flags &&& 0x20 == 0 then some step else
    let ends := fun i => (List.range step).all fun j => d.data.get! (first+i*step+j) == 0
    ((List.range ((d.size-first)/step)).find? ends).map fun i => step*(i+1)

/-- Whether the constant of the program at `a` is the input's. -/
def Context.constant (c : Context) (k : Key) (inside a : Nat) : Bool :=
  match c.section? k with
  | none => false
  | some d =>
    let step := max 1 d.stride
    let first := inside/step*step
    match constantSize d first step with
    | none => false
    | some size =>
      let found := (c.file.offset (a+first-inside) size 4).bind (part c.file.bytes · size)
      a+first ≥ inside && found.isSome && found.map (·.data) == (part d.data first size).map (·.data)

/-- Whether the program has the constant nowhere. -/
def Context.lacks (c : Context) (k : Key) (inside : Nat) : Bool := (do
  let d ← c.section? k
  let step := max 1 d.stride
  let first := inside/step*step
  let size ← constantSize d first step
  return !c.file.rows.any fun r => r.allocated && r.kind != 8 && r.flags &&& 5 == 0 && r.size ≥ size &&
    (List.range (r.size-size+1)).any fun p => (List.range size).all fun q => c.file.bytes.get! (r.start+p+q) == d.data.get! (first+q)).getD false

/-- The section of the program that a relocation counts from. -/
def Context.holder (c : Context) (i : Nat) (u : Input) (r : Reloc) : Option Key := do
  let s ← u.object.symbols[r.sym]?
  let (j,t) ← if s.isLocal then some (i,s) else c.owners[s.name]?
  guard (t.sect != 0 && t.sect < 0x100000000)
  match c.dead[(j,t.sect-1)]? with
  | some other => other
  | none => some (j,t.sect-1)

/-- Check every field and byte. LLD calls a folded function gone, except in line tables, if an equal
one is in its place. Sections that debug information calls gone, although
they are part of our own link, are an error. -/
def Context.fields (c : Context) (sheet : Sheet c) (at_ : Std.HashMap Key Nat) : Check Compared := do
  let part := "debug information"
  let mut out : Compared := {}
  let crowds := c.crowds at_
  let shares := fun (k : Key) => (at_[k]?).any crowds.contains
  let mut hidden : Std.HashSet Key := {}
  let mut fields : Array (Array (Nat × Nat × Aim)) := sheet.data.map fun _ => #[]
  for h : i in [:c.units.size] do
    let u := c.units[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.relocs.isEmpty then continue
      let some spot := sheet.own.spots[(i,j)]? | continue
      let .whole o base := spot | unsupported s!"relocations in the merged {text s.name}"
      let some data := sheet.data[o]? | continue
      for r in s.relocs do
        let some (width,act) ← plain r.kind | continue
        must (r.offset+width ≤ s.data.size && base+r.offset+width ≤ data.size) part s!"{text s.name} is too short"
        let v := number data (base+r.offset) width
        let (targets,extra) ← c.targets sheet at_ i u r act
        let where_ := s!"offset {base+r.offset} of {text s.name}, from {u.name},"
        let targets := match act with
          | .pcrel _ => targets.map (Aim.less · (base+r.offset))
          | _ => targets
        let folded := (c.holder i u r).filter fun k => s.name != ascii ".debug_line" && shares k && (tombstones width).contains v
        let target ← match targets.find? fun t => decide (t.Is width v), folded with
          | some t, _ => pure t
          | none, some k =>
            hidden := hidden.insert k
            pure Aim.gone
          | none, none => match extra with
            | some (k,inside,after) =>
              -- A merged constant, which can be anywhere.
              if (c.section? k).any solid then wrong part s!"{where_} names a place without known contents"
              if (tombstones width).contains v then pure Aim.gone else do
              -- LLD gives an unused string the place of the first one.
              must (c.constant k inside ((v-after : Int).toNat) || c.linker == .lld && c.lacks k inside) part s!"{where_} leads to another constant"
              pure (Aim.value v)
            | none => wrong part s!"{where_} has the value {v}, which is not that of its target"
        if let (.gone,some (k,_,_)) := (target,extra) then
          must (!(c.section? k).any solid || !c.kept k) part s!"{where_} says that {c.label k} is not in the program"
        fields := fields.modify o (·.push (base+r.offset,width,target))
  for (a,ks) in crowds.toList do
    must (ks.any (!hidden.contains ·)) part s!"no function at {a} is in the program"
  for h : o in [:sheet.own.outputs.size] do
    let own := sheet.own.outputs[o]
    let some data := sheet.data[o]? | continue
    if merged own then
      out := {out with pools := out.pools.push (← pool own.name ((strings own.data).getD #[]) data)}
      continue
    let same ← mustHold (data.size = own.data.size) part s!"{text own.name} has a different size"
    let mut good : Array (Field data) := #[]
    for (pos,width,target) in fields[o]!.qsort fun f g => f.1 < g.1 do
      let inside ← mustHold (pos+width ≤ data.size) part "field outside its section"
      let holds ← mustHold (target.Is width (number data pos width)) part "field differs"
      good := good.push ⟨pos,width,target,inside.down,holds.down⟩
    let copied ← mustHold (between own.data data 0 good.toList = true) part s!"changed bytes in {text own.name}"
    out := {out with joined := out.joined.push ⟨own.name,data,own.data,good.toList,same.down,copied.down⟩}
  return out

/-- Addresses that the debug information gives for sections. -/
def Context.described (c : Context) (sheet : Sheet c) (e : Evidence) : Check Evidence := do
  let mut out := e
  for h : i in [:c.units.size] do
    let u := c.units[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      let some (.whole o base) := sheet.own.spots[(i,j)]? | continue
      let some data := sheet.data[o]? | continue
      for r in s.relocs do
        let some (width,act) ← plain r.kind | continue
        let tls ← match act with | .set _ => pure 0 | .dtprel .. => pure c.file.tlsBase | _ => continue
        let some s := u.object.symbols[r.sym]? | continue
        let some (j,t) := if s.isLocal then some (i,s) else c.owners[s.name]? | continue
        if t.sect == 0 || t.sect ≥ 0x100000000 || c.dead.contains (j,t.sect-1) then continue
        if !(c.section? (j,t.sect-1)).any solid || base+r.offset+width > data.size then continue
        let v := number data (base+r.offset) width
        let a := (v+tls+2^65-t.value-r.addend)%2^64
        -- Thread-local storage starts at 0. If the section is gone without need, `fields` says so.
        if (tombstones width).contains v && !(tls != 0 && (c.section? (j,t.sect-1)).any fun d => decide (c.file.Has d a)) then continue
        out := out.add (j,t.sect-1) a "debug information"
  return out

end SystemLink.Debug
