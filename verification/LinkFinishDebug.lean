import LinkFinishImage
import LinkZlib
import LinkZstd

/-! Combine the debug sections of the linked objects. Their relocations use
the addresses of the loaded image. A reference to code or data that is not in
the output gets a tombstone, which debuggers skip. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

/-- One input object in the link. `place` maps an offset in an allocated
input section to its output address. A section of thread-local storage uses
offsets from the start of the TLS block, as ELF symbols do. -/
structure Input where
  name : String
  object : Object
  place : Nat → Nat → Option Nat

/-- What the metadata stage knows about a finished link. -/
structure Linked where
  units : Array Input
  /-- The address of a global symbol in the output. -/
  symbol : Name → Option Nat

/-! ## Compressed input -/

def hasPrefix (n : Name) (p : String) : Bool :=
  let p := p.toUTF8
  p.size ≤ n.size && n.extract 0 p.size == p

def isDebug (n : Name) :=
  [".debug",".zdebug",".gdb_index",".stab",".line",".gnu.debug"].any (hasPrefix n)

def bigEndian (b : ByteArray) (p n : Nat) := (List.range n).foldl (fun v i => 256*v+(b.get! (p+i)).toNat) 0

/-- The GNU name changes only with a matching legacy header. -/
def legacyName? (name data : Name) : Option Name :=
  if hasPrefix name ".zdebug" && data.size ≥ 12 && data.extract 0 4 == "ZLIB".toUTF8 then
    some (".".toUTF8 ++ name.extract 2 name.size)
  else none

/-- Expand SHF_COMPRESSED and the older .zdebug form. -/
def expand (s : LinkEdit.Section) (f : Format := {}) : ResultOf LinkEdit.Section := do
  if s.flags &&& 0x800 != 0 then
    need (s.data.size ≥ f.compression) "truncated compression header"
    let number := f.number
    let kind := number s.data 0 4
    let size := number s.data (f.compression-2*f.word) f.word
    let payload := s.data.extract f.compression s.data.size
    let data ← match kind with
      | 1 => LinkZlib.inflate payload size
      | 2 => LinkZstd.inflate payload size
      | _ => throw "unknown section compression"
    return {s with flags := s.flags-0x800, align := max 1 (number s.data (f.compression-f.word) f.word), size, data}
  if let some name := legacyName? s.name s.data then
    let size := bigEndian s.data 4 8
    let data ← LinkZlib.inflate (s.data.extract 12 s.data.size) size
    return {s with name, size, data}
  return s

def Input.expanded (u : Input) : ResultOf Input := do
  return {u with object.sections := ← u.object.sections.mapM fun s =>
    if s.allocated then pure s else expand s u.object.format}

/-! ## Selection -/

/-- Sections of comments, tool notes and debug information. The producer has already
used all other non-allocated sections, or rejected them. -/
def carried (strip : Bool) (s : LinkEdit.Section) : Bool :=
  !s.allocated && (s.kind == 1 || s.kind == 7) && s.flags &&& 0x80000000 == 0 && s.size > 0 &&
    ![".note.GNU-stack",".note.gnu.property",".gnu.warning",".gnu.lto_",".gnu.debuglto_",".llvm",".deplibs"].any (hasPrefix s.name) &&
    !(strip && isDebug s.name)

abbrev Key := Nat × Nat

/-- Later copies of a COMDAT group. Each maps to the member of the first
copy with the same name, which has equivalent contents. -/
def duplicates (us : Array Input) : Std.HashMap Key (Option Key) := Id.run do
  let mut first : Std.HashMap Name (Std.HashMap Name Key) := {}
  let mut out := {}
  for h : i in [:us.size] do
    let o := us[i].object
    for s in o.sections do
      let some (word,sig,ms) := s.group | continue
      if word &&& 1 == 0 then continue
      let some sym := o.symbols[sig]? | continue
      let sig := if sym.name.isEmpty then (o.sections[sym.sect-1]?.map (·.name)).getD .empty else sym.name
      let named := ms.filterMap fun m => o.sections[m]?.map fun t => (t.name,(i,m))
      match first[sig]? with
      | none => first := first.insert sig (Std.HashMap.ofList named.toList)
      | some kept => for (n,k) in named do out := out.insert k kept[n]?
  return out

/-! ## Placement -/

inductive Spot where
  /-- The whole input section is at this offset. -/
  | whole (out base : Nat)
  /-- Starts of the strings, in the input and in the output. -/
  | strings (out : Nat) (starts : Array (Nat × Nat))

def pieceAt (starts : Array (Nat × Nat)) (x : Nat) : Option Nat := Id.run do
  let mut lo := 0
  let mut hi := starts.size
  for _ in [:64] do
    if lo+1 < hi then
      let mid := (lo+hi)/2
      if (starts[mid]?.getD (0,0)).1 ≤ x then lo := mid else hi := mid
  return starts[lo]?.bind fun (a,b) => if a ≤ x then some (b+(x-a)) else none

def Spot.offset : Spot → Nat → Option (Nat × Nat)
  | .whole out base, x => some (out,base+x)
  | .strings out starts, x => (pieceAt starts x).map (out,·)

structure Output where
  name : Name
  kind : Nat := 1
  flags : Nat
  align : Nat
  stride : Nat
  data : ByteArray := .empty
  strings : Std.HashMap Name Nat := {}

/-- Equal strings share storage. Offsets inside a string stay inside it. -/
def Output.merge (o : Output) (b : ByteArray) : Output × Array (Nat × Nat) := Id.run do
  let mut data := o.data
  let mut strings := o.strings
  let mut starts := #[]
  let mut from' := 0
  for i in [:b.size] do
    if b.get! i == 0 || i+1 == b.size then
      let s := b.extract from' (i+1)
      match strings[s]? with
      | some p => starts := starts.push (from',p)
      | none =>
        starts := starts.push (from',data.size)
        strings := strings.insert s data.size
        data := data ++ s
      from' := i+1
  return ({o with data,strings},starts)

def mergeable (s : LinkEdit.Section) :=
  s.flags &&& 0x30 == 0x30 && s.stride == 1 && s.align ≤ 1 && s.relocs.isEmpty && s.data.data.back? == some 0

structure Combined where
  outputs : Array Output := #[]
  spots : Std.HashMap Key Spot := {}
  index : Std.HashMap Name Nat := {}

def Combined.add (c : Combined) (k : Key) (s : LinkEdit.Section) : Combined :=
  let shared := mergeable s
  -- A section that cannot be merged needs its own bytes in the same output.
  let (at',outputs,index) := match c.index[s.name]? with
    | some i => (i,c.outputs,c.index)
    | none => (c.outputs.size,c.outputs.push {name := s.name, kind := s.kind, flags := s.flags &&& 0x30, align := 1, stride := s.stride},
        c.index.insert s.name c.outputs.size)
  match outputs[at']? with
  | none => c
  | some old =>
    -- Release the shared reference before extending the bytes in place.
    let outputs := outputs.set! at' {name := .empty, flags := 0, align := 1, stride := 0}
    let old := {old with
      flags := if s.flags &&& 0x30 == old.flags && s.stride == old.stride then old.flags else 0
      stride := if s.stride == old.stride then old.stride else 0
      align := max old.align (max 1 s.align)}
    if shared then
      let (o,starts) := old.merge s.data
      ⟨outputs.set! at' o,c.spots.insert k (.strings at' starts),index⟩
    else
      let data := pad old.data (max 1 s.align)
      let base := data.size
      ⟨outputs.set! at' {old with data := data ++ s.data},c.spots.insert k (.whole at' base),index⟩

def combine (us : Array Input) (strip : Bool) : Combined := Id.run do
  let dead := duplicates us
  let mut c : Combined := {}
  for h : i in [:us.size] do
    for (s,j) in us[i].object.sections.toList.zipIdx do
      if carried strip s && !dead.contains (i,j) then c := c.add (i,j) s
  return c

/-! ## Relocation -/

inductive Action where
  | set (width : Nat)
  /-- Keep the number of bytes in the field. -/
  | setUleb
  | pcrel (width : Nat)
  | add (width : Nat)
  | sub (width : Nat)
  | subUleb
  /-- Six low bits, with the upper two bits unchanged. -/
  | set6 | add6 | sub6
  /-- The offset in thread-local storage, less a constant bias. -/
  | dtprel (width bias : Nat)
  | size (width : Nat)
  | skip

def action (machine kind : Nat) : Option Action :=
  if kind == 0 then some .skip else
  match machine with
  | 62 => match kind with
    | 1 => some (.set 8) | 10 | 11 => some (.set 4) | 12 => some (.set 2) | 14 => some (.set 1)
    | 2 => some (.pcrel 4) | 24 => some (.pcrel 8) | 17 => some (.dtprel 8 0) | 21 => some (.dtprel 4 0)
    | 32 => some (.size 4) | 33 => some (.size 8) | _ => none
  | 183 => match kind with
    | 257 => some (.set 8) | 258 => some (.set 4) | 259 => some (.set 2)
    | 260 => some (.pcrel 8) | 261 => some (.pcrel 4) | 1029 => some (.dtprel 8 0) | _ => none
  | 243 => match kind with
    | 2 => some (.set 8) | 1 => some (.set 4) | 54 => some (.set 1) | 55 => some (.set 2) | 56 => some (.set 4)
    | 33 => some (.add 1) | 34 => some (.add 2) | 35 => some (.add 4) | 36 => some (.add 8)
    | 37 => some (.sub 1) | 38 => some (.sub 2) | 39 => some (.sub 4) | 40 => some (.sub 8)
    | 52 => some .sub6 | 53 => some .set6 | 57 => some (.pcrel 4) | 60 => some .setUleb | 61 => some .subUleb
    | 8 => some (.dtprel 4 0x800) | 9 => some (.dtprel 8 0x800) | 51 => some .skip | _ => none
  | 258 => match kind with
    | 2 => some (.set 8) | 1 => some (.set 4)
    | 47 => some (.add 1) | 48 => some (.add 2) | 50 => some (.add 4) | 51 => some (.add 8)
    | 52 => some (.sub 1) | 53 => some (.sub 2) | 55 => some (.sub 4) | 56 => some (.sub 8)
    | 105 => some .add6 | 106 => some .sub6 | 107 => some .setUleb | 108 => some .subUleb
    | 99 => some (.pcrel 4) | 8 => some (.dtprel 4 0) | 9 => some (.dtprel 8 0) | 100 | 102 => some .skip | _ => none
  | 21 => match kind with
    | 38 => some (.set 8) | 1 => some (.set 4) | 3 => some (.set 2)
    | 44 => some (.pcrel 8) | 26 => some (.pcrel 4) | 78 => some (.dtprel 8 0x8000) | _ => none
  | 3 => match kind with
    | 1 => some (.set 4) | 20 => some (.set 2) | 22 => some (.set 1) | 2 => some (.pcrel 4) | 32 => some (.dtprel 4 0)
    | 38 => some (.size 4) | _ => none
  | 40 => match kind with
    | 2 => some (.set 4) | 5 => some (.set 2) | 8 => some (.set 1) | 3 => some (.pcrel 4) | 106 => some (.dtprel 4 0) | _ => none
  | 22 => match kind with
    | 22 => some (.set 8) | 4 => some (.set 4) | 3 => some (.set 2) | 1 => some (.set 1)
    | 23 => some (.pcrel 8) | 5 => some (.pcrel 4) | 52 => some (.dtprel 4 0) | 53 => some (.dtprel 8 0) | _ => none
  | 4 => match kind with
    | 1 => some (.set 4) | 2 => some (.set 2) | 3 => some (.set 1) | 4 => some (.pcrel 4) | 31 => some (.dtprel 4 0x8000) | _ => none
  | 42 => match kind with
    | 1 => some (.set 4) | 2 => some (.pcrel 4) | 146 => some (.dtprel 4 0) | _ => none
  | 20 => match kind with
    | 1 | 24 => some (.set 4) | 3 | 25 => some (.set 2) | 26 => some (.pcrel 4) | 78 => some (.dtprel 4 0x8000) | _ => none
  | 43 => match kind with
    | 32 | 54 => some (.set 8) | 3 | 23 => some (.set 4) | 2 | 55 => some (.set 2) | 1 => some (.set 1)
    | 46 => some (.pcrel 8) | 6 => some (.pcrel 4) | 76 => some (.dtprel 4 0) | 77 => some (.dtprel 8 0) | _ => none
  | _ => none

inductive Target where
  | value (v : Nat)
  | gone

/-- A name defined by this object or another one. Debug sections of a wrapped
link still describe the function they name. -/
def resolve (x : Linked) (c : Combined) (dead : Std.HashMap Key (Option Key)) (i : Nat) (u : Input)
    (r : Reloc) : ResultOf (Target × Nat) := do
  let some s := u.object.symbols[r.sym]? | throw "bad debug relocation symbol"
  let here (addend : Nat) : ResultOf Target := do
    if s.sect == absolute then return .value (s.value+addend)
    if s.sect == 0 || s.sect ≥ 0x100000000 then return .gone
    let some t := u.object.sections[s.sect-1]? | throw "bad debug relocation section"
    -- The addend of a section symbol selects the referenced byte.
    let (inside,after) := if s.kind == 3 then ((s.value+addend)%2^64,0) else (s.value,addend)
    if t.allocated then
      return match u.place (s.sect-1) inside with
        | some a => .value (a+after)
        | none => .gone
    let key := match dead[(i,s.sect-1)]? with
      | some other => other
      | none => some (i,s.sect-1)
    return match (key.bind (c.spots[·]?)).bind (·.offset inside) with
      | some (_,a) => .value (a+after)
      | none => .gone
  if s.isLocal then return (← here r.addend,s.size)
  let own := s.sect != 0 && s.sect < 0x100000000 && u.object.sections[s.sect-1]?.any (!·.allocated)
  if own then return (← here r.addend,s.size)
  return match x.symbol s.name with
    | some a => (.value (a+r.addend),s.size)
    | none => (if s.sect == absolute then .value (s.value+r.addend) else .gone,s.size)

/-- Zero would end a list of ranges or locations early. -/
def tombstone (name : Name) (width : Nat) : Nat :=
  if name == ".debug_ranges".toUTF8 || name == ".debug_loc".toUTF8 then 1
  else if name == ".debug_names".toUTF8 then 2^(8*width)-1 else 0

def ulebWidth (b : ByteArray) (p : Nat) : ResultOf Nat := do
  for i in [:10] do
    need (p+i < b.size) "truncated ULEB128 field"
    if b.get! (p+i) < 128 then return i+1
  throw "ULEB128 field too long"

def readUleb (b : ByteArray) (p n : Nat) : Nat :=
  (List.range n).foldr (fun i v => 128*v+(b.get! (p+i)).toNat%128) 0

def patch (b : ByteArray) (p width value : Nat) (f : Format := {}) : ByteArray := Id.run do
  if f.big then return (f.encode width value).copySlice 0 b p width
  let mut out := b
  let mut v := value
  for i in [:width] do
    out := out.set! (p+i) v.toUInt8
    v := v/256
  return out

def patchUleb (b : ByteArray) (p width value : Nat) : ResultOf ByteArray := do
  need (value < 2^(7*width)) "ULEB128 value too large for its field"
  let mut out := b
  let mut v := value
  for i in [:width] do
    out := out.set! (p+i) (v%128+(if i+1 < width then 128 else 0)).toUInt8
    v := v/128
  return out

/-- A plain word written by one relocation, checked after the last write. -/
structure Word where
  pos : Nat
  width : Nat
  value : Nat
  format : Format := {}

def Word.Holds (w : Word) (b : ByteArray) := w.format.number b w.pos w.width = w.value

instance (w : Word) (b : ByteArray) : Decidable (w.Holds b) := by unfold Word.Holds; infer_instance

/-- Four-byte fields hold addresses below 4 GiB, offsets into one debug
section, or signed values. -/
def fits (width v : Nat) : Bool :=
  let v := v%2^64
  width == 8 || v < 2^(8*width) || 2^64-2^(8*width-1) ≤ v

def relocate (x : Linked) (c : Combined) (dead : Std.HashMap Key (Option Key)) (i : Nat) (u : Input)
    (s : LinkEdit.Section) (base : Nat) (out : ByteArray) : ResultOf (ByteArray × List Word) := do
  let mut b := out
  let mut words := []
  let f := u.object.format
  for r in s.relocs do
    let some act := action u.object.machine r.kind
      | throw s!"unsupported debug relocation {r.kind} in {u.name}"
    let p := base+r.offset
    let room := fun n => need (r.offset+n ≤ s.data.size) "debug relocation outside its section"
    if let .skip := act then continue
    let (t,size) ← resolve x c dead i u r
    let v := match t with | .value v => v%2^64 | .gone => 0
    match act with
    | .set n | .dtprel n _ | .pcrel n | .size n =>
      room n
      let v := match act,t with
        | .size _,_ => size+r.addend
        | .set _,.value v => v
        | .dtprel _ bias,.value v => v+2^64-bias
        | .pcrel _,.value v => v+2^64-p
        | _,_ => tombstone s.name n
      need (fits n v) s!"debug relocation out of range in {u.name}"
      let v := v%2^64%2^(8*n)
      b := patch b p n v f
      words := ⟨p,n,v,f⟩::words
    | .add n => room n; b := patch b p n (number b p n+v)
    | .sub n => room n; b := patch b p n (number b p n+2^64-v)
    | .set6 => room 1; b := patch b p 1 ((number b p 1)/64*64+v%64)
    | .add6 => room 1; b := patch b p 1 ((number b p 1)/64*64+(number b p 1+v)%64)
    | .sub6 => room 1; b := patch b p 1 ((number b p 1)/64*64+(number b p 1+2^64-v)%64)
    | .setUleb =>
      -- An address, until the next relocation subtracts another.
      let n ← ulebWidth b p
      b ← patchUleb b p n (v%2^(7*n))
    | .subUleb =>
      let n ← ulebWidth b p
      b ← patchUleb b p n ((readUleb b p n+2^64-v)%2^64%2^(7*n))
    | .skip => pure ()
  return (b,words)

/-- Give the finished sections out only if every recorded word is in them. -/
def publish : List (Output × ByteArray × List Word) → ResultOf (List (Extra × List Word))
  | [] => .ok []
  | (o,b,ws)::rest => do
    need (decide (∀ w ∈ ws, w.Holds b)) "overlapping debug relocations"
    let rest ← publish rest
    return (⟨o.name,o.kind,o.flags,o.align,if o.flags == 0 then 0 else o.stride,0,0,b⟩,ws)::rest

/-- Apply every relocation, then check the final words. RISC-V and LoongArch
pairs update a field in steps and are not part of the final check. -/
def debugSections (x : Linked) (strip : Bool) : ResultOf (List (Extra × List Word)) := do
  let us ← x.units.mapM Input.expanded
  let c := combine us strip
  let dead := duplicates us
  let mut data := c.outputs.map (·.data)
  let mut words : Array (List Word) := Array.replicate data.size []
  for h : i in [:us.size] do
    let u := us[i]
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.relocs.isEmpty then continue
      let some (.whole out base) := c.spots[(i,j)]? | continue
      let some b := data[out]? | throw "missing debug output"
      data := data.set! out .empty
      let (b,ws) ← relocate x c dead i u s base b
      data := data.set! out b
      words := words.modify out (ws ++ ·)
  publish (c.outputs.toList.zip (data.toList.zip words.toList))

theorem publish_holds {xs : List (Output × ByteArray × List Word)} {out : List (Extra × List Word)}
    (ok : publish xs = .ok out) : ∀ x ∈ out, ∀ w ∈ x.2, w.Holds x.1.data := by
  induction xs generalizing out with
  | nil => cases ok; simp
  | cons x xs ih =>
    obtain ⟨o,b,ws⟩ := x
    unfold publish at ok
    obtain ⟨_,good,ok⟩ := LinkEdit.bind_read ok
    obtain ⟨rest,tail,ok⟩ := LinkEdit.bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst out
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact of_decide_eq_true (LinkEdit.checked good)
    · exact ih tail y mem

/-- The published bytes of each debug section hold the value of every plain
relocation: the output address or offset of its target plus the addend, or a
tombstone if the target is not in the output. -/
theorem debugSections_hold {x : Linked} {strip : Bool} {out : List (Extra × List Word)}
    (ok : debugSections x strip = .ok out) : ∀ y ∈ out, ∀ w ∈ y.2, w.Holds y.1.data := by
  unfold debugSections at ok
  obtain ⟨us,_,ok⟩ := LinkEdit.bind_read ok
  obtain ⟨p,_,ok⟩ := LinkEdit.bind_read ok
  exact publish_holds ok

end LinkFinish
