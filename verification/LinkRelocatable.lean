import LinkEditSelect
import LinkProperty
import LinkReferenceRiscVMetadata

/-! `-r`: combine relocatable objects into one. Input sections with the same
name and attributes become one output section. Relocations are kept, with
offsets and section-relative addends moved, so a later link sees the same
references as in a link of the separate files. The first copy of each
COMDAT group stays a group. -/
namespace LinkRelocatable
open LinkObjects Relr.Elf LinkEdit

/-! ## Symbols -/

inductive Rank where
  | undefined | weak | common | strong
  deriving DecidableEq, Ord

/-- SHN_X86_64_LCOMMON: COMMON for data that can be far from the code. -/
def largeCommon := 0x100000000 + 0xff02

def rank (s : Symbol) : Rank :=
  if s.sect == 0 then .undefined else if s.sect == common || s.sect == largeCommon then .common
  else if s.binding == 2 || s.binding == 10 then .weak else .strong

/-- Default visibility gives way to any other. Among the rest the most
constraining one has the smallest number. -/
def visibility (a b : Nat) : Nat :=
  let (x,y) := (a%4,b%4)
  a/4*4 ||| b/4*4 ||| (if x == 0 then y else if y == 0 then x else min x y)

/-- One entry for each global name, as in a final link: a strong definition,
then COMMON, then a weak definition, then a reference. A reference is weak
only if all of them are. -/
def merge (file : String) (a b : Symbol) : ResultOf Symbol := do
  let other := visibility a.other b.other
  match compare (rank a) (rank b) with
  | .lt => return {b with other}
  | .gt => return {a with other}
  | .eq => match rank a with
    | .strong =>
      if a.sect == absolute && b.sect == absolute && a.value == b.value then return {a with other}
      throw s!"duplicate symbol {(String.fromUTF8? a.name).getD ""} in {file}"
    -- One file that expects the symbol near is enough.
    | .common => return {a with other, sect := max a.sect b.sect, value := max a.value b.value, size := max a.size b.size}
    | .weak => return {a with other}
    | .undefined => return {(if a.binding == 2 then b else a) with other}

/-! ## Sections -/

/-- Sections that one output section can hold. Relaxation can move the code
of these targets, which only preserves the alignment of whole sections. -/
def joins (machine : Nat) (s : Section) : Bool :=
  s.group.isNone && s.flags &&& 0x200 == 0 && s.order.isNone && s.kind != 7 &&
    !((machine == 243 || machine == 258) && s.flags &&& 4 != 0) &&
    (s.flags &&& 0x10 == 0 || (s.stride > 0 && s.size%s.stride == 0 && s.stride%s.align == 0))

structure Kind where
  name : Name
  kind : Nat
  flags : Nat
  stride : Nat
  deriving BEq, Hashable

def isProperty (s : Section) := s.name == ascii ".note.gnu.property"
def isStack (s : Section) := s.name == ascii ".note.GNU-stack"
def isAttributes (s : Section) := s.kind == 0x70000003

/-- Notes about a whole file get one merged copy. A build ID names one
input and says nothing about the output. -/
def special (s : Section) : Bool :=
  isProperty s || isStack s || isAttributes s || s.name == ascii ".note.gnu.build-id"

def octets (xs : List Nat) : ByteArray := ⟨(xs.map Nat.toUInt8).toArray⟩

/-- A file without a property has none of the AND features. -/
def properties (machine : Nat) (os : Array Object) : ResultOf (Option Section) := do
  let notes := os.map fun o => o.sections.find? isProperty
  let some first := notes.findSome? id | return none
  let make := fun (b : ByteArray) => if b.isEmpty then none else some {first with data := b, size := b.size}
  if machine == 62 then
    let rows ← notes.toList.mapM fun n => match n with
      | none => pure ([] : LinkProperty.Rows)
      | some s => LinkProperty.join <$> LinkProperty.decodeAll s.data 0 s.size
    let input : LinkResolve.Input := ⟨rows.zipIdx.map fun (r,i) =>
      {(⟨[],[],[],some i,[],[],[],[],{}⟩ : LinkResolve.Object) with properties := r},[],.gnu⟩
    return make (octets (LinkProperty.encode (LinkProperty.merged input)))
  if notes.all fun n => n.any fun s => s.data == first.data then return some first
  let word := fun (n : Option Section) => match n with
    | some s => if s.size == 32 && number s.data 16 4 == 0xc0000000 then number s.data 24 4 else 0
    | none => 0
  let shared := notes.foldl (fun a n => a &&& word n) (word (some first))
  return if shared == 0 then none else make (setWord first.data 24 shared)

/-- A file without this note may need an executable stack, which only the
lack of a note can say in the output as well. -/
def stackNote (os : Array Object) : Option Section := do
  let notes := os.map fun o => o.sections.find? isStack
  guard (notes.all Option.isSome)
  let s ← notes.findSome? id
  return {s with flags := notes.foldl (fun f n => f ||| (n.elim 0 (·.flags))) 0}

def attributes (machine : Nat) (os : Array Object) : ResultOf (Option Section) := do
  let rows := os.filterMap fun o => o.sections.find? isAttributes
  let some first := rows[0]? | return none
  if rows.all fun s => s.data == first.data then return some first
  need (machine == 243) "different ABI attributes"
  let infos ← rows.toList.mapM fun s => LinkReference.RiscV.Attributes.sectionABI s.data ⟨0,s.kind,s.flags,0,s.size,0,0,0⟩
  LinkReference.RiscV.Attributes.validate infos
  let b := octets (← LinkReference.RiscV.Attributes.output infos)
  return some {first with data := b, size := b.size}

/-- Position of an input section in the output. -/
structure Slot where
  out : Nat
  base : Nat

structure Joined where
  sections : Array Section := #[]
  slots : Std.HashMap (Nat × Nat) Slot := {}
  index : Std.HashMap Kind Nat := {}

def Joined.add (j : Joined) (machine : Nat) (apart : Name → Bool) (key : Nat × Nat) (s : Section) : Joined :=
  let plain := {s with relocs := #[], group := none, order := none}
  let kind : Kind := ⟨s.name,s.kind,s.flags,s.stride⟩
  let shared := joins machine s && !apart s.name
  match (if shared then j.index[kind]? else none) with
  | none => ⟨j.sections.push plain,j.slots.insert key ⟨j.sections.size,0⟩,
      if shared then j.index.insert kind j.sections.size else j.index⟩
  | some i =>
    let old := j.sections.getD i default
    let a := max 1 s.align
    let base := (old.size+a-1)/a*a
    -- Drop the shared reference first, so the data grows in place.
    let sections := j.sections.set! i default
    let data := if s.kind == 8 then old.data else old.data ++ ⟨Array.replicate (base-old.size) 0⟩ ++ s.data
    ⟨sections.set! i {old with data, size := base+s.size, align := max old.align a},j.slots.insert key ⟨i,base⟩,j.index⟩

/-! ## The link -/

def targetFlags (os : Array Object) : ResultOf Nat := do
  let some first := os[0]? | throw "no input files"
  need (os.all (·.machine == first.machine)) "inputs for different machines"
  if first.machine == 243 then
    -- Compressed code in any file makes the output compressed.
    need (os.all fun o => o.flags/2 == first.flags/2) "incompatible RISC-V ABI flags"
    return os.foldl (fun f o => f ||| o.flags) 0
  if first.machine == 21 then
    let abi := os.foldl (fun f o => max f (o.flags%4)) 0
    need (os.all fun o => o.flags%4 == 0 || o.flags%4 == abi) "incompatible PowerPC64 ABI versions"
    return first.flags/4*4+abi
  need (os.all (·.flags == first.flags)) "incompatible object flags"
  return first.flags

structure Output where
  object : Object
  slots : Std.HashMap (Nat × Nat) Slot
  /-- The output entry of each input symbol. -/
  names : Array (Array Nat)
  /-- Index of the first relocation of each input section in the output. -/
  starts : Std.HashMap (Nat × Nat) Nat

def reserved (sect : Nat) : Bool := sect == 0 || sect ≥ 0x100000000

def combine (names : Array String) (os : Array Object) (apart : Name → Bool := fun _ => false) : ResultOf Output := do
  let flags ← targetFlags os
  let some first := os[0]? | throw "no input files"
  need (os.all (·.format == {})) "-r supports little-endian ELF64 only"
  let mut j : Joined := {}
  for (o,i) in os.toList.zipIdx do
    for (s,k) in o.sections.toList.zipIdx do
      if !special s then j := j.add first.machine apart (i,k) s
  let notes := [← properties first.machine os,← attributes first.machine os,stackNote os].filterMap id
  let slots := j.slots
  -- Entry 1+n is the section symbol of output section n.
  let mut symbols := #[default] ++ j.sections.mapIdx fun i _ => ({name := .empty, info := 3, sect := i+1} : Symbol)
  let mut maps := #[]
  let mut index : Std.HashMap Name Nat := {}
  for (o,i) in os.toList.zipIdx do
    let mut map := #[]
    for s in o.symbols do
      let moved ← if reserved s.sect then pure s else match slots[(i,s.sect-1)]? with
        | some x => pure {s with sect := x.out+1, value := s.value+x.base}
        | none => pure {s with sect := 0, value := 0}
      if s.isLocal && (map.isEmpty || s.kind == 3) then
        map := map.push (if reserved moved.sect then 0 else moved.sect)
      else if s.isLocal then
        map := map.push symbols.size
        symbols := symbols.push (if moved.sect == 0 then {moved with sect := absolute} else moved)
      else match index[s.name]? with
        | none =>
          index := index.insert s.name symbols.size
          map := map.push symbols.size
          symbols := symbols.push moved
        | some k =>
          map := map.push k
          symbols := symbols.set! k (← merge (names.getD i "input") (symbols.getD k default) moved)
    maps := maps.push map
  let mut sections := j.sections
  let mut starts := {}
  for (o,i) in os.toList.zipIdx do
    for (s,k) in o.sections.toList.zipIdx do
      let some x := slots[(i,k)]? | continue
      let relocs ← s.relocs.mapM fun r => do
        let some sym := o.symbols[r.sym]? | throw "bad relocation symbol"
        let base := if sym.kind == 3 && sym.isLocal && !reserved sym.sect then
          ((slots[(i,sym.sect-1)]?).elim 0 (·.base))+sym.value else 0
        pure (Reloc.mk (r.offset+x.base) r.kind ((maps.getD i #[]).getD r.sym 0) ((r.addend+base)%2^64))
      let order ← s.order.mapM fun t => do
        let some y := slots[(i,t)]? | throw "missing associated section"
        pure y.out
      let group ← s.group.mapM fun (w,sig,ms) => do
        let ms := ms.filterMap fun m => (slots[(i,m)]?).map (·.out)
        pure (w,(maps.getD i #[]).getD sig 0,ms)
      starts := starts.insert (i,k) (sections.getD x.out default).relocs.size
      sections := sections.modify x.out fun t => {t with relocs := t.relocs ++ relocs, order, group}
  return ⟨⟨first.machine,flags,first.ident,sections ++ notes.toArray,symbols,{},false⟩,slots,maps,starts⟩

/-! ## Meaning -/

/-- The input section `s` occupies its slot unchanged. -/
def Bytes (x : Slot) (s t : Section) : Prop :=
  t.name = s.name ∧ t.kind = s.kind ∧ t.flags = s.flags ∧ x.base%max 1 s.align = 0 ∧ max 1 s.align ≤ t.align ∧
    x.base+s.size ≤ t.size ∧ (s.kind = 8 ∨ t.data.extract x.base (x.base+s.size) = s.data)

/-- Two relocation targets are the same: a global name, or a position in an
input section with its place in the output. -/
def Same (slots : Std.HashMap (Nat × Nat) Slot) (i : Nat) (a b : Symbol) (addend addend' : Nat) : Prop :=
  if a.isLocal then
    if reserved a.sect then addend' = addend ∧ reserved b.sect ∧ (a.sect = absolute → b.value = a.value)
    else match slots[(i,a.sect-1)]? with
      | none => False
      | some y => b.sect = y.out+1 ∧ (b.value+addend')%2^64 = (y.base+a.value+addend)%2^64
  else b.isLocal = false ∧ b.name = a.name ∧ addend' = addend

def Moved (out : Output) (i : Nat) (o : Object) (x : Slot) (r r' : Reloc) : Prop :=
  r'.offset = r.offset+x.base ∧ r'.kind = r.kind ∧
    Same out.slots i (o.symbols.getD r.sym default) (out.object.symbols.getD r'.sym default) r.addend r'.addend

def Carried (out : Output) (i k : Nat) (o : Object) (s : Section) : Prop :=
  match out.slots[(i,k)]? with
  | none => False
  | some x =>
    let t := out.object.sections.getD x.out default
    let first := out.starts.getD (i,k) 0
    Bytes x s t ∧ ∀ n < s.relocs.size, first+n < t.relocs.size ∧
      Moved out i o x (s.relocs.getD n default) (t.relocs.getD (first+n) default)

/-- Every section of the input, apart from the merged notes, is in the
output with all of its relocations. -/
def Complete (out : Output) (os : Array Object) : Prop :=
  ∀ p ∈ os.toList.zipIdx, ∀ q ∈ p.1.sections.toList.zipIdx, special q.1 = false → Carried out p.2 q.2 p.1 q.1

instance : Decidable (Bytes x s t) := by unfold Bytes; infer_instance
instance : Decidable (Same slots i a b x y) := by
  unfold Same
  split
  · split
    · infer_instance
    · split <;> infer_instance
  · infer_instance
instance : Decidable (Moved out i o x r r') := by unfold Moved; infer_instance
instance : Decidable (Carried out i k o s) := by
  unfold Carried
  split <;> infer_instance
instance : Decidable (Complete out os) := by unfold Complete; infer_instance

/-- Link the objects in command-line order. Sections with a name in `apart` are not joined. -/
def link (names : Array String) (os : Array Object) (apart : Name → Bool := fun _ => false) : ResultOf Output := do
  let os ← selectGroups os
  let out ← combine names os apart
  need (decide (Complete out os)) "partial link lost part of an input section"
  return out

theorem link_complete {names : Array String} {os : Array Object} {out : Output} {apart : Name → Bool}
    (ok : link names os apart = .ok out) :
    ∃ kept, selectGroups os = .ok kept ∧ Complete out kept := by
  unfold link at ok
  obtain ⟨kept,sel,ok⟩ := LinkEdit.bind_read ok
  obtain ⟨out',_,ok⟩ := LinkEdit.bind_read ok
  obtain ⟨_,good,ok⟩ := LinkEdit.bind_read ok
  simp only [pure,Except.pure,Except.ok.injEq] at ok
  subst out'
  exact ⟨kept,sel,of_decide_eq_true (LinkEdit.checked good)⟩

end LinkRelocatable
