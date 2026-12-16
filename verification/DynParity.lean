import DynRuntimeElf
import DynSpecialGroup
import DynLifetime

/-! Versioned mixed relocation graphs at the target's own width and byte
order. Site and block addresses in the memory model are absolute. -/
namespace Relr.Dynamic.Parity
open Portable Abi Elf Store

/-- Independent psABI numbers. A zero entry denotes an unavailable code. -/
structure Codes where
  copy : Nat
  irel : Nat
  tpoff : Nat
  descriptor : Nat
  moduleId : Nat
  dtpoff : Nat
  dtvBias : Nat
  deriving DecidableEq, Repr

def codes (h : Header) : Option Codes :=
  let small := h.arch.width == 4
  match h.machine with
  | 62 => some ⟨5,37,18,36,16,17,0⟩
  | 3 => some ⟨5,42,14,41,35,36,0⟩
  | 183 => some ⟨1024,1032,1030,1031,1028,1029,0⟩
  | 40 => some ⟨20,160,19,13,17,18,0⟩
  | 243 => some (if small then ⟨4,58,10,12,6,8,2048⟩ else ⟨4,58,11,12,7,9,2048⟩)
  | 42 => some ⟨162,0,151,0,149,150,0⟩
  | 22 => some ⟨9,61,56,0,54,55,0⟩
  | 258 => some (if small then ⟨4,12,10,13,6,8,0⟩ else ⟨4,12,11,14,7,9,0⟩)
  | 21 => some ⟨19,if h.arch.wordJump then 248 else 247,73,0,68,78,32768⟩
  | 20 => some ⟨19,248,73,0,68,78,32768⟩
  | 43 => some ⟨19,249,79,0,75,77,0⟩
  | 4 => some ⟨19,0,42,0,40,41,32768⟩
  | _ => none

def tags (h : Header) :=
  let keys := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,
    27,28,29,30,32,33,0x6ffffef5,0x6ffffef6,0x6ffffef7,0x6ffffff0,
    0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff]
  let wrong := if h.arch.rel then [7,8,9,0x6ffffff9] else [17,18,19,0x6ffffffa]
  h.dir.ts.all fun t => (keys.contains t.1 && !wrong.contains t.1) ||
    ([20,21].contains h.machine && t.1 == 0x70000000) ||
    (h.machine == 21 && t.1 == 0x70000003 && t.2 ≤ 1)

def parseObject (s : Source) : Except String Image := do
  let h ← headerFor s.pathName s
  need (tags h) "unsupported mixed ABI tags"
  let (primary,count) ← extent s h
  let slots ← readSlots s.bytes h count
  let raw ← readSymbolsFor true s h count slots.render
  let syms := symbolsOf s h.dir slots.render raw
  let (idx,gate) ← readIndex s h primary count raw syms
  if ok : idx.valid (raw.map DynSym.name) (publicIndices syms) then
    if bloom : (publicIndices syms).all (fun i => ((raw.map DynSym.name)[i]?).any gate) then
      -- Rows are recovered by requests, including non-word relocations.
      return ⟨s,h,raw,slots,idx,gate,[],[],ok,bloom,by simp⟩
  throw "invalid hash or bloom"

theorem parsed {s : Source} {o : Image} (ok : parseObject s = .ok o) :
    o.src = s ∧ headerFor s.pathName s = .ok o.hdr ∧
    ∃ count, readSlots s.bytes o.hdr count = .ok o.slots ∧
      readSymbolsFor true s o.hdr count o.slots.render = .ok o.raw := by
  unfold parseObject at ok
  obtain ⟨_,h,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨⟨_,n⟩,_,ok⟩ := Dir.bound ok
  obtain ⟨_,ver,ok⟩ := Dir.bound ok
  obtain ⟨_,sym,ok⟩ := Dir.bound ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Dir.bound ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨rfl,h,n,ver,sym⟩

def entry (o : Image) (i : Nat) : Option Runtime.Entry := do
  let t := o.hdr.arch
  let addr ← o.hdr.dir.ts.lookup 6
  let stride := if t.width == 4 then 16 else 24
  let base ← Mapping.mapRange o.hdr.dir.ss o.src.bytes.size addr (stride*o.raw.length)
  let size := uint o.src.bytes t.be (base+i*stride+2*t.width) t.width
  return ⟨← o.symbols[i]?,← o.raw[i]?,size⟩

def exports (os : List Image) := os.bind fun o =>
  (o.walk.filter fun i => decide (i ∈ publicIndices o.symbols)).filterMap (entry o)

def mapped (os : List Image) : File := fun p =>
  ((os.find? fun o => o.src.bias ≤ p && Special.resident o (p-o.src.bias) 1).map fun o =>
    o.mem (p-o.src.bias)).getD 0

structure Request where
  plt : Bool
  ordinal : Nat
  index : Nat
  row : Row

def decode (o : Image) (plt : Bool) (table : Span) (i : Nat) : Request :=
  let t := o.hdr.arch
  let p := table.base+i*stride t
  let info := uint o.src.bytes t.be (p+t.width) t.width
  ⟨plt,i,info / (if t.width == 4 then 256 else 2^32),wire o.src t o.symbols p⟩

def requests (o : Image) (plt : Bool) : Except String (List Request) := do
  let table ← span o.src o.hdr plt
  let rows := (List.range (table.size / stride o.hdr.arch)).map (decode o plt table)
  need ((rows.take table.relCount).all fun r =>
    r.row.raw == o.hdr.arch.relative && r.index == 0) "bad relative prefix"
  return rows

def inputRows (o : Image) : Except String (List Request) := do
  return (← requests o false) ++ (← requests o true)

structure Placement where
  id : Nat
  base : Nat
  deriving DecidableEq

structure Config where
  policy : Mixed.Policy
  answer : Ifunc.Returns
  tp : Nat
  tls : NameBytes → Option Placement
  descriptor : Nat
  weak : Bool := false

structure Module where
  place : Placement
  image : Nat
  fileSize : Nat
  size : Nat
  deriving DecidableEq

def moduleOf (cfg : Config) (o : Image) : Except String (Option (NameBytes × Module)) := do
  match o.hdr.dir.ss.enum.filter (fun x => x.2.kind == 7) with
  | [] => return none
  | [(i,s)] =>
    let some p := cfg.tls o.node.soname | throw "missing TLS placement"
    let b := o.src.bytes
    let w := o.hdr.arch.width
    let u := uint b o.hdr.arch.be
    let stride := if w == 4 then 32 else 56
    let align := max 1 (u (u (24+w) w + (i+1)*stride - w) w)
    need (p.id > 0 && p.id < limit o.hdr.arch && p.base+s.memsz ≤ limit o.hdr.arch &&
      cfg.tp < limit o.hdr.arch && s.filesz ≤ s.memsz && s.offset+s.filesz ≤ b.size &&
      (s.filesz == 0 || Mapping.mapRange o.hdr.dir.ss b.size s.vaddr s.filesz == some s.offset) &&
      p.base % align == s.vaddr % align) "invalid TLS mapping or placement"
    return some (o.node.soname,⟨p,o.src.bias+s.vaddr,s.filesz,s.memsz⟩)
  | _ => throw "multiple TLS segments"

abbrev Modules := List (NameBytes × Module)

def blockSafe (os : List Image) (mods : Modules) :=
  decide (mods.map (fun p => p.2.place.id)).Nodup && mods.all fun (_,x) =>
    (os.all fun o => o.hdr.dir.ss.all fun s =>
      s.kind != 1 || x.place.base+x.size ≤ o.src.bias+s.vaddr ||
      o.src.bias+s.vaddr+s.memsz ≤ x.place.base) &&
    mods.all fun (_,y) => x.place.id == y.place.id ||
      x.place.base+x.size ≤ y.place.base || y.place.base+y.size ≤ x.place.base

def encode (t : Target) (v : Nat) := order t.be (octets t.width (v % limit t))

@[simp] theorem encoded_width (t : Target) (v : Nat) : (encode t v).length = t.width :=
  word_size ..

theorem decoded_word (t : Target) (v : Nat) :
    value (order t.be (encode t v)) = v % limit t := by
  have h := readSerialized t.width t.be [v % limit t]
    (by simp [limit,Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < 256))])
  simpa [serialize,readWords,encode,List.take_of_length_le
    (show (order t.be (octets t.width (v % limit t))).length ≤ t.width by simp)] using h

def tprel (t : Target) (tp addr : Nat) := (addr + limit t - tp) % limit t
def dtprel (t : Target) (c : Codes) (off : Nat) := tprel t c.dtvBias off

theorem displacement (t : Target) (tp addr : Nat) (lo : tp < limit t) (hi : addr < limit t) :
    (tp + tprel t tp addr) % limit t = addr := by
  rw [tprel,Nat.add_mod_mod,Nat.add_sub_of_le (by omega),Nat.add_mod_right,Nat.mod_eq_of_lt hi]

/-- ARM puts the static argument before the entry pointer. The other
Bald targets with TLSDESC use entry followed by argument. -/
def descriptorBytes (t : Target) (c : Codes) (resolver offset : Nat) :=
  if t.rel && c.descriptor == 13 then encode t offset ++ encode t resolver
  else encode t resolver ++ encode t offset

def tlsValues (cfg : Config) (t : Target) (c : Codes) (m : Module) (k v : Nat) :
    Except String (List Nat) := do
  if k == c.moduleId then return encode t m.place.id
  else
    need (v < m.size) "TLS address outside template"
    if k == c.dtpoff then return encode t (dtprel t c v)
    else
      let offset := tprel t cfg.tp (m.place.base+v)
      if k == c.tpoff then return encode t offset
      else
        need (k == c.descriptor && cfg.descriptor > 0 && cfg.descriptor < limit t)
          "bad descriptor resolver"
        return descriptorBytes t c cfg.descriptor offset

def eager (cfg : Config) (o : Image) :=
  Lazy.eager ⟨cfg.policy == .now,cfg.weak,true⟩ o.hdr.dir.ts

def demand (cfg : Config) (o : Image) (h : List Runtime.Call) (site : Nat) : Option Ifunc.Returns :=
  if eager cfg o then some cfg.answer
  else if cfg.policy == .noCache then none
  else (Runtime.first site h).map Runtime.Call.answer

def trampoline (o : Image) (r : Request) : Except String Nat := do
  if o.hdr.machine == 21 then
    let some a := o.hdr.dir.ts.lookup 0x70000000 | throw "missing glink"
    let i := r.ordinal
    let off := if o.hdr.arch.wordJump then 4*i else 8*i+4*(i-0x8000)
    return o.src.bias+a+32+off
  return o.src.bias + word o.hdr.arch o.mem r.row.site

def descriptorAction (os : List Image) (addr : Nat) : Except String Runtime.Action := do
  if addr == 0 then return .data (List.replicate 24 0)
  need (os.any fun d => d.src.bias ≤ addr && Special.resident d (addr-d.src.bias) 24)
    "unmapped ELFv1 descriptor"
  return .copy addr 24 24

private def specialJump (os : List Image) (o : Image) (r : Request)
    (live : Bool) (dest : Option Nat) : Except String Runtime.Action := do
  let a := r.row.site
  let p := a+o.src.bias
  if o.hdr.machine == 21 then
    need (r.row.explicitAddend == 0) "descriptor addend"
    match dest with
    | none => return .data (encode o.hdr.arch (← trampoline o r) ++ List.replicate 16 0)
    | some addr =>
      return ← descriptorAction os addr
  let some plt := o.hdr.dir.ts.lookup 3 | throw "missing SPARC PLT"
  need (o.hdr.machine == 43) "unexpected executable jump slot"
  if r.row.explicitAddend != 0 then
    let call := Special.modulus - r.row.explicitAddend
    need (Special.bigStub o.mem a plt call) "malformed indirect SPARC jump"
    match dest with
    | none => return .data (read o.mem a 8)
    | some addr => return .data (encode o.hdr.arch
        (addr+r.row.explicitAddend+Special.modulus-o.src.bias))
  need (Special.smallStub o.mem a plt && p % 4 == 0) "malformed direct SPARC jump"
  match dest with
  | none => return .data (read o.mem a 32)
  | some addr =>
    need (addr % 4 == 0) "invalid SPARC target"
    let code := Special.patch p addr live
    let after := queue o.mem (Special.writes (code.1-o.src.bias) 4 code.2)
    return .data (read after a 32)

def jump (cfg : Config) (os : List Image) (o : Image) (r : Request)
    (h : List Runtime.Call) (plan : Option Ifunc.Plan) : Except String Runtime.Action := do
  let t := o.hdr.arch
  let site := o.src.bias+r.row.site
  let dest ← match demand cfg o h site with
    | none => pure none
    | some answer => do
      let some p := plan | throw "missing function"
      pure (some (p.value answer site % limit t))
  if !t.wordJump then return ← specialJump os o r (!eager cfg o) dest
  need (r.row.explicitAddend == 0) "jump addend"
  match dest with
  | none => return .data (encode t (← trampoline o r))
  | some v => return .data (encode t v)

end Relr.Dynamic.Parity
