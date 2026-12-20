import IndexedList
import DynObject

/-! ELF32 and ELF64 data relocation for a graph of shared objects. Each
image carries its own byte order, version namespace and hash chains. -/
namespace Relr.Dynamic.Portable
open Mapping Elf Store Abi

def uint (b : ByteArray) (be : Bool) (p n : Nat) :=
  value (order be (read (bytes b) p n))

private def tag (ts : Tags) (k : Nat) : Except String Nat := do
  let some n := ts.lookup k | throw s!"missing dynamic tag {k}"
  return n

private def offset (b : ByteArray) (ss : List Segment) (p n : Nat) : Except String Nat := do
  let some off := mapRange ss b.size p n | throw "unmapped ELF data"
  return off

structure Header where
  machine : Nat
  arch : Target
  dir : DynDir

def headerFor (main : Option NameBytes) (s : Source) : Except String Header := do
  let b := s.bytes
  let w := 4 * bytes b 4
  let be := bytes b 5 == 2
  let u := uint b be
  let eh := if w == 4 then 52 else 64
  let ph := if w == 4 then 32 else 56
  need (b.size ≥ eh && number b 0 4 == 0x464c457f && (w == 4 || w == 8) &&
    (be || bytes b 5 == 1) && bytes b 6 == 1 &&
    (u 16 2 == 3 || (main.isSome && u 16 2 == 2 && s.bias == 0)) && u 20 4 == 1 &&
    u (eh-12) 2 == eh) "invalid shared object"
  let machine := u 18 2
  let some t := target machine w be (u (eh-16) 4) | throw "unsupported ABI"
  let start := u (24+w) w
  let count := u (eh-8) 2
  need (u (eh-10) 2 == ph && start ≥ eh && count < 65535 &&
    start+ph*count ≤ b.size) "invalid program headers"
  let ss : List Segment := (List.range count).map fun i =>
    let p := start+i*ph
    ⟨u p 4,u (p+w) w,u (p+2*w) w,u (p+4*w) w,u (p+5*w) w⟩
  need (layoutOk ss b.size && ss.all (fun x => x.kind != 1 ||
    s.bias+x.vaddr+x.memsz ≤ limit t)) "invalid load layout"
  let [d] := ss.filter (·.kind == 2) | throw "expected PT_DYNAMIC"
  need (d.filesz % (2*w) == 0 && d.filesz ≤ d.memsz &&
    mapRange ss b.size d.vaddr d.filesz == some d.offset) "invalid dynamic mapping"
  let pairs := (List.range (d.filesz / (2*w))).map fun i =>
    (u (d.offset+2*w*i) w, u (d.offset+2*w*i+w) w)
  let ts := pairs.takeWhile (·.1 != 0)
  need (ts.length < pairs.length && decide (Dir.singletons ts).Nodup) "invalid dynamic tags"
  let addr ← tag ts 5
  let len ← tag ts 10
  let off ← offset b ss addr len
  need (len > 0 && bytes b off == 0 && bytes b (off+len-1) == 0) "invalid DT_STRTAB"
  let strs := Elf.Table.mk addr off len
  let name ← match ts.lookup 14,main with
    | some n,_ => Dir.library b strs n
    | none,some n => do
      need (!n.isEmpty) "empty executable identity"
      pure n
    | none,none => throw "missing SONAME"
  let needed ← (Dir.offsets ts).mapM (Dir.library b strs)
  return ⟨machine,t,ss,d,ts,strs,name,needed⟩

def header := headerFor none

private def sysv (b : ByteArray) (h : Header) : Except String HashIndex.Table := do
  let u := uint b h.arch.be
  -- The S/390 ELF64 ABI uses 64-bit SysV hash words.
  let w := if h.machine == 22 then 8 else 4
  let addr ← tag h.dir.ts 4
  let off ← offset b h.dir.ss addr (2*w)
  let n := u off w
  let count := u (off+w) w
  need (n > 0 && count > 0) "invalid hash dimensions"
  let start ← offset b h.dir.ss addr (w*(2+n+count))
  let words := fun p k => ((List.range k).map fun i => u (p+w*i) w).toArray
  let base := start+w*(2+n)
  need (u base w == 0) "invalid hash sentinel"
  return ⟨.sysv,words (start+2*w) n,1,words (base+w) (count-1)⟩

/-- A GNU chain terminator does not measure the extent of .dynsym.
Use the section matching DT_SYMTAB when DT_HASH is absent. -/
private def sectionCount (b : ByteArray) (h : Header) : Except String Nat := do
  let w := h.arch.width
  let u := uint b h.arch.be
  let eh := if w == 4 then 52 else 64
  let sh := if w == 4 then 40 else 64
  let n := u (eh-4) 2
  let start := u (24+2*w) w
  need (start ≥ eh && u (eh-6) 2 == sh && start+n*sh ≤ b.size)
    "invalid section directory"
  let [p] := ((List.range n).map fun i => start+i*sh).filter (fun p => u (p+4) 4 == 11)
    | throw "expected one SHT_DYNSYM"
  let addr ← tag h.dir.ts 6
  let size := u (p+8+3*w) w
  let stride := if w == 4 then 16 else 24
  need (size > 0 && size % stride == 0 && u (p+sh-w) w == stride &&
    u (p+8+w) w == addr && mapRange h.dir.ss b.size addr size == some (u (p+8+2*w) w))
    "SHT_DYNSYM disagrees with dynamic symbol table"
  return size / stride

private def gnu (b : ByteArray) (h : Header) (addr count : Nat) :
    Except String (HashIndex.Table × (NameBytes → Bool)) := do
  let w := h.arch.width
  let u := uint b h.arch.be
  let off ← offset b h.dir.ss addr 16
  let n := u off 4
  let first := u (off+4) 4
  let size := u (off+8) 4
  let shift := u (off+12) 4
  need (n > 0 && first > 0 && first ≤ count && size > 0 &&
    size &&& (size-1) == 0 && shift < 32) "invalid GNU hash dimensions"
  let len := 16+size*w+n*4
  let start ← offset b h.dir.ss addr len
  let words := fun p k width => ((List.range k).map fun i => u (p+i*width) width).toArray
  let bloom := words (start+16) size w
  let heads := words (start+16+size*w) n 4
  let gate := fun name =>
    let bits := w*8
    let hash := HashIndex.gnuHash name
    let mask := bloom.getD (hash/bits % size) 0
    mask.testBit (hash%bits) && mask.testBit ((hash >>> shift)%bits)
  -- DynHash uses 64-bit bloom words. At 32 bits the exact physical
  -- test is performed by gate and proved below for every export. The
  -- shared chain checker receives a conservative 64-bit filter.
  let form := HashIndex.Format.gnu (if w == 8 then bloom else #[2^64-1]) shift
  if heads.all (· == 0) then return (⟨form,heads,count,#[]⟩,gate)
  let length := count-first
  let base ← offset b h.dir.ss addr (len+4*length)
  return (⟨form,heads,first,words (base+len) length 4⟩,gate)

open VersionTable

private def linked (b : ByteArray) (h : Header) (addr n stride : Nat) :
    Except String (List (Nat × Nat)) := do
  need (0 < n && n < 0x8000 && n*stride ≤ b.size) "invalid version count"
  let mut out := []
  let mut cur := addr
  for i in [0:n] do
    let p ← offset b h.dir.ss cur stride
    let delta := uint b h.arch.be (p+stride-4) 4
    need (if i+1 == n then delta == 0 else decide (stride ≤ delta)) "invalid version link"
    out := (cur,p) :: out
    cur := cur+delta
  return out.reverse

private def aliases (b : ByteArray) (h : Header) (defn : Bool) : Except String (List Alias) := do
  let u := uint b h.arch.be
  let nameAt := Dir.library b h.dir.strs
  let key := if defn then 0x6ffffffc else 0x6ffffffe
  let ts := h.dir.ts
  if (ts.lookup key).isNone && (ts.lookup (key+1)).isNone then return []
  let stride := if defn then 20 else 16
  let entries ← linked b h (← tag ts key) (← tag ts (key+1)) stride
  let mut out := []
  for (addr,p) in entries do
    let delta := u (p+stride-8) 4
    need (u p 2 == 1 && delta ≥ stride) "invalid version header"
    if defn then
      let aux ← linked b h (addr+delta) (u (p+6) 2) 8
      let name :: parents ← aux.mapM (fun a => nameAt (u a.2 4)) | throw "missing version name"
      let k := u (p+4) 2
      let flags := u (p+2) 2
      need (VersionTable.hash name == u (p+8) 4 && flags < 4) "invalid version definition"
      if flags % 2 == 1 then
        need (k == 1 && parents.isEmpty) "invalid base version"
      else
        out := ⟨k,name,none,flags == 2,addr,0,false,parents⟩ :: out
    else
      let provider ← nameAt (u (p+4) 4)
      let aux ← linked b h (addr+delta) (u (p+2) 2) 16
      for (j,(_,a)) in aux.indexed do
        let name ← nameAt (u (a+8) 4)
        let k := u (a+6) 2
        let flags := u (a+4) 2
        need (VersionTable.hash name == u a 4 && (flags == 0 || flags == 2)) "invalid version need"
        out := ⟨k % 0x8000,name,some provider,flags == 2,addr,j,k ≥ 0x8000,[]⟩ :: out
  return out.reverse

structure Slots where
  pool : List Alias
  words : List Nat
  checked : valid pool
  covered : words.all (allowed pool)

def Slots.render (s : Slots) : Versions :=
  let indices := fun (p : Nat → Bool) => (s.words.indexed.filter fun a => p a.2).map Prod.fst
  ⟨s.words.map (VersionTable.binding s.pool),
    s.pool.filterMap (fun a => if a.provider.isNone then some a.name else none),
    needs s.pool false,indices (· == 0),needs s.pool true,
    indices (fun i => i % 0x8000 == 2),indices (· == 0x8001)⟩

theorem version_exact (s : Slots) {i w : Nat} (input : s.words[i]? = some w) :
    s.render.entries[i]? = some (VersionTable.binding s.pool w) ∧
    (w ≤ 1 ∨ w = 0x8001 ∨ ∃ v, VersionTable.binding s.pool w = some v) := by
  have ok := List.all_eq_true.mp s.covered w (List.mem_iff_getElem?.mpr ⟨i,input⟩)
  constructor
  · simp [Slots.render,input]
  · simpa [allowed,or_assoc,Option.isSome_iff_exists] using ok

def readSlots (b : ByteArray) (h : Header) (count : Nat) : Except String Slots := do
  let pool := (← aliases b h true) ++ (← aliases b h false)
  let words ← match h.dir.ts.lookup 0x6ffffff0 with
    | none => do
      need pool.isEmpty "missing DT_VERSYM"
      pure ((List.range count).map fun i => if i == 0 then 0 else 1)
    | some addr => do
      let off ← offset b h.dir.ss addr (2*count)
      pure ((List.range count).map fun i => uint b h.arch.be (off+2*i) 2)
  if ok : valid pool then
    if all : words.all (allowed pool) then return ⟨pool,words,ok,all⟩
  throw "duplicate, cyclic or missing version alias"

private def resident (h : Header) (p size : Nat) :=
  h.dir.ss.any fun x => x.kind == 1 && x.vaddr ≤ p && p+size ≤ x.vaddr+x.memsz

def readSymbolsFor (mixed : Bool) (s : Source) (h : Header) (count : Nat) (v : Versions) :
    Except String (List DynSym) := do
  let b := s.bytes
  let w := h.arch.width
  let u := uint b h.arch.be
  let stride := if w == 4 then 16 else 24
  need ((← tag h.dir.ts 11) == stride) "invalid DT_SYMENT"
  let base ← offset b h.dir.ss (← tag h.dir.ts 6) (stride*count)
  (List.range count).mapM fun i => do
    let p := base+i*stride
    let info := p + (if w == 4 then 12 else 4)
    let attr := u info 1
    let vis := u (info+1) 1 % 4
    let idx := u (info+2) 2
    let val := u (p+w) w
    let name ← Dir.nameAt b h.dir.strs (u p 4)
    let ver := v.entries[i]?.join
    if i == 0 then
      need (u p stride == 0) "nonempty null symbol"
    else
      need (attr / 16 ≤ 2 && (attr % 16 ≤ 2 || (mixed && [6,10].contains (attr % 16)))) "unsupported dynamic symbol"
      if idx == 0 then
        -- Non-PIE executables may publish a canonical function PLT
        -- address on an undefined import. The symbol remains undefined.
        let canonical := mixed && s.pathName.isSome && attr % 16 == 2 && resident h val 1
        need (!name.isEmpty && (val == 0 || canonical) && vis == 0 && attr ≥ 16 &&
          (ver.all (·.provider.isSome)) && (!v.locals.contains i || attr / 16 == 2))
          "invalid import"
      else
        let tls := attr % 16 == 6
        let within := if tls then h.dir.ss.any (fun t => t.kind == 7 && val < t.memsz &&
            val + u (p+2*w) w ≤ t.memsz)
          else resident h val 1
        -- A COPY destination in the main image can have a VERNEED index.
        need (((mixed && s.pathName.isSome && attr % 16 == 1) || ver.all (·.provider.isNone)) &&
          ((idx == 0xfff1 && !tls) || (idx < 0xff00 && within))) "invalid definition"
    return ⟨name,attr,vis,idx,val⟩

def readSymbols := readSymbolsFor false

def wire (s : Source) (t : Target) (symbols : List Symbol) (p : Nat) : Row :=
  let w := t.width
  let u := uint s.bytes t.be
  let unit := if w == 4 then 256 else 2^32
  let info := u (p+w) w
  let idx := info / unit
  ⟨u p w,info % unit,if idx == 0 then none else symbols[idx]?,
    if t.rel then 0 else u (p+2*w) w⟩

def stride (t : Target) := if t.rel then 2*t.width else 3*t.width

structure Span where
  base : Nat
  size : Nat
  relCount : Nat

def span (s : Source) (h : Header) (plt : Bool) : Except String Span := do
  let t := h.arch
  let ts := h.dir.ts
  let form := if t.rel then 17 else 7
  let key := if plt then 23 else form
  let sizeKey := if plt then 2 else form+1
  let count := if plt then 0 else (ts.lookup (if t.rel then 0x6ffffffa else 0x6ffffff9)).getD 0
  if (ts.lookup key).isNone then
    need ((ts.lookup sizeKey).isNone && count == 0 && (!plt || (ts.lookup 20).isNone))
      "missing relocation table"
    return ⟨0,0,0⟩
  let size ← tag ts sizeKey
  if plt then
    need ((← tag ts 20) == form) "invalid DT_PLTREL"
  else
    need ((← tag ts (form+2)) == stride t) "invalid relocation stride"
  need (size % stride t == 0 && count ≤ size / stride t) "invalid relocation length"
  let base ← offset s.bytes h.dir.ss (← tag ts key) size
  return ⟨base,size,count⟩

def readRows (s : Source) (h : Header) (symbols : List Symbol) (plt special : Bool) :
    Except String (List Row) := do
  let t := h.arch
  let table ← span s h plt
  let rows := (List.range (table.size / stride t)).map fun i =>
    wire s t symbols (table.base + i*stride t)
  need (rows.indexed.all (fun (i,r) =>
    let idx := uint s.bytes t.be (table.base+i*stride t+t.width) t.width /
      (if t.width == 4 then 256 else 2^32)
    match classify {t with wordJump := t.wordJump || (plt && special)} r.raw with
    | none => false
    | some k => (k == .jump) == plt && (i ≥ table.relCount || k == .relative) &&
        resident h r.site t.width && (idx == 0) == (k == .relative) &&
        (idx == 0 || r.ref.isSome))) "invalid relocation opcode, table, site or symbol"
  return rows

structure Image where
  src : Source
  hdr : Header
  raw : List DynSym
  slots : Slots
  index : HashIndex.Table
  gate : NameBytes → Bool
  rows : List Row
  plt : List Row
  hashed : index.valid (raw.map DynSym.name)
    (publicIndices (symbolsOf src hdr.dir slots.render raw))
  bloom : (publicIndices (symbolsOf src hdr.dir slots.render raw)).all
    (fun i => ((raw.map DynSym.name)[i]?).any gate)
  separated : rows.Pairwise (apart hdr.arch)

def Image.node (o : Image) : Node := ⟨o.hdr.dir.soname,o.hdr.dir.needed⟩
def Image.symbols (o : Image) := symbolsOf o.src o.hdr.dir o.slots.render o.raw
def Image.mem (o : Image) := memory o.src o.hdr.dir
def Image.walk (o : Image) :=
  (List.range o.index.heads.size).flatMap fun j => (o.index.path j).getD []

def Image.exports (o : Image) :=
  (o.walk.filter fun i => decide (i ∈ publicIndices o.symbols)).filterMap fun i => o.symbols[i]?

def Image.candidates (o : Image) (n : NameBytes) :=
  if o.gate n then o.index.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n
  else []

theorem bloom_exact (o : Image) (n : NameBytes) :
    o.candidates n = o.index.candidates (o.raw.map DynSym.name) (publicIndices o.symbols) n := by
  unfold Image.candidates
  split
  · rfl
  · rename_i miss
    symm
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i mem
    obtain ⟨pub,eq⟩ := (HashIndex.candidates_exact o.hashed n i).mp mem
    have hit := List.all_eq_true.mp o.bloom i pub
    simp [eq,miss] at hit

theorem hash_order (o : Image) (n : NameBytes) :
    let names := o.raw.map DynSym.name
    let pub := publicIndices o.symbols
    let candidates := o.candidates n
    o.walk.filter (fun i => decide (names[i]? = some n) && decide (i ∈ pub)) = candidates ∧
    ∀ i, i ∈ candidates ↔ i ∈ pub ∧ names[i]? = some n :=
  by
    dsimp only
    rw [bloom_exact]
    exact ⟨HashIndex.chain_order o.hashed n, HashIndex.candidates_exact o.hashed n⟩

private instance (t : Target) (a b : Row) : Decidable (apart t a b) := by
  unfold Abi.apart
  infer_instance

def extent (s : Source) (h : Header) :
    Except String (Option HashIndex.Table × Nat) := do
  let primary ← if (h.dir.ts.lookup 4).isSome then do
      pure (some (← sysv s.bytes h))
    else pure none
  let count ← match primary with
    | some table => pure table.limit
    | none => sectionCount s.bytes h
  return (primary,count)

def readIndex (s : Source) (h : Header) (primary : Option HashIndex.Table)
    (count : Nat) (raw : List DynSym) (syms : List Symbol) :
    Except String (HashIndex.Table × (NameBytes → Bool)) := do
  match h.dir.ts.lookup 0x6ffffef5, primary with
    | some p, _ => do
      need (primary.all fun table => table.valid (raw.map DynSym.name) (publicIndices syms))
        "invalid secondary SysV chain"
      gnu s.bytes h p count
    | none, some table => pure (table,fun _ => true)
    | none, none => throw "missing dynamic index"

def parseWith (special : Bool) (s : Source) : Except String Image := do
  let h ← header s
  let keys := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,
    32,33,0x6ffffef5,0x6ffffff0,0x6ffffff9,0x6ffffffa,0x6ffffffb,0x6ffffffc,0x6ffffffd,0x6ffffffe,0x6fffffff]
  let wrong := if h.arch.rel then [7,8,9,0x6ffffff9] else [17,18,19,0x6ffffffa]
  need (h.dir.ts.all fun t => (keys.contains t.1 && !wrong.contains t.1) ||
    (h.machine == 21 && t.1 == 0x70000000)) "unsupported dynamic tag"
  let (primary,count) ← extent s h
  let slots ← readSlots s.bytes h count
  let raw ← readSymbols s h count slots.render
  let syms := symbolsOf s h.dir slots.render raw
  let (idx,gate) ← readIndex s h primary count raw syms
  let ordinary ← readRows s h syms false false
  let plt ← readRows s h syms true special
  let defer := special && !h.arch.wordJump
  let rows := ordinary ++ (if defer then [] else plt)
  if ok : idx.valid (raw.map DynSym.name) (publicIndices syms) then
    if bloom : (publicIndices syms).all (fun i => ((raw.map DynSym.name)[i]?).any gate) then
      if dis : rows.Pairwise (apart h.arch) then
        return ⟨s,h,raw,slots,idx,gate,rows,if defer then plt else [],ok,bloom,dis⟩
      throw "overlapping relocation writes"
    throw "missing GNU hash bloom bit"
  throw "invalid hash chain"

def ordered (images : List Image) (names : List NameBytes) :=
  names.flatMap fun id => images.filter fun o => o.node.soname == id

def provides (images : List Image) (req : NameBytes × NameBytes) :=
  images.any fun o => o.node.soname == req.1 && o.slots.render.definitions.contains req.2

def compatible (r o : Image) :=
  o.hdr.arch == r.hdr.arch && o.hdr.machine == r.hdr.machine

def separate (o p : Image) :=
  o.node.soname == p.node.soname || o.hdr.dir.ss.all fun a =>
    a.kind != 1 || p.hdr.dir.ss.all fun b =>
      b.kind != 1 || o.src.bias+a.vaddr+a.memsz ≤ p.src.bias+b.vaddr ||
        p.src.bias+b.vaddr+b.memsz ≤ o.src.bias+a.vaddr

def validGroup (r : Image) (xs : List Image) (names : List NameBytes) :=
  decide (xs.map (fun o => o.node.soname) = names) && xs.all fun o =>
    compatible r o && xs.all (separate o) && o.slots.render.requirements.all (provides xs)

def relocate (scope : List Symbol) (o : Image) : Except String (Image × File) := do
  let some out := o.rows.foldlM (applyRow o.hdr.arch false scope o.src.bias) o.mem
    | throw "unresolved symbol or invalid relocation"
  return (o,out)

def loadWith (special : Bool) (root : Source) (libs : List Source) : Except String (List (Image × File)) := do
  let r ← parseWith special root
  let pool ← libs.mapM (parseWith special)
  let names ← discover r.node (pool.map Image.node)
  let xs := ordered (r::pool) names
  need (validGroup r xs names) "ABI, address range or version requirement mismatch"
  xs.mapM (relocate (xs.flatMap Image.exports))

def Correct (scope : List Symbol) (o : Image) (out : File) : Prop :=
  let t := o.hdr.arch
  (∀ r ∈ o.rows, ∃ k, Code t r.raw k ∧
    Equation t false scope o.src.bias o.mem r (word t out r.site) k) ∧
  (∀ p, (∀ r ∈ o.rows, p < r.site ∨ r.site + t.width ≤ p) → out p = o.mem p)

private theorem bound {α β : Type} {p : Except String α} {k : α → Except String β} {x : β}
    (h : (p >>= k) = .ok x) : ∃ y, p = .ok y ∧ k y = .ok x := by
  cases p with
  | error => cases h
  | ok y => exact ⟨y,rfl,h⟩

private theorem executed {scope : List Symbol} {xs : List Image} {out : List (Image × File)}
    (ok : xs.mapM (relocate scope) = .ok out) :
    out.map Prod.fst = xs ∧ ∀ entry ∈ out, Correct scope entry.1 entry.2 := by
  induction xs generalizing out with
  | nil =>
    change Except.ok [] = _ at ok
    cases ok
    simp
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨pair,h,ok⟩ := bound ok
    obtain ⟨rest,hrest,ok⟩ := bound ok
    change Except.ok (pair :: rest) = _ at ok
    cases ok
    obtain ⟨eq,good⟩ := ih hrest
    unfold relocate at h
    split at h
    · rename_i mem applied
      change Except.ok (a,mem) = _ at h
      cases h
      exact ⟨by simp [eq],List.forall_mem_cons.mpr ⟨table_exact a.separated applied,good⟩⟩
    · contradiction

/-- Discovery, version requirements, per-target relocation equations and
the byte frame for every image returned by the byte-level loader. -/
theorem loadWith_sound {special : Bool} {root : Source} {libs : List Source} {out : List (Image × File)}
    (ok : loadWith special root libs = .ok out) :
    ∃ r pool names, parseWith special root = .ok r ∧ libs.mapM (parseWith special) = .ok pool ∧
      Discovery r.node (pool.map Image.node) names ∧
      out.map Prod.fst = ordered (r::pool) names ∧
      (out.map fun p => p.1.node.soname) = names ∧
      (∀ o ∈ out.map Prod.fst, compatible r o ∧
        (∀ p ∈ out.map Prod.fst, separate o p) ∧
        ∀ req ∈ o.slots.render.requirements, ∃ provider ∈ out.map Prod.fst,
          provider.node.soname = req.1 ∧ req.2 ∈ provider.slots.render.definitions) ∧
      ∀ entry ∈ out, Correct ((out.map Prod.fst).flatMap Image.exports) entry.1 entry.2 := by
  unfold loadWith at ok
  obtain ⟨r,hr,ok⟩ := bound ok
  obtain ⟨pool,hp,ok⟩ := bound ok
  obtain ⟨names,hd,ok⟩ := bound ok
  dsimp only at ok
  obtain ⟨_,check,ok⟩ := bound ok
  unfold need at check
  split at check <;> try contradiction
  rename_i passed
  obtain ⟨eq,all⟩ := (Bool.and_eq_true _ _).mp passed
  obtain ⟨order,correct⟩ := executed ok
  refine ⟨r,pool,names,hr,hp,discover_sound hd,order,?_,?_,?_⟩
  · rw [← order] at eq
    simpa [List.map_map,Function.comp_def] using eq
  · rw [order]
    simpa [List.all_eq_true,provides,List.any_eq_true,and_assoc] using all
  · rw [order]
    exact correct

abbrev parse := parseWith false
abbrev load := loadWith false

theorem load_sound {root : Source} {libs : List Source} {out : List (Image × File)}
    (ok : load root libs = .ok out) :
    ∃ r pool names, parse root = .ok r ∧ libs.mapM parse = .ok pool ∧
      Discovery r.node (pool.map Image.node) names ∧
      out.map Prod.fst = ordered (r::pool) names ∧
      (out.map fun p => p.1.node.soname) = names ∧
      (∀ o ∈ out.map Prod.fst, compatible r o ∧
        (∀ p ∈ out.map Prod.fst, separate o p) ∧
        ∀ req ∈ o.slots.render.requirements, ∃ provider ∈ out.map Prod.fst,
          provider.node.soname = req.1 ∧ req.2 ∈ provider.slots.render.definitions) ∧
      ∀ entry ∈ out, Correct ((out.map Prod.fst).flatMap Image.exports) entry.1 entry.2 :=
  loadWith_sound ok

structure Origin (special : Bool) (s : Source) (o : Image) : Prop where
  same : o.src = s
  decoded : header s = .ok o.hdr
  symbols : ∃ count, readSlots s.bytes o.hdr count = .ok o.slots ∧
    readSymbols s o.hdr count o.slots.render = .ok o.raw
  records : ∃ ordinary plt, readRows s o.hdr o.symbols false false = .ok ordinary ∧
    readRows s o.hdr o.symbols true special = .ok plt ∧
    o.rows = ordinary ++ (if special && !o.hdr.arch.wordJump then [] else plt) ∧
    o.plt = (if special && !o.hdr.arch.wordJump then plt else [])

theorem parse_origin {special : Bool} {s : Source} {o : Image}
    (ok : parseWith special s = .ok o) : Origin special s o := by
  unfold parseWith at ok
  obtain ⟨h,hd,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  obtain ⟨⟨_,count⟩,_,ok⟩ := bound ok
  obtain ⟨slots,sv,ok⟩ := bound ok
  obtain ⟨raw,sy,ok⟩ := bound ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := bound ok
  obtain ⟨ordinary,rr,ok⟩ := bound ok
  obtain ⟨plt,pr,ok⟩ := bound ok
  dsimp only at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  all_goals
    split at ok <;> try contradiction
    rename_i defer dis
    simp only [pure,Except.pure,Except.ok.injEq] at ok
    subst o
    refine ⟨rfl,hd,⟨count,sv,sy⟩,⟨ordinary,plt,rr,pr,?_,?_⟩⟩ <;> simp [defer]

private theorem source_mem {special : Bool} {libs : List Source} {pool : List Image}
    {o : Image} (parsed : libs.mapM (parseWith special) = .ok pool) (h : o ∈ pool) :
    ∃ s ∈ libs, Origin special s o := by
  induction libs generalizing pool with
  | nil =>
    change Except.ok [] = _ at parsed
    cases parsed
    contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at parsed
    obtain ⟨first,hf,ok⟩ := bound parsed
    obtain ⟨rest,hr,ok⟩ := bound ok
    change Except.ok (first :: rest) = _ at ok
    cases ok
    rcases List.mem_cons.mp h with e|tail
    · subst first
      exact ⟨a,by simp,parse_origin hf⟩
    · obtain ⟨s,hs,origin⟩ := ih hr tail
      exact ⟨s,List.mem_cons_of_mem _ hs,origin⟩

theorem load_origin {special : Bool} {root : Source} {libs : List Source}
    {out : List (Image × File)} (ok : loadWith special root libs = .ok out)
    {entry : Image × File} (h : entry ∈ out) :
    ∃ s ∈ root::libs, Origin special s entry.1 := by
  obtain ⟨r,pool,names,hr,hp,_,eq,_⟩ := loadWith_sound ok
  have mem : entry.1 ∈ ordered (r::pool) names := by
    rw [← eq]
    exact List.mem_map_of_mem (f := Prod.fst) h
  obtain ⟨_,_,belongs⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp (List.mem_filter.mp belongs).1 with e|tail
  · subst r
    exact ⟨root,by simp,parse_origin hr⟩
  · obtain ⟨s,hs,origin⟩ := source_mem hp tail
    exact ⟨s,List.mem_cons_of_mem _ hs,origin⟩

/-- Every mapped entry occurs exactly once in file order. A nonzero
symbol index selects the same ordinal used by the version table. -/
theorem rows_exact {s : Source} {h : Header} {syms : List Symbol} {plt special : Bool}
    {rows : List Row} (ok : readRows s h syms plt special = .ok rows) :
    ∃ table, span s h plt = .ok table ∧ rows =
      (List.range (table.size / stride h.arch)).map fun i =>
        wire s h.arch syms (table.base + i*stride h.arch) := by
  unfold readRows at ok
  obtain ⟨table,hs,ok⟩ := bound ok
  obtain ⟨_,_,ok⟩ := bound ok
  exact ⟨table,hs,(Except.ok.inj ok).symm⟩

/-- Ordinary and deferred rows in a successful group have a physical
origin at a valid index in a mapped relocation table of that source. -/
theorem load_wire {special : Bool} {root : Source} {libs : List Source}
    {out : List (Image × File)} (ok : loadWith special root libs = .ok out)
    {entry : Image × File} (h : entry ∈ out)
    {r : Row} (mem : r ∈ entry.1.rows ++ entry.1.plt) :
    ∃ s ∈ root::libs, ∃ plt table i, span s entry.1.hdr plt = .ok table ∧
      i < table.size / stride entry.1.hdr.arch ∧
      wire s entry.1.hdr.arch entry.1.symbols (table.base+i*stride entry.1.hdr.arch) = r := by
  obtain ⟨s,hs,origin⟩ := load_origin ok h
  obtain ⟨ordinary,jumps,hr,hj,e1,e2⟩ := origin.records
  obtain ⟨a,ha,ra⟩ := rows_exact hr
  obtain ⟨b,hb,rb⟩ := rows_exact hj
  rw [e1,e2] at mem
  have both : r ∈ ordinary ++ jumps := by split at mem <;> simpa using mem
  rw [ra,rb] at both
  refine ⟨s,hs,?_⟩
  rcases List.mem_append.mp both with m|m
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp m
    exact ⟨false,a,i,ha,List.mem_range.mp hi,eq⟩
  · obtain ⟨i,hi,eq⟩ := List.mem_map.mp m
    exact ⟨true,b,i,hb,List.mem_range.mp hi,eq⟩

end Relr.Dynamic.Portable
