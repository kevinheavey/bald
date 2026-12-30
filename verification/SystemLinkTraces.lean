import SystemLinkFrames

/-! Tables for stack traces, `.sframe`. A table has a row for each function, with the steps by which its frame changes. A reader
sees one table per file and searches it by address, so a linker joins the tables of the objects, sorts the rows, and leaves out
those of dead code. There are two versions of the format, which can't be mixed. -/
namespace SystemLink.Traces
open Relr.Elf

/-- A loaded table. Old assemblers give it the type of ordinary data. -/
def named (c : Contribution) : Bool := c.name == ".sframe" && c.alloc

/-- What a table says about one function. -/
structure Row where
  /-- Where the field with the start of the function is, and what it holds. -/
  site : Nat
  start : Int
  size : Nat
  /-- How to read the steps: their type, and after how many bytes they repeat. -/
  form : List Nat
  count : Nat
  /-- Position and length of the steps. -/
  first : Nat
  length : Nat
  deriving Repr, Inhabited

structure Table where
  version : Nat
  /-- The processor, and the places in a frame that never change. -/
  abi : List Nat
  /-- Every function keeps a frame pointer. -/
  pointers : Bool
  sorted : Bool
  /-- Version 3 counts from the field with the start, and version 2 can also count from the section. -/
  fields : Bool
  rows : List Row
  /-- Behind the last step. -/
  stop : Nat
  deriving Repr, Inhabited

/-- Bytes of a header, and of a row in the index of each version. -/
def header := 28
def stride (version : Nat) : Nat := if version == 3 then 16 else 20

/-- The end of this many steps from `p` on. Each has a distance in the code, a byte, and the offsets that the byte tells of. -/
def stepsEnd (b : ByteArray) (width stop : Nat) : Nat → Nat → Option Nat
  | 0, p => if p ≤ stop then some p else none
  | n+1, p => do
    guard (p+width < stop)
    let info := bytes b (p+width)
    guard (info/32%4 != 3)
    stepsEnd b width stop n (p+width+1+info/2%16*2^(info/32%4))

def signed (bits v : Nat) : Int := if v < 2^(bits-1) then v else (v : Int)-2^bits

/-- Row number `i` of a table with its index at `index`, and its steps from `steps` to `stop`. -/
def row (m : Machine) (b : ByteArray) (version index steps stop i : Nat) : Option Row := do
  let at_ := index+i*stride version
  let word := fun p n => m.read b p n
  let (first,count,form) ← if version == 3 then do
      let p := steps+word (at_+12) 4
      guard (p+5 ≤ stop)
      pure (p+5,word p 2,[bytes b (p+2),bytes b (p+3),bytes b (p+4)])
    else pure (steps+word (at_+8) 4,word (at_+12) 4,[bytes b (at_+16),bytes b (at_+17)])
  let width ← match form.headD 0 % 16 with
    | 0 => some 1
    | 1 => some 2
    | 2 => some 4
    | _ => none
  let last ← stepsEnd b width stop count first
  let field := if version == 3 then 8 else 4
  return ⟨at_,signed (8*field) (word at_ field),word (at_+field) 4,form,count,first,last-first⟩

/-- The table at `p`, which ends before `room`. -/
def table (m : Machine) (b : ByteArray) (p room : Nat) : Option Table := do
  guard (p+header ≤ room && room ≤ b.size && m.read b p 2 == 0xdee2)
  let version := bytes b (p+2)
  let flags := bytes b (p+3)
  guard (version == 2 || version == 3 && flags/4%2 == 1)
  let word := fun at_ => m.read b (p+at_) 4
  let body := p+header+bytes b (p+7)
  let (index,steps) := (body+word 20,body+word 24)
  let stop := steps+word 16
  guard (stop ≤ room && index+word 8*stride version ≤ steps)
  let rows ← (List.range (word 8)).mapM (row m b version index steps stop)
  return ⟨version,[bytes b (p+4),bytes b (p+5),bytes b (p+6)],flags/2%2 == 1,flags%2 == 1,flags/4%2 == 1,rows,stop⟩

/-- The first byte from `p` on that isn't zero. -/
def skip (b : ByteArray) : Nat → Nat → Nat
  | 0, p => p
  | n+1, p => if bytes b p == 0 then skip b n (p+1) else p

/-- The tables of a section. A partial link by an old linker leaves several, each at a multiple of eight. -/
def tables (m : Machine) (b : ByteArray) : Result (List Table) := go b.size 0
where
  go : Nat → Nat → Result (List Table)
    | 0, _ => return []
    | fuel+1, p => do
      let p := skip b (b.size-p) p
      if b.size ≤ p then return []
      let some t := if p%8 == 0 then table m b p b.size else none | throw "invalid table for stack traces"
      return t::(← go fuel t.stop)

/-- The relocation for the start of a function. -/
def code (m : Machine) (version : Nat) : Option Nat :=
  match m, version with
  | .x86, 2 | .x32, 2 => some 2
  | .x86, 3 => some 24
  | .aarch64, 2 => some 261
  | .aarch64, 3 => some 260
  | .s390, 2 => some 5
  | .s390, 3 => some 23
  | _, _ => none

/-- A row of the output: the row of an input, and its file and section. -/
structure Kept where
  file : Nat
  section_ : Nat
  row : Row
  /-- The function is this symbol of the file, plus a distance. -/
  symbol : Nat
  addend : Int
  deriving Inhabited

structure Joined where
  version : Nat
  abi : List Nat
  pointers : Bool
  rows : List Kept
  deriving Inhabited

/-- The rows of one section whose functions stay. An assembler can leave the relocation of a dead function empty. -/
def keep (m : Machine) (file index : Nat) (f : ObjectFile) (live : Nat → Bool) (t : Table) : Result (List Kept) := do
  let d := f.sections[index]!
  let code := code m t.version
  let rows ← t.rows.mapM fun (r : Row) => (do
    let some q := d.relocs.find? (·.offset == r.site) | throw s!"{f.path}: a row for stack traces has no function"
    if q.code == 0 then return none
    require (some q.code == code && q.less.isNone) s!"{f.path}: unsupported relocation in .sframe"
    let stays := match f.symbols[q.symbol]!.location with
      | .inside n => live n
      | _ => false
    return if stays then some ⟨file,index,r,q.symbol,q.addend⟩ else none : Result (Option Kept))
  return rows.filterMap id

/-- Join the tables of these sections. -/
def join (m : Machine) (files : Array ObjectFile) (live : Nat → Nat → Bool) (sections : List (Nat × Nat)) : Result (Option Joined) := do
  let mut out : Option Joined := none
  for (f,n) in sections do
    let file := files[f]!
    for t in ← (tables m file.sections[n]!.data).mapError fun e => s!"{file.path}: {e}" do
      let old := out.getD ⟨t.version,t.abi,true,[]⟩
      require (old.version == t.version && old.abi == t.abi) s!"{file.path}: its table for stack traces doesn't fit the others"
      out := some {old with pointers := old.pointers && t.pointers, rows := old.rows ++ (← keep m f n file (live f) t)}
  return out

/-- Bytes of a row's steps, with what version 3 has in front of them. -/
def Joined.span (j : Joined) (k : Kept) : Nat := k.row.length + if j.version == 3 then 5 else 0

def Joined.size (j : Joined) : Nat := header+j.rows.length*stride j.version+(j.rows.map j.span).sum

/-- The joined table at address `base`, given the address of each function. The rows are sorted by address. Of those that start
at one address the longest is the last, since a search takes that one. -/
def Joined.encode (j : Joined) (m : Machine) (base : Nat) (files : Array ObjectFile) (start : Kept → Nat) : ByteArray :=
  let le := m.store
  let rows := (j.rows.map fun k => (start k,k)).mergeSort fun a b => a.1 < b.1 || a.1 == b.1 && a.2.row.size ≤ b.2.row.size
  let bare := fun (ns : List Nat) => CoreLink.join (ns.map (le 1))
  let steps := fun (k : Kept) => (if j.version == 3 then le 2 k.row.count ++ bare k.row.form else .empty) ++
    files[k.file]!.sections[k.section_]!.data.extract k.row.first (k.row.first+k.row.length)
  let index := (rows.foldl (init := (([] : List ByteArray),0,0)) fun (out,i,n) (a,k) =>
    let from_ := if j.version == 3 then base+header+i*stride j.version else base
    let one := le (if j.version == 3 then 8 else 4) (((a : Int)-from_) % 2^(if j.version == 3 then 64 else 32)).toNat ++ le 4 k.row.size ++ le 4 n ++
      if j.version == 3 then .empty else le 4 k.row.count ++ bare k.row.form ++ le 2 0
    (one::out,i+1,n+j.span k)).1.reverse
  let total := (j.rows.map j.span).sum
  -- Bit 1 stands for sorted rows, bit 2 for frame pointers everywhere, and bit 4 for distances from the field.
  let flags := 1 + (if j.pointers then 2 else 0) + if j.version == 3 then 4 else 0
  CoreLink.join ([le 2 0xdee2] ++ [bare ([j.version,flags] ++ j.abi ++ [0]),le 4 rows.length,le 4 (rows.map (·.2.row.count)).sum,le 4 total,le 4 0,
    le 4 (rows.length*stride j.version)] ++ index ++ rows.map fun (_,k) => steps k)

end SystemLink.Traces
