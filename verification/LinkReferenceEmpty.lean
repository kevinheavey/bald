import LinkReferenceSequence

/-! Freestanding startup code can name all three arrays unconditionally.
Determine absence after archive extraction and COMDAT selection. Every
selected callback array is a GC root. -/
namespace LinkReference
open LinkObjects LinkPlan LinkResolve Relr.Elf

def SectionBounds.surviving (i : Input) (parts : List Part) (opt : LinkOptions := {}) :=
  let s : Source := ⟨i,parts.map Part.block,[],false,opt.excluded i parts⟩
  selectBy s Part.block parts

namespace EmptyArrays
open LinkArrays

def absent (ps : List Part) (k : Family) :=
  !ps.any fun p => family p.name == some k

def prior (ps : List Part) (k : Family) :=
  ((ps.filter fun p => (family p.name).any fun f => f.rank < k.rank).map Part.size).sum

def initial (ps : List Part) :=
  ps.filter fun p => p.name == LinkReserved.ascii ".init" && startup p.name p.flags

def textParts (ps : List Part) :=
  ps.filter fun p => p.size != 0 && partPermissions p == 5 &&
    (p.name == LinkReserved.ascii ".text" || (LinkReserved.ascii ".text.").isPrefixOf p.name)

/-- With a leading .init, Bald in LLD mode can name the first
byte of .text. Include padding between the startup fragments and
round their end up to the text alignment. -/
def textOffset (ps : List Part) :=
  let align := (textParts ps).foldl (fun n p => max n p.alignment) 1
  Packing.roundTo align (Packing.finish 0 (initial ps) [])

def offset (ps : List Part) (k : Family) : ArrayAnchor → Nat
  | .afterInit => textOffset ps
  | _ => prior ps k

structure Spec where
  family : Family
  stop : Bool
  anchor : ArrayAnchor
  offset : Nat

private theorem valid (k : Family) (stop : Bool) :
    let xs := k.marker stop
    xs ≠ [] ∧ 0 ∉ xs ∧ ∀ x ∈ xs, x < 256 := by
  cases k <;> cases stop <;> decide

def Spec.name (z : Spec) : SymbolName :=
  let h := valid z.family z.stop
  ⟨z.family.marker z.stop,h.1,h.2.1,h.2.2⟩

def candidates (r : Request) (i : Input) (parts : List Part) : List Spec :=
  if r.options.script.isSome then [] else
  let ps := SectionBounds.surviving i parts
  ([Family.preinit,.init,.fini].filter (absent ps)).flatMap fun k =>
    [false,true].map fun stop => ⟨k,stop,r.arrayAnchor,offset ps k r.arrayAnchor⟩

/-- Without a writable load, GNU ld's default script advances to the
read-only page after text. DATA_SEGMENT_ALIGN can use the next page
boundary when the region is empty. Padding to a final eight-byte
word instead preserves the offset of the last read-only byte. -/
def dataPage (ls : List Program) : Nat :=
  let last := ls.foldl (fun n p =>
    let stop := p.segment.vaddr+p.segment.memsz
    max n (if p.flags &&& 1 != 0 then up stop else stop)) 0
  if last % 8 == 0 then up last else last + page

def headerLoad (ps : List Program) :=
  ps.find? fun p => p.segment.kind == 1 && p.segment.offset == 0 && p.segment.filesz ≥ 64

/-- An empty range has no loaded bytes. The ordinary reference and
Bald in LLD mode use the first executable load. LLD also uses the
header address. GNU ld places empty ranges among the callback arrays
at the start of writable data or its corresponding page. -/
def value (programs : List Program) (z : Spec) : Nat :=
  let ls := programs.filter fun p => p.segment.kind == 1
  let base := fun flag => (ls.find? (fun p => p.flags &&& flag != 0)).map (·.segment.vaddr)
  match z.anchor with
  | .code => (base 1).getD 0
  | .afterInit => (base 1).getD 0 + z.offset
  | .header => ((headerLoad ls).map (·.segment.vaddr)).getD 0
  | .data => (base 2).getD (dataPage ls) + z.offset

end EmptyArrays
end LinkReference
