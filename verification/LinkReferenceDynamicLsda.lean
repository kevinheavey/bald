import LinkReferenceDynamicActions

/-! Check the GNU and LLVM LSDA headers, call sites and action records. -/
namespace LinkReference.Dynamic.Exceptions
open LinkObjects Relr.Elf

private def uleb (b : ByteArray) (start limit : Nat) : ResultOf (Nat × Nat) := do
  let mut n := 0
  for i in [:5] do
    need (start+i < limit) "truncated LSDA integer"
    let byte := bytes b (start+i)
    n := n + byte%128 * 128^i
    if byte < 128 then
      need (n < 2^31 && (i == 0 || byte != 0)) "invalid LSDA integer"
      return (n,start+i+1)
  throw "oversize LSDA integer"

structure CallSite where
  pc : Nat
  size : Nat
  pad : Nat
  action : Nat
  deriving DecidableEq

structure Table where
  sites : List CallSite
  start : Nat
  last : Nat
  endPos : Nat
  chain : Option Actions
  deriving DecidableEq

def Table.roots (t : Table) :=
  (t.sites.filterMap fun c => if c.action == 0 then none else some c.action).reverse

/-- Omitted LPStart denotes the function start. A cleanup can have a
pad with no action. For C++ retain every nonzero entry point into
the shared action table. For Rust check LLVM's negative filter with
a terminated empty exception list. -/
def readTable (lang : Language) (b : ByteArray) (start limit len : Nat) : ResultOf Table := do
  let encoding := bytes b (start+1)
  need (start+2 ≤ limit && bytes b start == 255 && (encoding == 255 || encoding == 0x9b))
    "unsupported LSDA header"
  let handler := encoding == 0x9b
  let (dist,p) ← if handler then uleb b (start+2) limit else pure (0,start+2)
  need (p < limit && bytes b p == 1) "expected ULEB128 call sites"
  let (size,first) ← uleb b (p+1) limit
  let stop := first+size
  -- GCC duplicates the C++ actions and type table into a partition
  -- even if every throwing call moved out of it. Check these dormant
  -- records and their relocations below, just like an active table.
  need ((size > 0 || !lang.rustStd) && stop ≤ limit) "invalid call-site table size"
  let mut prev := 0
  let mut pos := first
  let mut sites := []
  for _ in [:size/4+1] do
    if pos == stop then break
    let (pc,a) ← uleb b pos stop
    let (range,c) ← uleb b a stop
    let (pad,d) ← uleb b c stop
    let (action,next) ← uleb b d stop
    need (prev ≤ pc && range > 0 && pc+range ≤ len && pad < len &&
      (action == 0 || (pad > 0 && handler)))
      "invalid exception call site"
    prev := pc+range
    pos := next
    sites := CallSite.mk pc range pad action :: sites
  let last := if handler then p+dist else stop
  let t : Table := ⟨sites.reverse,stop,last,last,none⟩
  need (pos == stop && (!lang.rustStd || (!t.roots.isEmpty) == handler)) "inconsistent exception actions"
  need (last ≤ limit) "exception table overrun"
  if !handler then return t
  let a ← actions b stop last t.roots lang.rustStd
  -- The signed Rust filter -1 names an empty exception specification
  -- whose terminator follows the type array at TType itself.
  let endPos := last + (if a.negative then 1 else 0)
  need (endPos ≤ limit) "truncated Rust exception specification"
  return {t with endPos,chain := some a}

def lsda (lang : Language) (b : ByteArray) (start limit len : Nat) : ResultOf (List Nat × List Bool) := do
  let t ← readTable lang b start limit len
  let terminal := match t.chain with
    | some a => if lang.rustStd then [] else (List.range' 1 a.types).map (a.terminal b t.start)
    | none => []
  return (Relr.Store.read (bytes b) start (t.endPos-start),terminal)

end LinkReference.Dynamic.Exceptions
