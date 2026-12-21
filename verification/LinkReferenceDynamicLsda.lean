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

/-- Omitted LPStart denotes the function start. A cleanup can have a
pad with no action. For C++ retain every nonzero entry point into
the shared action table. For Rust check LLVM's negative filter with
a terminated empty exception list. -/
def lsda (lang : Language) (b : ByteArray) (start limit len : Nat) : ResultOf (List Nat × List Bool) := do
  let encoding := bytes b (start+1)
  need (start+2 ≤ limit && bytes b start == 255 && (encoding == 255 || encoding == 0x9b))
    "unsupported LSDA header"
  let handler := encoding == 0x9b
  let (dist,p) ← if handler then uleb b (start+2) limit else pure (0,start+2)
  need (p < limit && bytes b p == 1) "expected ULEB128 call sites"
  let (size,first) ← uleb b (p+1) limit
  let stop := first+size
  need ((size > 0 || (!handler && !lang.rustStd)) && stop ≤ limit) "invalid call-site table size"
  let mut prev := 0
  let mut pos := first
  let mut roots := []
  for _ in [:size/4+1] do
    if pos == stop then break
    let (pc,a) ← uleb b pos stop
    let (range,c) ← uleb b a stop
    let (pad,d) ← uleb b c stop
    let (action,next) ← uleb b d stop
    need (prev ≤ pc && range > 0 && pc+range ≤ len && pad < len &&
      (action == 0 || (pad > 0 && handler && (!lang.rustStd || action == 1 || action == 3))))
      "invalid exception call site"
    prev := pc+range
    pos := next
    if action != 0 then roots := action :: roots
  need (pos == stop && (!lang.rustStd || (!roots.isEmpty) == handler)) "inconsistent exception actions"
  let last := if handler then p+dist else stop
  if handler && lang.rustStd then
    need (stop+8 ≤ last && last ≤ stop+11 && last < limit &&
      number b stop 4 == 0x1007f && number b (stop+4) (last-stop-3) == 0)
      "expected Rust catch and filter actions"
    return (Relr.Store.read (bytes b) start (last-start+1),[])
  need (last ≤ limit) "exception table overrun"
  let terminal ← if handler then do
    let a ← actions b stop last roots
    pure ((List.range' 1 a.types).map (a.terminal b stop))
  else pure []
  return (Relr.Store.read (bytes b) start (last-start),terminal)

end LinkReference.Dynamic.Exceptions
