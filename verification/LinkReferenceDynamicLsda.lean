import LinkReferenceDynamicExceptionAbi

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

/-- A GCC handler chain occupies pairs of one-byte SLEBs. Filter 1
comes last in memory. Its next displacement, relative to the second
byte of that pair, is -3. The last handler in source order ends with
zero. Each indirect type field is zero before relocation. -/
def chain (b : ByteArray) (stop last action : Nat) : ResultOf Nat := do
  let n := (action+1)/2
  need (0 < n && n < 64 && action == 2*n-1 && stop+6*n ≤ last && last ≤ stop+6*n+3)
    "invalid C++ action table extent"
  need ((List.range n).all fun i => bytes b (stop+2*i) == n-i &&
    bytes b (stop+2*i+1) == (if i == 0 then 0 else 0x7d)) "invalid C++ action chain"
  need (number b (stop+2*n) (last-stop-2*n) == 0) "nonzero input type or padding"
  return n

/-- Omitted LPStart denotes the function start. A cleanup has a pad but
no action. All nonzero GCC actions in a function start one handler chain.
LLVM also emits a negative filter with a terminated empty exception list. -/
def lsda (lang : Language) (b : ByteArray) (start limit len : Nat) : ResultOf (List Nat × Nat) := do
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
  let mut used := 0
  for _ in [:size/4+1] do
    if pos == stop then break
    let (pc,a) ← uleb b pos stop
    let (range,c) ← uleb b a stop
    let (pad,d) ← uleb b c stop
    let (action,next) ← uleb b d stop
    need (prev ≤ pc && range > 0 && pc+range ≤ len && pad < len &&
      (action == 0 || (pad > 0 && handler && (if lang.rustStd then
        action == 1 || action == 3 else used == 0 || used == action))))
      "invalid exception call site"
    prev := pc+range
    pos := next
    if action != 0 then used := action
  need (pos == stop && (!lang.rustStd || (used != 0) == handler)) "inconsistent exception actions"
  let last := if handler then p+dist else stop
  if handler && lang.rustStd then
    need (stop+8 ≤ last && last ≤ stop+11 && last < limit &&
      number b stop 4 == 0x1007f && number b (stop+4) (last-stop-3) == 0)
      "expected Rust catch and filter actions"
    return (Relr.Store.read (bytes b) start (last-start+1),0)
  need (last ≤ limit) "exception table overrun"
  -- GCC can retain the complete type and action table in the cold
  -- partition even if its only calls now propagate to the caller.
  -- In this case the first stored filter gives the chain length.
  let action := if handler && used == 0 then 2*bytes b stop-1 else used
  let count ← if handler then chain b stop last action else pure 0
  return (Relr.Store.read (bytes b) start (last-start),count)

end LinkReference.Dynamic.Exceptions
