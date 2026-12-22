import PeLinkRuntimeMemory

/-! Just enough of the PE headers to find the runtime tables. The image
checker of stream 15 will supply the same facts from a checked `View`. -/
namespace PeLink
open CoreLink

/-- The fields that the loader rebases, by page. -/
private def blocks (m : Memory) (stop : Nat) : Nat → Nat → Std.HashSet Nat → Result (Std.HashSet Nat)
  | 0, _, _ => .error "too many base relocation blocks"
  | fuel+1, p, found => do
    if p = stop then return found
    let page ← m.number p 4
    let size ← m.number (p+4) 4
    require (8 ≤ size && size % 4 == 0 && p+size ≤ stop) "invalid base relocation block"
    let mut found := found
    for i in [0:(size-8)/2] do
      let e ← m.number (p+8+2*i) 2
      let kind := e/4096
      if kind != 0 then
        require (kind == if m.width = 4 then 3 else 10) s!"unsupported base relocation type {kind}"
        found := found.insert (page+e%4096)
    blocks m stop fuel (p+size) found

def Memory.read (b : ByteArray) : Result Memory := do
  require ((← field b 0 2) == 0x5a4d) "not a PE file"
  let p ← field b 0x3c 4
  require ((← field b p 4) == 0x4550) "not a PE file"
  let machine ← match ← field b (p+4) 2 with
    | 0x14c => pure .i386
    | 0x8664 => pure .x64
    | 0xaa64 => pure .arm64
    | n => throw s!"unsupported machine {n}"
  let count ← field b (p+6) 2
  let optional ← field b (p+20) 2
  let stripped := (← field b (p+22) 2) % 2 == 1
  let o := p+24
  let small := machine == Machine.i386
  require ((← field b o 2) == if small then 0x10b else 0x20b) "optional header does not suit the machine"
  let base ← if small then field b (o+28) 4 else field b (o+24) 8
  let size ← field b (o+56) 4
  let headers ← field b (o+60) 4
  let tail := o+if small then 92 else 108
  let directories ← (Array.range (min 16 (← field b tail 4))).mapM fun i =>
    return (← field b (tail+4+8*i) 4,← field b (tail+8+8*i) 4)
  require (headers ≤ b.size) "truncated headers"
  let mut regions : Array Region := #[⟨"",0,headers,0,headers,true,false,false⟩]
  let mut last := headers
  for i in [0:count] do
    let s := o+optional+40*i
    let raw ← field b (s+16) 4
    let start ← field b (s+20) 4
    let address ← field b (s+12) 4
    let memory ← field b (s+8) 4
    let memory := if memory == 0 then raw else memory
    let flags ← field b (s+36) 4
    require (last ≤ address && address+memory ≤ size) "overlapping sections"
    require (raw == 0 || start+raw ≤ b.size) "truncated section"
    last := address+memory
    regions := regions.push ⟨text b s 8,address,memory,start,raw,flags.testBit 30,flags.testBit 31,flags.testBit 29⟩
  let m : Memory := {bytes := b, machine, base, size, regions, directories, movable := !stripped, rebased := {}}
  match m.directory 5 with
  | none => return m
  | some (a,n) => return {m with rebased := ← blocks m (a+n) (n/8+1) a {}}

end PeLink
