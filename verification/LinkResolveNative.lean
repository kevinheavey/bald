import IndexedList
import LinkResolveSections
import LinkResolveVisibility

/-! Generate the assembly *and* expected results from each input, before linking. -/
namespace LinkResolve.Native

def names (ns : List Nat) := String.intercalate " " (ns.map toString)

def emit (o : Object) (kind : String) (idx : Nat) : IO Unit := do
  IO.println s!"@obj {kind}"
  IO.println s!".text\n.globl m{idx}\nm{idx}:"
  if idx = 0 then IO.println ".globl _start\n_start:"
  for r in o.refs do
    if r.weak then IO.println s!".weak s{r.key}"
    IO.println s!".quad s{r.key}"
  for d in o.defs do
    match o.groups.find? (fun g => g.sections.contains d.sectionId) with
    | some g =>
      IO.println s!".section .data.sec{d.sectionId},\"awG\",@progbits,g{g.signature},comdat"
    | none => IO.println ".data"
    IO.println s!".{if d.weak then "weak" else "globl"} s{d.key}\ns{d.key}: .quad {d.value}"

def emitStatic (i : Input) : IO Unit := do
  let os := i.regular ++ i.archive
  for o in os, idx in [:os.length] do
    emit o (if idx < i.regular.length then "regular" else "archive") idx
  if valid i then
    let ids := (List.range os.length).filter fun n => (os[n]?).any fun o => (select i).contains o
    let values := (i.regular.head?.map Object.refs |>.getD []).map fun r => address i r.key
    IO.println s!"@link static {names ids} / {names values}"
  else IO.println (if candidates i 1 = [] then "@link undefined" else "@link duplicate")

def provider (idx : Nat) (weak : Bool) : Object :=
  ⟨[], [⟨1, idx, 10 + idx, if weak then 2 else 1, 0, 0, none⟩], [], none, [], [], [], [],{}⟩

def group (idx : Nat) (weak : Bool) : Object :=
  ⟨[⟨7, [idx, idx+1]⟩], [⟨1, idx, 20 + idx, if weak then 2 else 1, 0, 0, none⟩, ⟨2, idx+1, 40 + idx, 1, 0, 0, none⟩], [], none, [], [], [], [],{}⟩

def root (weak : Bool) : Object := ⟨[], [], [⟨1, weak⟩], none, [], [], [], [],{}⟩

def bools := [false, true]

def statics : IO Unit := do
  for weak in bools do
    emitStatic ⟨[root weak], [], .lazy⟩
    for a in bools do
      emitStatic ⟨[root weak, provider 1 a], [], .lazy⟩
      for b in bools do
        emitStatic ⟨[root weak, provider 1 a, provider 2 b], [], .lazy⟩
        for c in bools do
          emitStatic ⟨[root weak, provider 1 a, provider 2 b, provider 3 c], [], .lazy⟩
        -- The first selected member references the last, which in turn
        -- references a provider *earlier* in the archive index.
        let dep : Object := ⟨[], [⟨3, 3, 73, 1, 0, 0, none⟩], [], none, [], [], [], [],{}⟩
        let tail : Object := ⟨[], [⟨2, 4, 74, 1, 0, 0, none⟩], [⟨3, false⟩], none, [], [], [], [],{}⟩
        let first := { provider 1 a with required := [⟨2, false⟩] }
        let other := provider 2 b
        for pool in [[dep, first, other, tail], [dep, other, first, tail]] do
          emitStatic ⟨[root weak], pool, .lazy⟩
          emitStatic ⟨[root weak, provider 5 true], pool, .lazy⟩
        let caller : Object := ⟨[], [], [⟨1, weak⟩, ⟨2, false⟩], none, [], [], [], [],{}⟩
        emitStatic ⟨[caller, group 1 a, group 3 b], [], .lazy⟩
        emitStatic ⟨[caller, group 3 b, group 1 a], [], .lazy⟩

def graphs : IO Unit := do
  let all := [(0,1), (0,2), (1,0), (1,2), (2,0), (2,1)]
  for bits in [:64] do
    let edges := (all.indexed.filter (fun x => bits.testBit x.1)).map Prod.snd
    IO.println "@obj regular"
    for k in [:3] do
      IO.println s!".section .text.n{k},\"ax\",@progbits"
      if k = 0 then IO.println ".globl _start\n_start:"
      IO.println s!".globl m{k}\nm{k}: .byte 0"
      for e in edges do
        if e.1 = k then IO.println s!".quad m{e.2}"
    IO.println s!"@link gc {names (live [0] edges)}"

def dynamic : IO Unit := do
  let modes : List (Symbolic × String) := [(.off, "off"), (.all, "Bsymbolic"),
    (.functions, "Bsymbolic-functions"), (.nonWeak, "Bsymbolic-non-weak"),
    (.nonWeakFunctions, "Bsymbolic-non-weak-functions")]
  for (mode, flag) in modes do
    let p : Policy := ⟨true, mode, false, false⟩
    let mut byName := []
    let mut idx := 0
    IO.println "@obj regular"
    for (v, directive) in [(Visibility.ordinary, ""), (.internal, ".internal"),
        (.hidden, ".hidden"), (.protectedVis, ".protected")] do
      for weak in bools do
        for fn in bools do
          let attrs : Attributes := ⟨v, false, false, fn⟩
          let d : Defn := ⟨idx, idx, idx, if weak then 2 else 1, 0, 0, none⟩
          let i : Input := ⟨[⟨[], [d], [], none, [], [], [], [],{}⟩], [], .lazy⟩
          if bound p attrs i idx (some 100) = some 100 then byName := idx :: byName
          IO.println s!".{if fn then "text" else "data"}\n.{if weak then "weak" else "globl"} s{idx}"
          if !directive.isEmpty then IO.println s!"{directive} s{idx}"
          IO.println s!".type s{idx}, @{if fn then "function" else "object"}\ns{idx}: .byte 0"
          IO.println s!".data\n.globl slot{idx}\nslot{idx}: .quad s{idx}"
          idx := idx + 1
    IO.println s!"@link dynamic {flag} {names byName}"

end LinkResolve.Native

open LinkResolve.Native

def main : IO Unit := do
  statics
  graphs
  dynamic
