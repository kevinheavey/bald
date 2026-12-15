import DynKernelBase

/-! Functional specification of the VM event stream. When the matching
Linux source is supplied, dyn_kernel.py generates an independent program
from its syntax tree and Lean checks equality of all three functions. -/
namespace Relr.Dynamic.Kernel

def padzero (e : Env) (p : Nat) : Nat × List Event :=
  if offset p ≠ 0 then
    (if e.clearFails then fault else 0, [.clear p (4096-offset p)])
  else (0,[])

def elf_map (e : Env) (s : Mapping.Segment) (hint total : Nat) : Nat × List Event :=
  let len := up (s.filesz + offset s.vaddr)
  let source := s.offset - offset s.vaddr
  let addr := down hint
  if ¬ len ≠ 0 then (addr,[]) else
    let n := if total ≠ 0 then up total else len
    let reserve := Event.file addr n source
    (e.returned, if total ≠ 0 ∧ ¬ bad e e.returned then
      [reserve,.unmap (e.returned+len) (n-len)] else [reserve])

def extend (e : Env) (ret start stop : Nat) (es : List Event) : Nat × List Event :=
  (if e.brkError ≠ 0 then e.brkError else ret,
    es ++ [.anon (up start) (up stop-up start) (if e.execute then 1 else 0)])

def elf_load (e : Env) (s : Mapping.Segment) (hint total : Nat) : Nat × List Event :=
  let tail := s.memsz > s.filesz
  if s.filesz ≠ 0 then
    let (p,es) := elf_map e s hint total
    if bad e p then (p,es) else
      if tail then
        let start := p + offset s.vaddr + s.filesz
        let (err,clear) := padzero e start
        if err ≠ 0 ∧ e.write then (fault,es ++ clear)
        else extend e p start (p + offset s.vaddr + s.memsz) (es ++ clear)
      else (p,es)
  else
    let p := down hint
    if tail then extend e p p (p + offset s.vaddr + s.memsz) [] else (p,[])

end Relr.Dynamic.Kernel
