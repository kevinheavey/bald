import SystemLinkAudit

/-! The part of a file that a loader reads. Most of a debug build comes after it, and can be larger than all that the
comparison needs. -/
namespace SystemLink.Compare
open Relr.Elf

/-- Where the last segment of a file ends, from the first bytes of the file and its size. There is no answer if the
comparison has to see all of the file: a static program, which needs its section headers, and a file that is damaged. -/
def reach (head : ByteArray) (size : Nat) : Option Nat := do
  let start := number head 32 8
  let count := number head 56 2
  -- 64-bit and little-endian.
  guard (number head 0 6 == 0x0102464c457f && start+56*count ≤ head.size)
  let rows := (List.range count).map fun i => start+56*i
  guard (rows.any fun p => number head p 4 == 2)
  -- The same check as in `View.read`.
  guard (number head 58 2 == 64 && number head 40 8+64*number head 60 2 ≤ size)
  let stop := rows.foldl (fun n p => max n (number head (p+8) 8+number head (p+32) 8)) (max 64 (start+56*count))
  guard (stop ≤ size)
  return stop

/-- A file without section headers says so. -/
def bare (b : ByteArray) : ByteArray :=
  ([40,41,42,43,44,45,46,47,60,61,62,63] : List Nat).foldl (fun b i => b.set! i 0) b

/-- Whether the comparison looks behind the loaded part. Only the section headers say where a section is, and Rust's compiler
reads the metadata of a library from a section that no loader maps. -/
def beyond (x : Image) : Bool :=
  x.machine != .x86 || !x.plan.options.starts.isEmpty ||
    x.plan.link.source.files.any fun f => f.sections.any fun d => d.name == ".rustc" && !d.alloc && d.size != 0

end SystemLink.Compare
