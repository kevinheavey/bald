import SystemLinkCompareStale

/-! A static program has no table that says where to start. Its startup code finds the
initializers, the relocations for indirect functions and perhaps the unwind records
through symbols. The section headers suggest where the last two are, since reading the file
needs them first. The comparison then checks each place against the symbols. -/
namespace SystemLink.Compare
open Std Relr Relr.Elf

/-- Loaded sections of the file with this type, as names, addresses and sizes. -/
private def parts (b : ByteArray) (kind : Nat) : List (List Nat × Nat × Nat) := Id.run do
  let start := number b 40 8
  let count := number b 60 2
  let names := number b (start+64*number b 62 2+24) 8
  if number b 58 2 != 64 || start+64*count > b.size then return []
  return (List.range count).filterMap fun i =>
    let p := start+64*i
    if number b (p+4) 4 == kind && number b (p+8) 8 &&& 2 != 0 then
      some (View.text b (names+number b p 4),number b (p+16) 8,number b (p+32) 8)
    else none

/-- Rust's compiler reads the metadata of a library from a section that no loader maps. It has
to be there, as in the inputs. -/
def metadata (x : Image) (b : ByteArray) : Result Unit := do
  let name := ".rustc"
  let own := x.plan.link.source.files.toList.flatMap fun f => (f.sections.toList.filter fun d =>
    d.name == name && !d.alloc && d.size != 0).map fun d =>
      let from_ := number f.bytes (number f.bytes 40 8+64*d.index+24) 8
      (d.align,f.bytes.extract from_ (from_+d.size))
  if own.isEmpty then return
  let start := number b 40 8
  let names := number b (start+64*number b 62 2+24) 8
  let some p := (List.range (number b 60 2)).findSome? fun i =>
    let p := start+64*i
    if start != 0 && View.text b (names+number b p 4) == letters name then some p else none | throw s!"missing ({name})"
  let first := number b (p+24) 8
  let mut at_ := 0
  for (align,data) in own do
    at_ := alignUp at_ align
    require ((b.extract (first+at_) (first+at_+data.size)).data == data.data && at_+data.size ≤ number b (p+32) 8) s!"changed contents of ({name})"
    at_ := at_+data.size

/-- The bounds of the relocations that a program without a dynamic section applies itself. -/
def startup (b : ByteArray) : Result (Option (Nat × Nat)) := do
  let headers := (List.range (number b 56 2)).map fun i => number b (number b 32 8+56*i) 4
  if headers.contains 2 then return none
  match (parts b 4).filter (·.2.2 != 0) with
  | [] => return some (0,0)
  | [(_,a,n)] => return some (a,a+n)
  | _ => throw "several relocation sections in a static file"

/-- The unwind records of a program that registers them itself, sorted by function, and where
each record starts, headers and the end included. If the unwinder finds nothing in the sorted
list, it uses the search table of the file. It can miss a record there because of an empty
one, which is what remains of a function that has moved. So without a search table these are
rows like any other. No two records may describe the same code. -/
def registered (v : View) (b : ByteArray) : Result (Option (HashSet Nat) × Array Unwind.Row) := do
  let [(_,a,n)] := (parts b 1).filter (·.1 == ".eh_frame".toUTF8.toList.map UInt8.toNat) | return (none,#[])
  let some p := v.offset b a n | throw "unmapped .eh_frame"
  let rows ← Frames.index b p a n
  let mut starts := {}
  let mut q := 0
  while q+4 ≤ n do
    starts := starts.insert (a+q)
    let len := number b (p+q) 4
    if len == 0 then break
    q := q+4+len
  let rows := rows.qsort fun s t => s.code < t.code
  let used := rows.filter (·.size != 0)
  require ((List.range (used.size-1)).all fun i => used[i]!.code+used[i]!.size ≤ used[i+1]!.code) "overlapping unwind records"
  return (some starts,rows.map fun r => (r.code,r.record))

end SystemLink.Compare
