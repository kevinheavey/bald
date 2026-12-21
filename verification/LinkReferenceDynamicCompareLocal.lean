import LinkReferenceDynamic

/-! A local displacement may also change when a dynamic caller is
relinked. Locate the destination using the caller itself, its dynamic
symbol table or a RELATIVE pointer in a named object. -/
namespace LinkReference.Dynamic.Compare
open Relr.Elf Relr.Dynamic

def address (o : Dso) (x : Export) : Except String Nat := do
  let [(i,_)] := o.symbols.indexed.filter fun (_,s) =>
    publicRow s && s.name == x.name && s.versionName == x.version.map Version.name &&
    s.hiddenVersion == (x.nondefault && (o.dir.ts.lookup 0x6ffffff0).isSome)
    | throw "missing or ambiguous export"
  let some raw := o.raw[i]? | throw "missing dynamic symbol"
  let some table := o.dir.ts.lookup 6 | throw "missing DT_SYMTAB"
  need (raw.shndx < 0xff00 && raw.info == x.info && raw.visibility == x.other &&
    peek 8 o.mem (table+24*i+16) == x.size && raw.value ≥ x.value) "different export attributes"
  return raw.value-x.value

abbrev Fetch := Nat → Nat → Except String (List Nat)

namespace Local

def fields (j : Job) := j.direct.filter (·.source == ".text")

def relative : Expr → Option Nat
  | .relative add | .relr add => some add
  | _ => none

/-- One pointer can locate an unexported contribution. Require all
eight bytes to belong to the named source object. Only use its
addend if that exact location carries a relative relocation. -/
def via (j : Job) (o : Dso) (p : LocalPointer) (x : Export) : Option Nat := do
  let src ← j.pieces.find? (·.label == p.source)
  guard (x.sect == src.sec.index && x.value ≤ p.offset && p.offset+8 ≤ x.value+x.size)
  let base ← (address o x).toOption
  let req ← o.rs.find? (·.site == base+p.offset)
  let v ← relative req.expr
  guard (p.addend ≤ v)
  return v-p.addend

def target (j : Job) (o : Dso) (text : Nat) (label : String) : Option Nat := do
  if label == ".text" then return text
  let p ← j.pieces.find? (·.label == label)
  let defs := j.exports.filter (·.sect == p.sec.index)
  let names ← defs.mapM fun x => (address o x).toOption
  let pointers := (j.fixups.locals.filter (·.label == label)).flatMap fun a =>
    j.exports.filterMap (via j o a)
  let [base] := (names ++ pointers).eraseDups | none
  guard (base%p.align == 0)
  if p.label == ".bss" then guard (ZeroTail o base p.sec.size)
  else guard (Relr.Mapping.mapRange o.dir.ss o.src.bytes.size base p.sec.size).isSome
  return base

def checked (j : Job) (o : Dso) (code : Fetch) (base : Nat) (r : Direct) : Bool :=
  match target j o base r.label, code (base+r.offset) 4 with
  | some p, .ok bytes =>
    decide (LinkLayout.Form.signed.extend (Relr.value bytes) + ↑(base+r.offset) =
      ↑(p+r.value) + r.addend)
  | _, _ => false

end Local
end LinkReference.Dynamic.Compare
