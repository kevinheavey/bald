import LinkHints
import LinkBuckets

/-! A complete output section can supply a missing placement even
when other sections of the same object provide symbols. Directory
rows are hints. The load, relocation and byte checks still apply. -/
namespace LinkObjects.SectionAudit
open Relr.Elf Relr.Elf.Objects Relr.Mapping

abbrev Row := List Nat × Section
abbrev Table := LinkBuckets.Table Row

private def header (b : ByteArray) (s : Section) := number b 40 8 + 64*s.index

def index (b : ByteArray) (out : FileInfo) : Table := Id.run do
  let some strings := out.sections[sectionNames b]? | return {}
  if strings.kind != 3 || strings.start + strings.size > b.size then return {}
  let rows := out.sections.toList.filterMap fun s => do
    guard (s.flags &&& 2 != 0)
    let name ← (nameAt b strings (number b (header b s) 4)).toOption
    return (name,s)
  return LinkBuckets.build (fun r : Row => key r.1) rows

def matching (t : Table) (n : List Nat) :=
  (LinkBuckets.get t (key n)).filter fun r => r.1 == n

/-- A repeated name remains ambiguous even if one row has the
expected size or two rows have the same address. -/
theorem matching_rows (rows : List Row) (n : List Nat) :
    matching (LinkBuckets.build (fun r : Row => key r.1) rows) n =
      rows.filter (fun r => r.1 == n) := by
  rw [matching,LinkBuckets.exact_rows,List.filter_filter]
  apply List.filter_congr
  intro r _
  by_cases h : r.1 = n <;> simp [h]

/-- Match the whole extent. Never infer the position of one
contribution inside a larger packed output. -/
def base (b : ByteArray) (t : Table) (ps : List Segment) (p : Part) : Option Nat := do
  guard p.labels.isEmpty
  let [(_,s)] := matching t p.name | none
  let a := number b (header b s + 16) 8
  let align := max 1 (number b (header b s + 48) 8)
  guard (s.kind == (if p.zeroFill then 8 else 1) && s.flags &&& outputMask == p.flags &&& outputMask &&
    s.size == p.size && maxAlignment % align == 0 && align % max 1 p.alignment == 0 && a % align == 0 &&
    (p.zeroFill || p.size == 0 || mapRange ps b.size a p.size == some s.start))
  return a

end LinkObjects.SectionAudit
