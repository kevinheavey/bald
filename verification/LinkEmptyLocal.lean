import LinkSectionAudit
import LinkReferencePacking

/-! GNU ld may omit an entirely empty output section along with its local
object label. Another input can still define a global end symbol there,
for example in GCC's pair of .tm_clone_table contributions. -/
namespace LinkObjects.EmptyLocal
open Relr.Elf Relr.Elf.Objects Relr.Mapping LinkReference.Packing

def absent (b : ByteArray) (out : FileInfo) (name : List Nat) : Bool := Id.run do
  let some strings := out.sections[sectionNames b]? | return false
  if strings.kind != 3 || strings.start + strings.size > b.size then return false
  for s in out.sections do
    let start := number b 40 8 + 64*s.index
    let .ok n := nameAt b strings (number b start 4) | return false
    if n == name then return false
  return true

def missing (b : ByteArray) (out : FileInfo) (rows : List Nat → List Symbol) (p : Part) :=
  p.size == 0 && p.flags == 3 && !p.zeroFill && number b 16 2 == 2 && number b 18 2 == 62 &&
    !p.labels.isEmpty && p.labels.all (fun x =>
      x.info == 1 && x.other == 0 && x.value == 0 && x.size == 0 && (rows x.name).isEmpty) &&
    absent b out p.name

/-- The surviving global must name the aligned end of a nonempty section with
the same storage attributes. Its definition is checked again with the
other input's labels. Never use the relocated field itself as evidence. -/
def witness (b : ByteArray) (out : FileInfo) (ps : List Segment)
    (rows : List Nat → List Symbol)
    (selected : Part → Symbol → Bool) (p q : Part) : Option Nat := do
  guard (q.size == 0 && q.flags == p.flags && q.zeroFill == p.zeroFill && q.alignment == p.alignment)
  let [x] := q.labels | none
  guard (x.info == 17 && x.value == 0 && x.size == 0 && selected q x)
  let [s] := rows x.name | none
  guard (s.sect != 0 && s.info == x.info && s.other == x.other && s.size == 0)
  let sec ← out.sections[s.sect]?
  let addr := number b (number b 40 8 + 64*s.sect + 16) 8
  guard (sec.size != 0 && start p (addr + sec.size) == s.value && sec.kind == 1 && sec.flags &&& outputMask == p.flags &&
    mapRange ps b.size addr sec.size == some sec.start)
  return s.value

theorem mapped {b out ps rows selected p q a} (ok : witness b out ps rows selected p q = some a) :
    ∃ x s sec, q.labels = [x] ∧ selected q x = true ∧ rows x.name = [s] ∧ s.value = a ∧
      out.sections[s.sect]? = some sec ∧ sec.size ≠ 0 ∧
      let addr := number b (number b 40 8 + 64*s.sect + 16) 8
      mapRange ps b.size addr sec.size = some sec.start ∧
        addr + sec.size ≤ a ∧ a % max 1 p.alignment = 0 ∧ a < addr + sec.size + max 1 p.alignment := by
  unfold witness at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i x hx
  obtain ⟨_,chosen,ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  rename_i s hs
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨sec,row,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,good,ok⟩ := Option.bind_eq_some_iff.mp ok
  simp [guard,failure] at chosen good
  cases ok
  refine ⟨x,s,sec,hx,chosen.2.2.2,hs,rfl,row,good.1,good.2.2.2.2,?_⟩
  rw [← good.2.1]
  exact slot_start p _

def base (b : ByteArray) (out : FileInfo) (ps : List Segment)
    (parts : List Part) (rows : List Nat → List Symbol)
    (selected : Part → Symbol → Bool) (p : Part) : Option Nat := do
  guard (missing b out rows p)
  let [q] := parts.filter (fun q => q.name == p.name && q.block.id != p.block.id) | none
  witness b out ps rows selected p q

theorem unique {b out ps parts rows selected p a} (ok : base b out ps parts rows selected p = some a) :
    missing b out rows p ∧ ∃ q,
      parts.filter (fun q => q.name == p.name && q.block.id != p.block.id) = [q] ∧
      witness b out ps rows selected p q = some a := by
  by_cases test : missing b out rows p
  · refine ⟨test,?_⟩
    simp only [base,guard,test,ite_true,pure,bind,Option.bind] at ok
    split at ok
    · exact ⟨_,by assumption,ok⟩
    · contradiction
  · simp [base,guard,test,failure] at ok

end LinkObjects.EmptyLocal
