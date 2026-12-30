import ThreadRelax

/-! The descriptor of `_TLS_MODULE_BASE_`, which stands for the whole block of the module. The code that uses it adds the offset of a variable itself, so the access says
from where later offsets count. The first theorem is about one that keeps its form, and the second about one that a program changes. -/
open SystemLink SystemLink.Meaning
namespace ThreadMeans
open FieldMeans
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {next : Option Reloc} {from_ : Option Nat}

/-- **The descriptor of the whole block**, whose offsets count from where it leads. -/
theorem descriptor_base {e : Entry} (code : r.code = 34 ∧ Kept c base d r 3 ∨ r.code = 45 ∧ Kept c base d r 4) (still : c.file.still (base+r.offset) 4 = true)
    (to : c.leads (base+r.offset) = some S) (listed : c.view.sites[S]? = some e) (request : c.view.machine.request e.code = some .descriptor) (own : e.row = 0)
    (whole : c.label (c.link.key file r.symbol) = Case.moduleBase) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,4) ∧ t.joined = false ∧ t.descriptor = some true ∧ t.start = some (c.block.1+e.addend) := by
  refine ⟨{change := (r.offset,4), ok := true, descriptor := some true, start := some (c.block.1+e.addend)},?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold Case.access
  rcases code with ⟨code,far,same⟩ | ⟨code,far,same⟩ <;> rw [Nat.sub_add_cancel far] at same <;> simp [code,far,same,still,to,listed,request,own,whole,guard]

#print axioms descriptor_base
end ThreadMeans

namespace ThreadRelax
open LinkReference.TlsLower
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {next : Option Reloc} {from_ : Option Nat}

/-- **The descriptor of the whole block** goes the same way. The access has no variable to lead to, but later offsets count from where the number does. -/
theorem descriptor_base {f : Form} {n : Int} (code : r.code = 34 ∨ r.code = 45) (changed : kept c base d r (addressForm d r).1 = false)
    (load : loads c base d r (addressForm d r).1 = false) (form : (addressForm d r).2 = some f) (now : Replaced c base r f n) (program : c.shared = false)
    (whole : c.label (c.link.key file r.symbol) = Case.moduleBase) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset-f.back,f.code.length) ∧ t.joined = false ∧ t.descriptor = some false ∧
      t.start = some (((c.block.2 : Int)+n) % 2^64).toNat := by
  have only : (c.label (c.link.key file r.symbol) == Case.moduleBase) = true := by simpa using whole
  have number := now.value
  refine ⟨{change := (r.offset-f.back,f.code.length), descriptor := some false, start := some (((c.block.2 : Int)+n) % 2^64).toNat},?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold addressForm at changed load form
  unfold Case.access
  rcases code with code | code <;> simp only [code] at changed load form ⊢ <;> simp only [Nat.reduceBEq,Bool.false_eq_true,ite_true,ite_false] at changed load form ⊢
  · change (if kept c base d r 3 = true then _ else if loads c base d r 3 = true then _ else (descForm (before d r 3)).bind fun f => (value c base r f).bind fun n =>
        (guard (!c.shared) : Option Unit).bind fun _ => if (c.label (c.link.key file r.symbol) == Case.moduleBase) = true then
          some ({change := (r.offset-f.back,f.code.length), descriptor := some false, start := some (((c.block.2 : Int)+n) % 2^64).toNat} : Case.Access) else _) = _
    rw [changed,load,form]
    simp only [Option.bind_some,number,program,guard,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,only]
    rfl
  · change (if kept c base d r 4 = true then _ else if loads c base d r 4 = true then _ else (apxForm 0x8d (before d r 4)).bind fun f => (value c base r f).bind fun n =>
        (guard (!c.shared) : Option Unit).bind fun _ => if (c.label (c.link.key file r.symbol) == Case.moduleBase) = true then
          some ({change := (r.offset-f.back,f.code.length), descriptor := some false, start := some (((c.block.2 : Int)+n) % 2^64).toNat} : Case.Access) else _) = _
    rw [changed,load,form]
    simp only [Option.bind_some,number,program,guard,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,only]
    rfl

#print axioms descriptor_base
end ThreadRelax
