import DriverSignedDisp
import SystemLinkWrite

/-! Specialize the interval argument to the writer's actual symbol and place. -/
namespace LinkReference.Equivalence.DriverSignedDisp
open SystemLink CoreLink.Patch

def key (x : Image) (i : Nat) (r : Reloc) : Key :=
  x.plan.link.key x.plan.atoms[i]!.file r.symbol

/-- Unconditional arithmetic of the ordinary RELA field, including reduction
on inputs that will subsequently fail the range check. -/
theorem value {x : Image} {r : Reloc} (i : Nat) (arch : x.machine = .x86)
    (ordinary : r.base = none) :
    (x.fieldOf i r pc).value =
      reduce .signed ((x.symbol (key x i r) : Int) + r.addend -
        (x.layout.atoms[i]! + r.offset : Nat)) 8 := by
  unfold Image.fieldOf
  rw [arch,ordinary]
  rfl

/-- A regular static definition reaches the writer without address wrap.
The two independent lookups identify the placed source and target.
The old contents may be arbitrary. -/
theorem field {x : Image} {r : Reloc} {i src dst file section_ sym extent : Nat} {lo hi : Int}
    (arch : x.machine = .x86) (kind : r.code = 2) (ordinary : r.base = none)
    (direct : x.resolverAt[key x i r]? = none) (fixed : x.plan.dynamic (key x i r) = false)
    (bound : x.plan.place (key x i r) = .inside file section_ sym)
    (source : x.layout.atoms[i]? = some src)
    (target : x.layout.located[(file,section_)]? = some dst)
    (address : dst + extent < 2^64)
    (layout : LayoutBounds src x.plan.atoms[i]!.data.size dst extent lo hi)
    (room : r.offset + 4 ≤ x.plan.atoms[i]!.data.size)
    (definition : sym ≤ extent) (addend : lo ≤ r.addend ∧ r.addend ≤ hi)
    (b : ByteArray) :
    let f := x.fieldOf i r pc
    let p := x.layout.offsets[i]! + r.offset
    let d := ((dst + sym : Nat) : Int) + r.addend - (src + r.offset : Nat)
    x.machine.rule r.code = some f.rule ∧ f.addr = src + r.offset ∧
    f.value = d ∧ f.rule.holds f.value = true ∧
    payload x.machine f.rule b p f.value = Machine.x86.store 4 (word 4 d) ∧
    signExtend 32 (x.machine.read (payload x.machine f.rule b p f.value) 0 4) = d := by
  have symbol : x.symbol (key x i r) = dst + sym := by
    unfold Image.symbol
    rw [direct]
    simp only [fixed,Bool.not_false,ite_true,Image.defined,bound,target,Option.getD_some,arch]
    exact Nat.mod_eq_of_lt (show dst + sym < 2^64 by omega)
  have base : x.layout.atoms[i]! = src := by
    simp [getElem!_def,source]
  have val := value i arch ordinary
  rw [symbol,base] at val
  intro f p d
  have rule : f.rule = pc := rfl
  refine ⟨by rw [arch,kind,rule]; exact lookup,?_,?_⟩
  · change x.layout.atoms[i]! + r.offset = _
    rw [base]
  · rw [rule,arch,show f.value = reduce .signed d 8 from val]
    exact encode (reach layout room definition addend) b p

#print axioms field
end LinkReference.Equivalence.DriverSignedDisp
