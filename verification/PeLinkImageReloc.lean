import PeLinkImage

/-! Base relocations: the fields the loader adjusts when it moves an image. -/
namespace PeLink
open CoreLink Relr

/-- The entries of the block at `a`, which covers one page. Type zero is
padding. -/
def blockEntries (m : Mapped) (a : Nat) : List (Nat × Nat) :=
  (List.range ((m.number (a+4) 4-8)/2)).filterMap fun i =>
    let e := m.number (a+8+2*i) 2
    if e/4096 = 0 then none else some (m.number a 4+e%4096,e/4096)

/-- Blocks fill the memory from an address exactly up to `stop`. -/
inductive Blocks (m : Mapped) (stop : Nat) : Nat → List (Nat × Nat) → Prop where
  | done : Blocks m stop stop []
  | block {a : Nat} {rest : List (Nat × Nat)} (page : 4096 ∣ m.number a 4)
      (size : 8 ≤ m.number (a+4) 4 ∧ 4 ∣ m.number (a+4) 4 ∧ a+m.number (a+4) 4 ≤ stop)
      (more : Blocks m stop (a+m.number (a+4) 4) rest) :
      Blocks m stop a (blockEntries m a ++ rest)

def blocks (m : Mapped) (stop : Nat) : Nat → (a : Nat) → Result {xs // Blocks m stop a xs}
  | fuel, a => if h : a = stop then .ok ⟨[],h ▸ .done⟩ else
    match fuel with
    | 0 => .error "base relocation blocks do not fill their directory"
    | fuel+1 => do
      let page ← rule (4096 ∣ m.number a 4) "a base relocation block does not start at a page"
      let size ← rule (8 ≤ m.number (a+4) 4 ∧ 4 ∣ m.number (a+4) 4 ∧ a+m.number (a+4) 4 ≤ stop)
        "a base relocation block has a bad size"
      let ⟨_,hx⟩ ← blocks m stop fuel (a+m.number (a+4) 4)
      return ⟨_,.block page.down size.down hx⟩

structure Relocations (m : Mapped) (v : View) : Prop where
  blocks : Blocks m ((v.directory 5).1+(v.directory 5).2) (v.directory 5).1 v.relocations.toList
  /-- Each rebases a whole pointer that the file stores. -/
  pointers : ∀ r ∈ v.relocations.toList, r.2 = v.machine.rebase ∧
    ((m.region r.1 v.machine.width).bind (·.position r.1 v.machine.width)).isSome
  /-- An image that cannot move has none and does not ask to be moved. -/
  fixed : v.fixed → v.relocations.toList = [] ∧ v.protections.testBit 6 = false

end PeLink
