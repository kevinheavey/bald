import SystemLinkTlsLocal

/-! A stack guard is a few fixed instructions of the function and a call of a versioned function of libc. The
instructions are the same in every file of a command, and calls of different functions never share a slot. -/
namespace SystemLink
open SystemLink.Thread
open Relr.Dynamic.Runtime (Call)
open Relr.Elf (bytes)

variable {x : Image} {b : ByteArray} {v : View}

/-- A word that the loader fills is for one symbol. -/
theorem Thread.Imports.unique {j k : Key} {site : Nat} (one : Imports x b v j site) (two : Imports x b v k site) :
    x.wantedSymbol j = x.wantedSymbol k := by
  obtain ⟨p,_,wp,sp⟩ := one
  obtain ⟨q,_,wq,sq⟩ := two
  rw [wp] at wq
  cases wq
  exact Option.some.inj (sp.symm.trans sq)

/-- Calls of functions with different names or versions go to different PLT entries, whose words the
loader fills for those functions, whatever has been called before. -/
theorem calls_apart {l : View.Loader} (k : Linked x b v) {f g : Image.Field} (o : Operand x v f .branch) (p : Operand x v g .branch)
    (fe : f.reloc.addend = -4) (ge : g.reloc.addend = -4) (df : x.plan.dynamic (x.fieldKey f) = true)
    (dg : x.plan.dynamic (x.fieldKey g) = true) (ne : x.wantedSymbol (x.fieldKey f) ≠ x.wantedSymbol (x.fieldKey g)) (before after : List Call) :
    ∃ n m, n ≠ m ∧ reach (v.memory b l before) (l.bias+f.addr) = (l.bias+x.stub n) % 2^64 ∧
      reach (v.memory b l after) (l.bias+g.addr) = (l.bias+x.stub m) % 2^64 ∧
      Imports x b v (x.fieldKey f) (x.jumpSlot n) ∧ Imports x b v (x.fieldKey g) (x.jumpSlot m) := by
  obtain ⟨n,_,rn,imn⟩ := call_entry (l := l) k o fe df before
  obtain ⟨m,_,rm,imm⟩ := call_entry (l := l) k p ge dg after
  exact ⟨n,m,fun eq => ne (Imports.unique imn (eq ▸ imm)),rn,rm,imn,imm⟩

namespace Compare
variable {one two : ByteArray} {f g : Option Folding}

/-- Instructions of an input section that no relocation touches are the same in both files, wherever each has the section. -/
theorem same_code (a : Agreement x one f) (c : Agreement x two g) (ua : a.view.Usual) (uc : c.view.Usual)
    {s : Contents x a.view one} {t : Contents x c.view two} (same : s.atom = t.atom) (solid : (origin x s.atom).zero = false)
    {p n : Nat} (inside : p+n ≤ (origin x s.atom).size)
    (away : ∀ i < n, touched s.loose (p+i) = false ∧ touched t.loose (p+i) = false) (k l : View.Loader) (before after : List Call) :
    Relr.Store.read (a.view.memory one k before) (k.bias+s.base+p) n = Relr.Store.read (c.view.memory two l after) (l.bias+t.base+p) n ∧
      ∀ i < n, a.view.memory one k before (k.bias+s.base+(p+i)) = bytes (origin x s.atom).data (p+i) := by
  have left : ∀ i < n, a.view.memory one k before (k.bias+s.base+(p+i)) = bytes (origin x s.atom).data (p+i) := fun i hi =>
    a.section_loaded (l := k) ua solid (by omega) (away i hi).1 before
  have right : ∀ i < n, c.view.memory two l after (l.bias+t.base+(p+i)) = bytes (origin x t.atom).data (p+i) := fun i hi =>
    c.section_loaded (l := l) uc (same ▸ solid) (by rw [← same]; omega) (away i hi).2 after
  refine ⟨List.ext_getElem (by simp) fun i hi _ => ?_,left⟩
  rw [Relr.Store.read_length] at hi
  rw [Relr.Store.read_at,Relr.Store.read_at,Nat.add_assoc _ p i,Nat.add_assoc _ p i,left i hi,right i hi,same]

end Compare
end SystemLink
