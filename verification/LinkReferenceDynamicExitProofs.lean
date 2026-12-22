import LinkReferenceDynamicExit
import LinkReferenceDynamicCompareCodeProofs

/-! A successful comparison witnesses two executions. The instruction
and call rules have no fuel parameter. Calls follow decoded GOT/PLT
operands and return the integer computed by the loaded leaf. -/
namespace LinkReference.Dynamic.Compare.Exit
open Relr.Dynamic
open Relr.Dynamic.Machine (Registers)

inductive Returns (code : List Nat) : Nat → Registers → Nat → Prop where
  | done {pc r v} (ins : step code pc r = some (.ret v)) : Returns code pc r v
  | next {pc r q t v} (ins : step code pc r = some (.next q t))
      (rest : Returns code q t v) : Returns code pc r v

private theorem returns {code fuel pc r v} (ok : leaf code fuel pc r = some v) :
    Returns code pc r v := by
  induction fuel generalizing pc r with
  | zero => contradiction
  | succ fuel ih =>
    rw [leaf] at ok
    split at ok
    · exact .next ‹_› (ih ok)
    · cases ok
      exact .done ‹_›
    · contradiction

variable {j : Job} {b : ByteArray} {g : Group j b} {base : Nat}

inductive Run (g : Group j b) (base : Nat) (text : List Nat) :
    Nat → Registers → List Code.Function → Nat → Prop where
  | halt {pc r n} (ins : step text pc r = some (.exit n)) : Run g base text pc r [] n
  | next {pc r q t fs n} (ins : step text pc r = some (.next q t))
      (rest : Run g base text q t fs n) : Run g base text pc r fs n
  | call {pc r size op f v fs n} (ins : step text pc r = some (.call size))
      (site : atCall pc size op) (bound : Code.Transfer g base op f)
      (result : Returns f.body 0 (arguments r) v)
      (rest : Run g base text (pc+size) (returned v) fs n) :
      Run g base text pc r (f::fs) n

private theorem sound {text targets fuel pc r fs n} (checked : Code.observe g = .ok targets)
    (caller : callerAt j g.main (fetch g.main g.main.mem) (Code.fields j) = .ok base)
    (ok : run text ((operands j).zip targets) fuel pc r = some (fs,n)) :
    Run g base text pc r fs n := by
  induction fuel generalizing pc r fs n with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok
    split at ok
    · exact .next ‹_› (ih ok)
    · rename_i size ins
      obtain ⟨⟨op,f⟩,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨v,ret,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨tail,status⟩,more,ok⟩ := Option.bind_eq_some_iff.mp ok
      cases ok
      obtain ⟨i,row⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some hit)
      obtain ⟨ho,hf⟩ := List.getElem?_zip_eq_some.mp row
      have site := List.find?_some hit
      obtain ⟨_,p,atBase,bound⟩ := Code.loadedBody (Code.enters checked ho hf)
      rw [caller] at atBase
      cases atBase
      exact .call ins site bound (returns ret) (ih more)
    · cases ok
      exact .halt ‹_›
    · contradiction

def Exits (g : Group j b) (fs : List Code.Function) (n : Nat) :=
  noHooks g.objects ∧ ∃ path start p base text, j.startup = some (path,start) ∧
    j.pieces.find? (·.label == ".text") = some p ∧ Relr.Elf.number b 24 8 = base+start ∧
    (∀ calls, let code := fetch g.main (g.after g.main calls).mem
      callerAt j g.main code (Code.fields j) = .ok base ∧
      code base p.content.length = .ok text) ∧ Run g base text start initial fs n

private theorem exits {targets fuel fs n} (checked : Code.observe g = .ok targets)
    (ok : observe g targets fuel = .ok (fs,n)) : Exits g fs n := by
  unfold observe at ok
  obtain ⟨_,hooks,ok⟩ := Dir.bound ok
  simp [Relr.Elf.need] at hooks
  refine ⟨hooks,?_⟩
  split at ok
  · rename_i path start entry
    split at ok
    · rename_i p piece
      obtain ⟨base,caller,ok⟩ := Dir.bound ok
      obtain ⟨_,addr,ok⟩ := Dir.bound ok
      obtain ⟨text,code,ok⟩ := Dir.bound ok
      simp [Relr.Elf.need] at addr
      split at ok
      · rename_i result exec
        cases ok
        refine ⟨path,start,p,base,text,entry,piece,addr,?_,sound checked caller exec⟩
        intro calls
        rw [fetchAfter g calls]
        exact ⟨caller,code⟩
      · cases ok
    · cases ok
  · cases ok

/-- Each actual program entry executes the same nonempty trace of
imported functions and exits with the requested status. -/
theorem sameExit {libs status} (a : Agreement j b libs status) :
    a.trace ≠ [] ∧ Exits a.left a.trace status ∧ Exits a.right a.trace status :=
  ⟨a.invoked,exits a.lean a.first,exits a.alternate a.second⟩

end LinkReference.Dynamic.Compare.Exit
