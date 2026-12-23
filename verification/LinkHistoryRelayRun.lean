import LinkHistoryRelayPath

/-! Use the integer caller semantics, with an imported call permitted
to pass through a chain of checked register-preserving wrappers. The
trace records every intermediate binding as well as the final leaf. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic
open Relr.Dynamic.Machine (Registers)

variable {j : Job} {b : ByteArray} {g : Group j b}

/-- A wrapper's stack adjustment and matching return have no effect
on the integer arguments or result in this ABI model. -/
inductive Run (g : Group j b) (base : Nat) (text : List Nat) :
    Nat → Registers → List Route → Nat → Prop where
  | halt {pc r n} (ins : Exit.step text pc r = some (.exit n)) : Run g base text pc r [] n
  | next {pc r q t fs n} (ins : Exit.step text pc r = some (.next q t))
      (rest : Run g base text q t fs n) : Run g base text pc r fs n
  | call {pc r size op f v fs n} (ins : Exit.step text pc r = some (.call size))
      (site : Code.atCall pc size op) (bound : Entered g base op f)
      (result : Exit.Returns f.leaf.body 0 (Exit.arguments r) v)
      (rest : Run g base text (pc+size) (Exit.returned v) fs n) :
      Run g base text pc r (f::fs) n

private theorem returns {code fuel pc r v} (ok : Exit.leaf code fuel pc r = some v) :
    Exit.Returns code pc r v := by
  induction fuel generalizing pc r with
  | zero => contradiction
  | succ fuel ih =>
    rw [Exit.leaf] at ok
    split at ok
    · exact .next ‹_› (ih ok)
    · cases ok
      exact .done ‹_›
    · contradiction

abbrev Result := List Route × Nat

def run (text : List Nat) (table : List (Operand × Route)) :
    Nat → Nat → Registers → Option Result
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match Exit.step text pc regs with
    | some (.next q t) => run text table fuel q t
    | some (.call size) => do
      let (_,f) ← table.find? (fun row => Code.atCall pc size row.1)
      let v ← Exit.leaf f.leaf.body fuel 0 (Exit.arguments regs)
      let (trace,n) ← run text table fuel (pc+size) (Exit.returned v)
      return (f::trace,n)
    | some (.exit n) => some ([],n)
    | _ => none

theorem sound {base text routes fuel pc r fs n} (checked : observe g base = .ok routes)
    (ok : run text ((operands j).zip routes) fuel pc r = some (fs,n)) :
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
      exact .call ins site (entered checked ho hf) (returns ret) (ih more)
    · cases ok
      exact .halt ‹_›
    · contradiction

def Exits (g : Group j b) (fs : List Route) (n : Nat) : Prop :=
  Exit.noHooks g.objects ∧ ∃ path start p base text, j.startup = some (path,start) ∧
    j.pieces.find? (·.label == ".text") = some p ∧ Relr.Elf.number b 24 8 = base+start ∧
    (∀ calls, let code := fetch g.main (g.after g.main calls).mem
      callerAt j g.main code (Code.fields j) = .ok base ∧
      code base p.content.length = .ok text) ∧ Run g base text start Exit.initial fs n

def execute (g : Group j b) (fuel : Nat) : Except String Result := do
  Relr.Elf.need (Exit.noHooks g.objects) "unsupported nested startup hooks"
  let some (_,start) := j.startup | throw "expected a PIE entry point"
  let some p := j.pieces.find? (·.label == ".text") | throw "missing nested caller"
  let code := fetch g.main g.main.mem
  let base ← callerAt j g.main code (Code.fields j)
  Relr.Elf.need (Relr.Elf.number b 24 8 == base+start) "incorrect entry address"
  let text ← code base p.content.length
  let routes ← observe g base
  let some result := run text ((operands j).zip routes) fuel start Exit.initial
    | throw "unsupported nested execution"
  return result

theorem exits {fuel fs n} (ok : execute g fuel = .ok (fs,n)) : Exits g fs n := by
  unfold execute at ok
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
      obtain ⟨routes,checked,ok⟩ := Dir.bound ok
      simp [Relr.Elf.need] at addr
      split at ok
      · rename_i result exec
        cases ok
        refine ⟨path,start,p,base,text,entry,piece,addr,?_,sound checked exec⟩
        intro calls
        rw [fetchAfter g calls]
        exact ⟨caller,code⟩
      · cases ok
    · cases ok
  · cases ok

end LinkHistoryDynamic.Relay
