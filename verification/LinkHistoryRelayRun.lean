import LinkHistoryRelayPath

/-! Use the integer caller semantics, with an imported call permitted
to pass through a chain of checked register-preserving wrappers. The
trace records every intermediate binding as well as the final leaf. -/
namespace LinkHistoryDynamic.Relay
open LinkReference.Dynamic LinkReference.Dynamic.Compare Relr.Dynamic
open Relr.Dynamic.Machine (Registers)

variable {src : Relr.Dynamic.Source} {files : List Relr.Dynamic.Source} [c : Code.Caller src files] {g : Loaded src files}

/-- A wrapper's stack adjustment and matching return have no effect
on the integer arguments or result in this ABI model. -/
inductive Run (g : Loaded src files) (base : Nat) (text : List Nat) :
    Nat → Registers → List Route → Nat → Prop where
  | halt {pc r n} (ins : Exit.step text pc r = some (.exit n)) : Run g base text pc r [] n
  | next {pc r q t fs n} (ins : Exit.step text pc r = some (.next q t))
      (rest : Run g base text q t fs n) : Run g base text pc r fs n
  | call {pc r size op f v fs n} (ins : Exit.step text pc r = some (.call size))
      (site : c.calls pc size op) (bound : Entered g base op f)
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

def run (text : List Nat) (table : List (c.Op × Route)) :
    Nat → Nat → Registers → Option Result
  | 0, _, _ => none
  | fuel+1, pc, regs =>
    match Exit.step text pc regs with
    | some (.next q t) => run text table fuel q t
    | some (.call size) => do
      let (_,f) ← table.find? (fun row => c.calls pc size row.1)
      let v ← Exit.leaf f.leaf.body fuel 0 (Exit.arguments regs)
      let (trace,n) ← run text table fuel (pc+size) (Exit.returned v)
      return (f::trace,n)
    | some (.exit n) => some ([],n)
    | _ => none

theorem sound {base text routes fuel pc r fs n} (checked : observe g base = .ok routes)
    (ok : run text (c.operands.zip routes) fuel pc r = some (fs,n)) :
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

def Exits (g : Loaded src files) (fs : List Route) (n : Nat) : Prop :=
  Exit.noHooks g.objects ∧ ∃ size start base text, c.entry = .ok (size,start) ∧
    Relr.Elf.number src.bytes 24 8 = base+start ∧
    (∀ calls, let code := fetch g.main (g.after g.main calls).mem
      c.locate g.main code = .ok base ∧
      code base size = .ok text) ∧ Run g base text start Exit.initial fs n

def execute (g : Loaded src files) (fuel : Nat) : Except String Result := do
  Relr.Elf.need (Exit.noHooks g.objects) "unsupported nested startup hooks"
  let (size,start) ← c.entry
  let code := fetch g.main g.main.mem
  let base ← c.locate g.main code
  Relr.Elf.need (Relr.Elf.number src.bytes 24 8 == base+start) "incorrect entry address"
  let text ← code base size
  let routes ← observe g base
  let some result := run text (c.operands.zip routes) fuel start Exit.initial
    | throw "unsupported nested execution"
  return result

theorem exits {fuel fs n} (ok : execute g fuel = .ok (fs,n)) : Exits g fs n := by
  unfold execute at ok
  obtain ⟨_,hooks,ok⟩ := Dir.bound ok
  simp [Relr.Elf.need] at hooks
  obtain ⟨⟨size,start⟩,entry,ok⟩ := Dir.bound ok
  obtain ⟨base,caller,ok⟩ := Dir.bound ok
  obtain ⟨_,addr,ok⟩ := Dir.bound ok
  obtain ⟨text,code,ok⟩ := Dir.bound ok
  obtain ⟨routes,checked,ok⟩ := Dir.bound ok
  simp [Relr.Elf.need] at addr
  split at ok
  · rename_i result exec
    cases ok
    refine ⟨hooks,size,start,base,text,entry,addr,?_,sound checked exec⟩
    intro calls
    rw [fetchObjectAfter g (rootInScope g) calls]
    exact ⟨caller,code⟩
  · cases ok

end LinkHistoryDynamic.Relay
