import SystemExampleOpen

/-! What the detailed linker reads in the first object. -/
namespace SystemExample
open LinkReference LinkObjects LinkPlan Relr.Elf CoreLink LinkEvaluate LinkShared LinkShared.Run
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
open Lean Elab Command Term Meta in
/-- `plain_reader x` defines `x` as what the linker reads in an object, without a hash map for the relocations, and `x_is` says so. -/
elab "plain_reader " x:ident : command => liftTermElabM do
  let name := (← getCurrNamespace) ++ x.getId
  withLocalDeclD `name (mkConst ``String) fun n => withLocalDeclD `b (mkConst ``ByteArray) fun b => do
    let e ← mkAppM ``SystemLink.ObjectFile.read #[n,b]
    let ds := [``SystemLink.ObjectFile.read,``SystemLink.ObjectFile.decode,``SystemLink.readSection]
    let e' := (← Meta.deltaExpand e ds.contains).headBeta
    let ctx ← Simp.mkContext (config := {}) (simpTheorems := #[← ({} : SimpTheorems).addConst ``tables_plain]) (congrTheorems := ← getSimpCongrTheorems)
    let (r,_) ← Meta.simp e' ctx
    let v ← mkLambdaFVars #[n,b] r.expr
    addDecl (.defnDecl {name,levelParams := [],type := ← inferType v,value := v,hints := .abbrev,safety := .safe})
    let p ← mkLambdaFVars #[n,b] (← mkExpectedTypeHint (← r.getProof) (← mkEq e r.expr))
    let t ← mkForallFVars #[n,b] (← mkEq e (mkAppN (mkConst name) #[n,b]))
    addDecl (.thmDecl {name := name.appendAfter "_is",levelParams := [],type := t,value := p})
plain_reader plain

-- Both files have the same section layout. Give the kernel the small decoded
-- value to check in one pass. Computing each field separately repeats the read.
def readerSections (datum : UInt8) (bss symtab strtab : Nat) : Array SystemLink.Contribution := #[
  ⟨0,"",0,0,1,0,0,0,.empty,#[]⟩,
  ⟨1,".text",1,6,1,1,0,0,⟨#[0xc3]⟩,#[]⟩,
  ⟨2,".data",1,3,1,1,0,0,⟨#[datum]⟩,#[]⟩,
  ⟨3,".bss",8,3,1,bss,0,0,.empty,#[]⟩,
  ⟨4,".symtab",2,0,8,symtab,24,5,.empty,#[]⟩,
  ⟨5,".strtab",3,0,1,strtab,0,0,.empty,#[]⟩]

abbrev a0 : SystemLink.ObjectFile :=
  ⟨"a.o",.x86,0,readerSections 5 1 72 43,
    #[⟨"",0,0,0,.undefined,0,0,0⟩,⟨"_start",1,0,0,.inside 1,0,0,0⟩,⟨"c",1,1,0,.common,8,8,0⟩],
    [],[],0,[],false,.empty,#[],false⟩

private theorem plain_a : plain "a.o" first = .ok {a0 with bytes := first} := by kernel_rfl
theorem a0_is : obj (plain "a.o" first) = a0 := congrArg obj plain_a
noncomputable def a : SystemLink.ObjectFile := {a0 with bytes := one}
theorem read_a : SystemLink.ObjectFile.read "a.o" first = .ok a :=
  (plain_is "a.o" first).trans (by unfold a; rw [one_is]; exact plain_a)
end SystemExample
