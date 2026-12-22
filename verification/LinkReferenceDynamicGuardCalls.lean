import LinkReferenceDynamicRuntimeEdgeProofs

/-! Calls to guard release and guard abort have the same external ABI,
including the version. Prove that the checked branch targets keep the
two dynamic slots distinct, even across independent lazy call histories. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Dynamic.Runtime (Call Record)

variable {x : Subject} {b : ByteArray} {s : Scan x b} {vs : List Visit}
  {v w : Visit} {r q : CallSite} {a d : Import} {ref : Bool}

/-- Recover the concrete versioned relocation from a strong runtime
call, whether the compiler selected a PLT call or a GOT operand. -/
theorem runtimeCall (edges : Edges s ref vs) (member : v ∈ vs) (call : r ∈ calls x)
    (hit : covers v.caller.label r.offset 4 = true)
    (decl : x.job.imports[r.sym-1]? = some a) (strong : a ∉ x.job.weakImports)
    (t : Schedule s) (history : List Call) (bias : Nat) :
    let field := v.caller.pc r.offset
    let slot := cell s.obj field r.indirect
    let i := r.index s.obj s.rows v.caller
    Imported s.obj i a ∧ follow (t.mem history) bias field r.indirect = bias+slot ∧
      (Record.mk slot 7 i 0 true ∈ s.rows ∨ Record.mk slot 6 i 0 false ∈ s.rows) := by
  obtain ⟨⟨_,_,sym⟩,path⟩ := (edges v member).1 r call hit
  refine ⟨?_,branch t history bias path⟩
  rcases sym with ⟨imp,look,requested,_⟩ | ⟨_,outside,_⟩
  · have eq : imp = a := Option.some.inj (look.symm.trans decl)
    subst imp
    rw [Requested,ite_eq_right strong] at requested
    exact requested.2.2
  · have bound := (List.getElem?_eq_some_iff.mp decl).choose
    omega

/-- An identical reached address would force identical index lookup
and symbol names. The caller and its branch encoding may differ. -/
theorem separateRuntimeCalls (edges : Edges s ref vs)
    (one : v ∈ vs) (two : w ∈ vs) (first : r ∈ calls x) (second : q ∈ calls x)
    (left : covers v.caller.label r.offset 4 = true)
    (right : covers w.caller.label q.offset 4 = true)
    (l : x.job.imports[r.sym-1]? = some a) (h : x.job.imports[q.sym-1]? = some d)
    (la : a ∉ x.job.weakImports) (hd : d ∉ x.job.weakImports) (diff : a.name ≠ d.name)
    (t : Schedule s) (before after : List Call) (bias : Nat) :
    follow (t.mem before) bias (v.caller.pc r.offset) r.indirect ≠
    follow (t.mem after) bias (w.caller.pc q.offset) q.indirect := by
  obtain ⟨⟨_,_,u,_⟩,site,_⟩ := runtimeCall edges one first left l la t before bias
  obtain ⟨⟨_,_,z,_⟩,other,_⟩ := runtimeCall edges two second right h hd t after bias
  intro eq
  rw [site,other] at eq
  have same := Nat.add_left_cancel eq
  unfold CallSite.index at u z
  dsimp only at u z
  rw [same] at u
  have row := Option.some.inj (u.symm.trans z)
  exact diff (congrArg (·.name) row)

end LinkReference.Dynamic.RuntimeCompare.Unwind
