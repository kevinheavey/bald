import LinkReferenceDynamicCompareCode
import LinkReferenceDynamicCompareGotProofs

/-! From the input operand to the bytes at the selected entry in a
different DSO. The caller and provider may have independent histories.
The second group may have different biases, addresses and symbol rows. -/
namespace LinkReference.Dynamic.Compare.Code
open Relr.Dynamic

variable {src : Source} {files : List Source} [c : Caller src files] {g : Loaded src files}
  {op : c.Op} {f : Function} {base : Nat}

private theorem selected (ok : check g base op = .ok f) :
    ∃ e s, c.decode g.main (fetch g.main g.main.mem) base op = .ok e ∧
      e.request ∈ g.main.rs ∧ Selected (scopeOf g.objects) e.sym s ∧
      resolve (scopeOf g.objects) e.sym = some s.addr ∧ Located g.objects s f := by
  unfold check at ok
  obtain ⟨e,path,ok⟩ := Dir.bound ok
  dsimp only at ok
  split at ok
  · rename_i s hit
    obtain ⟨_,valid,ok⟩ := Dir.bound ok
    obtain ⟨⟨result,loc⟩,_,ok⟩ := Dir.bound ok
    cases ok
    simp [Relr.Elf.need] at valid
    exact ⟨e,s,path,valid.1,(selected_iff ..).mp hit,valid.2,loc⟩
  · contradiction

def Enters (g : Loaded src files) (op : c.Op) (f : Function) :=
  ∃ base e s, e.request ∈ g.main.rs ∧ Selected (scopeOf g.objects) e.sym s ∧
    f = image s f.body ∧
    (∀ calls,
      let code := fetch g.main (g.after g.main calls).mem
      c.locate g.main code = .ok base ∧
      c.decode g.main code base op = .ok e ∧ e.readAt g g.main calls = some s.addr) ∧
    ∃ o ∈ g.objects, ∃ i r, Declared o s i r f.body.length ∧
      ∀ calls, fetch o (g.after o calls).mem r.value f.body.length = .ok f.body

theorem enters {values : List Function} {i : Nat}
    (ok : observe g = .ok values) (row : c.operands[i]? = some op)
    (found : values[i]? = some f) : Enters g op f := by
  unfold observe at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨base,code,mapped⟩ := Dir.bound ok
  obtain ⟨v,hv,ev⟩ := (Dir.mapped mapped).2 _ _ row
  rw [found] at hv
  cases hv
  obtain ⟨e,s,path,mem,choice,resolved,o,inside,k,r,decl,eq,body⟩ := selected ev
  refine ⟨base,e,s,mem,choice,eq,?_,o,inside,k,r,decl,?_⟩
  · intro calls
    have small := decl.2.2.2.2.2.2.2.2.2
    have read := readObjectAfter (rootInScope g) mem resolved calls
    rw [Nat.mod_eq_of_lt (by omega)] at read
    rw [fetchObjectAfter g (rootInScope g) calls]
    exact ⟨code,path,read⟩
  · intro calls
    rw [fetchObjectAfter g inside calls]
    exact body

/-- Compare every PLT and GOT operand. Equality includes the selected
SONAME, name, version, visibility, binding and complete function bytes.
No equality of file offsets, symbol indices or addresses is needed. -/
theorem Twin.functions {dst : Source} {others : List Source} [d : Caller dst others] {h : Loaded dst others}
    (a : Twin g h) {i : Nat} (row : c.operands[i]? = some op) {q : d.Op} (other : d.operands[i]? = some q) :
    ∃ f, Enters g op f ∧ Enters h q f := by
  have ok := a.first
  unfold observe at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,mapped⟩ := Dir.bound ok
  obtain ⟨f,hf,_⟩ := (Dir.mapped mapped).2 _ _ row
  exact ⟨f,enters a.first row hf,enters a.second other hf⟩

theorem sameFunction {j : Job} {b : ByteArray} {libs : List InputFile} (a : Agreement j b libs)
    {i : Nat} {op : Operand} (row : (operands j)[i]? = some op) :
    ∃ f, Enters a.left op f ∧ Enters a.right op f :=
  Twin.functions ⟨a.values,a.lean,a.alternate⟩ row row

/-- The call instruction must reach the provider's entire body for
every history of lazy binding in the caller and in the provider. -/
def Transfer (g : Loaded src files) (base : Nat) (op : c.Op) (f : Function) :=
  ∃ e : Binding, e.request ∈ g.main.rs ∧
    ∃ o ∈ g.objects, o.dir.soname = f.owner ∧ ∃ target ≥ o.src.bias,
      (∀ calls, c.decode g.main (fetch g.main (g.after g.main calls).mem) base op = .ok e ∧
        e.readAt g g.main calls = some target) ∧
      ∀ calls, Relr.Store.read (g.after o calls).mem (target-o.src.bias) f.body.length = f.body

/-- At the actual target read from the GOT or returned by lazy
dispatch, subtract just this provider's bias. All bytes at that
position are the common body, for arbitrary histories on both sides
of the dynamic call. -/
theorem loadedBody (hit : Enters g op f) :
    0 < f.body.length ∧ ∃ p, c.locate g.main (fetch g.main g.main.mem) = .ok p ∧
      Transfer g p op f := by
  obtain ⟨base,e,s,mem,_,identity,read,o,inside,i,r,decl,code⟩ := hit
  obtain ⟨owner,_,_,_,_,_,nonempty,_,address,_⟩ := decl
  have name : f.owner = s.owner := congrArg Function.owner identity
  have caller := (read []).1
  rw [fetchObjectAfter g (rootInScope g) []] at caller
  refine ⟨nonempty,base,caller,e,mem,o,inside,owner.trans name.symm,s.addr,by omega,
    fun calls => (read calls).2,?_⟩
  intro calls
  rw [address,Nat.add_sub_cancel_left]
  have bytes := code calls
  unfold fetch at bytes
  dsimp only at bytes
  obtain ⟨_,_,bytes⟩ := Dir.bound bytes
  split at bytes
  · exact Except.ok.inj bytes
  · contradiction

end LinkReference.Dynamic.Compare.Code

namespace LinkReference.Dynamic.Compare
open Relr.Dynamic

theorem Independent.sameOrder {j : Job} {b libs} (a : Independent j b libs) :
    a.left.order = a.right.order := by
  have eq := congrArg (List.map Node.soname) a.graph
  rw [← (Lazy.group_sound a.left).2.1,← (Lazy.group_sound a.right).2.1]
  simpa only [List.map_map,Function.comp_def] using eq

end LinkReference.Dynamic.Compare
