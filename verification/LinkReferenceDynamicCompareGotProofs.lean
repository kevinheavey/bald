import LinkReferenceDynamicAgreement
import LinkReferenceDynamicCompareGot

namespace LinkReference.Dynamic.Compare
open Relr.Dynamic Relr.Elf

variable {j : Job} {b : ByteArray} {g : Group j b} {op : Operand} {v : Nat}

/-- In a lazy stub the word might still point back into the resolver.
In a GOT load (including a short stub), the word itself is the value. -/
def Binding.readAt {src : Source} {files : List Source} (g : Loaded src files) (o : Dso) (history : List Request) (e : Binding) : Option Nat :=
  let st := g.after o history
  if e.jump then
    (Lazy.invoke policy (scopeOf g.objects) o st e.request).1
  else some (peek 8 st.mem e.site)

theorem readObjectAfter {src : Source} {files : List Source} {g : Loaded src files} {o : Dso} {e : Binding} (inside : o ∈ g.objects)
    (mem : e.request ∈ o.rs)
    (win : resolve (scopeOf g.objects) e.sym = some v) (history : List Request) :
    e.readAt g o history = some (v % 2^64) := by
  have valid := ((Lazy.group_sound g).2.2 o inside).2.2.2.2 history
  unfold Binding.readAt
  dsimp only
  split
  · rename_i yes
    rw [show e.request = ⟨e.site,.jump e.sym⟩ by simp [Binding.request,yes]] at mem ⊢
    have call := valid.2 _ _ mem
    have eq : resolveWith policy.dynamicWeak (scopeOf g.objects) e.sym = some v := win
    rw [eq] at call
    exact call
  · rename_i no
    rw [show e.request = ⟨e.site,.glob e.sym⟩ by simp [Binding.request,no]] at mem
    obtain ⟨w,hw,word⟩ := valid.1.rows _ mem
    have eq := (resolve_iff _ _ _).mpr hw
    rw [win] at eq
    cases eq
    exact congrArg some word

def Binding.read (g : Group j b) (history : List Request) (e : Binding) : Option Nat :=
  e.readAt g g.main history

theorem readAfter {e : Binding} (mem : e.request ∈ g.main.rs)
    (win : resolve (scopeOf g.objects) e.sym = some v) (history : List Request) :
    e.read g history = some (v % 2^64) :=
  readObjectAfter (rootInScope g) mem win history

def Reaches (g : Group j b) (op : Operand) (v : Nat) :=
  ∃ base e, Binding.request e ∈ g.main.rs ∧ ∀ history,
    let code := fetch g.main (g.after g.main history).mem
    mixedCaller j g.main code = .ok base ∧ decode j g.main code base op = .ok e ∧
      e.read g history = some v

private theorem reaches {values : List Nat} {i : Nat} (ok : observeGot g = .ok values)
    (row : (operands j)[i]? = some op) (found : values[i]? = some v) : Reaches g op v := by
  unfold observeGot at ok
  obtain ⟨base,code,mapped⟩ := Dir.bound ok
  obtain ⟨x,hx,eval⟩ := (Dir.mapped mapped).2 i op row
  rw [found] at hx
  cases hx
  unfold bindingTarget at eval
  obtain ⟨e,path,eval⟩ := Dir.bound eval
  obtain ⟨_,mem,eval⟩ := Dir.bound eval
  have h : e.request ∈ g.main.rs := by
    unfold Relr.Elf.need at mem
    split at mem
    · exact of_decide_eq_true (by assumption)
    · contradiction
  split at eval
  · rename_i dest win
    cases eval
    refine ⟨base,e,h,fun history => ?_⟩
    rw [fetchAfter g history]
    exact ⟨code,path,readAfter h win history⟩
  · contradiction

/-- A successful comparison covers every input GOT operand and PLT
call. Each image chooses its own instructions, sites, binding mechanism
and history. The decoded target value is common to both. -/
theorem sameBinding (a : Agreement j b observeGot)
    {i : Nat} (row : (operands j)[i]? = some op) :
    ∃ v, Reaches a.left op v ∧ Reaches a.right op v := by
  have ok := a.lean
  unfold observeGot at ok
  obtain ⟨_,_,mapped⟩ := Dir.bound ok
  obtain ⟨v,hv,_⟩ := (Dir.mapped mapped).2 _ _ row
  exact ⟨v,reaches a.lean row hv,reaches a.alternate row hv⟩

end LinkReference.Dynamic.Compare
