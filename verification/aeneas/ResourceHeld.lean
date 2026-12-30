import ResourceStore
import PeLinkRuntimeResources

/-! A memory that holds a list of bytes and nothing else. The examples about resources use it. -/
open Aeneas Aeneas.Std
open PeLink
namespace ResourceHeld
open ResourceStore (num)

def held (l : List Std.U8) : Memory :=
  ⟨⟨(l.map fun b => b.val.toUInt8).toArray⟩,.x64,0,l.length,#[⟨"",0,l.length,0,l.length,true,false,false⟩],#[],false,{}⟩

theorem byte {l : List Std.U8} {p : Nat} (lt : p < l.length) : (held l).byte p = some (l[p]).val := by
  have region : (held l).region? p 1 = some ⟨"",0,l.length,0,l.length,true,false,false⟩ := by
    simp [Memory.region?,held]; omega
  unfold Memory.byte
  rw [region]
  have small : (l[p]).val < 256 := (l[p]).bv.isLt
  have get : (held l).bytes.get! p = (l[p]).val.toUInt8 := by
    show (held l).bytes.data[p]! = _
    rw [getElem!_pos _ p (by simpa [held] using lt)]
    simp [held]
  simp only [Option.map_some,Nat.sub_zero,Nat.zero_add,lt,ite_true,get]
  simp

/-- A number in the memory is that in the list. -/
theorem number {l : List Std.U8} : ∀ {n p : Nat}, p+n ≤ l.length → (held l).number p n = .ok (num l p n) := by
  have all : ∀ {n p : Nat}, p+n ≤ l.length → (held l).number? p n = some (num l p n) := by
    intro n
    induction n with
    | zero => intro p _; simp [Memory.number?,num,Stub.unsigned]
    | succ n ih =>
      intro p room
      have cut : (l.drop p).take (n+1) = l[p]'(by omega) :: (l.drop (p+1)).take n := by
        rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons]
      simp [Memory.number?,byte (show p < l.length by omega),ih (p := p+1) (by omega),num,cut,Stub.unsigned]
  intro n p room
  unfold Memory.number
  rw [all room]

end ResourceHeld
