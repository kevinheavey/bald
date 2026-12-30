import WalkNoted
import SymbolStepCases
import SystemExampleHidden

/-! An example for `noted_exact`: an object with a hidden function `f`, which both linkers read from the same bytes. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases
open SystemExample.Hidden (info rows old)
namespace WalkNotedExample
set_option maxRecDepth 32768

def f_ : bald_elf_abi.Sym := ⟨1#u32,16#u8,2#u8,1#u16,0#u64,0#u64⟩
def inputs : Inputs (σ := Unit) :=
  ⟨list [{file 0#u32 f_ with symbols := list [⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩,f_], first_global := 1#usize}],list [none],⟨false,false⟩⟩
/-- The shard has the second symbol. -/
def on : Contents := ⟨fun _ => (0,1),fun _ _ => ⟨1#usize,(0#u32 : Std.U32),false⟩,fun _ => false⟩

theorem row_ {j : Nat} {s} (at_ : info.symbols[j]? = some s) : j = 0 ∧ s = ⟨[],0,0,0,0,0⟩ ∨ j = 1 ∧ s = ⟨[102],1,16,2,0,0⟩ := by
  rw [← Array.getElem?_toList,rows] at at_
  match j with
  | 0 => cases at_; exact .inl ⟨rfl,rfl⟩
  | 1 => cases at_; exact .inr ⟨rfl,rfl⟩
  | _+2 => simp at at_

theorem occurs : Occurs inputs on (fun _ => info) (fun _ => 0) 0 where
  sizes f v file := by
    have : f < 1 := (List.getElem?_eq_some_iff.mp file).1
    obtain rfl : f = 0 := by omega
    cases file
    rw [← Array.length_toList,rows]; rfl
  bytes _ j x _ at_ := by rcases row_ at_ with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
  listed f lt := by
    change f < 1 at lt
    obtain rfl : f = 0 := by omega
    rw [rows]; rfl
  numbers p hp q hq := by
    change p ∈ [(0,0)] at hp
    change q ∈ [(0,0)] at hq
    simp only [List.mem_singleton.mp hp,List.mem_singleton.mp hq,eq_self]

theorem name_ : spelling (fun _ => info) on (0,0) = [102] := by
  change ((info.symbols[1]?).map (·.name)).getD [] = _
  rw [← Array.getElem?_toList,rows]; rfl

/-- **The name `f` is hidden in both linkers.** -/
theorem both : ∃ o, SystemLink.ObjectFile.read "c.o" SystemExample.Hidden.bytes = .ok o ∧
    let ch : SystemLink.Choosing := {files := #[{o with withheld := false}],order := #[.object 0],dropped := #[{}]}
    visible inputs.policy (mentions inputs on (places on inputs.files.val.length) (nameAt on (0,0))) = 2 ∧
      SystemLink.noted (SystemLink.Resolved.notes ch []) "f" = 2 := by
  obtain ⟨o,read,x86,symbols⟩ := SystemExample.Hidden.read
  refine ⟨o,read,?_⟩
  intro ch
  have two : visible inputs.policy (mentions inputs on (places on inputs.files.val.length) (nameAt on (0,0))) = 2 := by decide +kernel
  have reads : ReadAs ch 0 info := ⟨_,_,o,read,x86,old,rfl⟩
  have sole {g} (m : g ∈ ch.files) : g = {o with withheld := false} := by simpa [ch] using m
  have names {s} (m : s ∈ o.symbols) : s.name = "" ∨ s.name = "f" := by
    have : (s.name,s.binding,s.visibility) ∈ o.symbols.toList.map (fun s => (s.name,s.binding,s.visibility)) :=
      List.mem_map.mpr ⟨s,Array.mem_toList_iff.mpr m,rfl⟩
    rw [symbols] at this
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at this
    exact this.imp (·.1) (·.1)
  have same : SameObjects inputs (fun _ => info) ch := {
    others := by
      intro a i v x z file at_ there
      have : a < 1 := (List.getElem?_eq_some_iff.mp file).1
      obtain rfl : a = 0 := by omega
      cases file
      rcases row_ there with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> cases at_ <;> rfl
    there := fun a lt => ⟨0,by simp [ch],reads⟩
    back := fun f m => by
      have : f = 0 := by simpa [ch] using m
      subst this
      exact .inl ⟨0,by decide,reads⟩
    first := fun a z at_ => by
      rcases row_ at_ with ⟨_,rfl⟩ | ⟨no,_⟩
      · rfl
      · cases no
    bytes := fun a i z _ at_ => by rcases row_ at_ with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp
    shown := fun g m => by rw [sole m]
    one := rfl
    plain := fun g m s ms => by
      rw [sole m] at ms
      rcases names ms with h | h <;> rw [h] <;> cbv
    order := fun f m => by
      have : f = 0 := by simpa [ch] using m
      subst this; simp [ch] }
  have eq := noted_exact occurs same (.inr rfl) (fun _ _ => rfl) [] (p := (0,0)) (by decide)
  rw [name_] at eq
  exact ⟨two,by rw [← two,eq]; rfl⟩

#print axioms both
end WalkNotedExample
