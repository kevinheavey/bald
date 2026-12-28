import Batteries.Tactic.OpenPrivate
import DriverCommonBridgeTags
import DriverBinderResultRows

/-! Control at the real provider symbol, not an assumed COMMON bit.
The two files carry their ELF64 symbol columns. The other object
fields and one-name table are test scaffolding for this visit only.
The proof for the whole pair uses Together and arbitrary tables. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverCommonBridge.Controls
open bald_resolve_walk DriverBinderResult SymbolStepCases
open DriverPositiveExample
open Relr.Elf (number)
open bald_elf_abi (Sym)
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

private def row (b : ByteArray) (p : Nat) : Sym :=
  ⟨⟨BitVec.ofNat 32 (number b p 4)⟩,⟨BitVec.ofNat 8 (number b (p+4) 1)⟩,
   ⟨BitVec.ofNat 8 (number b (p+5) 1)⟩,⟨BitVec.ofNat 16 (number b (p+6) 2)⟩,
   ⟨BitVec.ofNat 64 (number b (p+8) 8)⟩,⟨BitVec.ofNat 64 (number b (p+16) 8)⟩⟩

private def provider (b : ByteArray) := row b (number b (64 + 64*4 + 24) 8 + 24)

private def zero : Sym := ⟨0#u32,0#u8,0#u8,0#u16,0#u64,0#u64⟩
private def entry (i : Std.U16) := {SymbolStepCases.symbol 16#u8 with st_shndx := i}

theorem symbols :
    [row PC.first 80,row PC.first 104,row PC.first 128] =
      [zero,entry 1#u16,{entry 0#u16 with st_name := 8#u32}] ∧
    row LinkShared.second 448 = zero ∧ provider LinkShared.second = entry 1#u16 ∧
    provider tentative = entry 65522#u16 := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

private def object (xs : Slice Sym) :=
  {file 0#u32 zero with origin := ⟨0#u32,0#u32,0#u32⟩,first_global := 1#usize,symbols := xs}

private def caller := object (list [zero,entry 1#u16,{entry 0#u16 with st_name := 8#u32}])
private def callee (sym : Sym) := object (list [zero,sym] (by simp))

private def inputs (sym : Sym) : Inputs (σ := Unit) :=
  ⟨list [caller,callee sym] (by simp),list [none,none],⟨false,false⟩⟩

private def slot := {table with
  number := fun t f _ => ok (⟨if f.val = 0 then 2#usize else 1#usize,0#u32,false⟩,t)}

private def notes : ShardNotes :=
  ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩

private def atProvider (s : Sym) :=
  visit slot reports (inputs s) (1#usize,callee s) 0#usize (none,false)
    none (list []) notes []

open private runBind from DriverBinderResultRows in
private theorem checked (b : Bool) :
    let s := entry (if b then 65522#u16 else 1#u16)
    ∃ out, atProvider s = ok out ∧ out.2.2.1.saw_common = b ∧
      out.1.map (·.rank.val) = some (if b then 2 else 3) := by
  cases b <;> dsimp only
  all_goals
    apply Exists.intro
    apply And.intro
    · repeat' first
        | with_reducible rfl
        | with_reducible_and_instances apply runBind
        | with_unfolding_all apply runBind
        | with_unfolding_all rfl
        | simp [bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
    · exact ⟨rfl,by with_unfolding_all rfl⟩

theorem providerFlag :
    (∃ out, atProvider (provider LinkShared.second) = ok out ∧
      out.2.2.1.saw_common = false ∧ out.1.map (·.rank.val) = some 3) ∧
    (∃ out, atProvider (provider tentative) = ok out ∧
      out.2.2.1.saw_common = true ∧ out.1.map (·.rank.val) = some 2) := by
  rw [symbols.2.2.1,symbols.2.2.2]
  exact ⟨checked false,checked true⟩

theorem rejects : ¬ Numbered slot (inputs (provider tentative)) := by
  rw [symbols.2.2.2]
  intro h
  exact h 1#usize (callee (entry 65522#u16)) (by with_unfolding_all rfl) none 0#usize
    ⟨1#usize,0#u32,false⟩ none (by with_unfolding_all rfl)
    (entry 65522#u16) (by with_unfolding_all rfl) rfl

#print axioms symbols
#print axioms providerFlag
#print axioms rejects
end LinkReference.Equivalence.DriverCommonBridge.Controls
