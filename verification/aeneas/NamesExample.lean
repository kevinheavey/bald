import NamesWitness
import SpelledSymbols
import SymbolOrder

/-! The names of the two symbols of `NamesWitness` in the string table, and an order of five symbols in which the hash tables cover the last three. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_info
open bald_input_types (GlobalId)
open PartialLoop (Gives)
open NamesWitness
namespace NamesExample

/-- The name goes up to the `@`. -/
theorem short : Gives (dynsym.base_name (σ := World) global false) fun r => r.val = [97#u8,98#u8] :=
  Gives.imp (ParallelNames.base global false nofun) fun r ⟨whole,is,name_⟩ => by
    obtain rfl : spelled = whole := by have : ok spelled = ok whole := is; simpa using this
    rw [name_]; simp [spelled,bytes]

theorem always {g : GlobalId} {text : List Std.U8} (h : SymbolNames.Base (σ := World) globals g text) : text = [97#u8,98#u8] := by
  obtain ⟨g',whole,_,is,rfl⟩ := h
  obtain rfl : spelled = whole := Result.ok_injective is
  simp [spelled,bytes]

theorem two {texts : List (List Std.U8)} (count : texts.length = order.val.length)
    (names_ : ∀ (i : Nat) (g : GlobalId) text, order.val[i]? = some g → texts[i]? = some text → SymbolNames.Base (σ := World) globals g text) :
    texts = [[97#u8,98#u8],[97#u8,98#u8]] := by
  have two_ : order.val = [1#u32,0#u32] := Slice.from_val _ _
  rw [two_] at count names_
  match texts, count with
  | [a,b], _ => rw [always (names_ 0 _ a rfl rfl),always (names_ 1 _ b rfl rfl)]

/-- **Both names can be read** at the places that the symbols get, one after the other or in parallel. -/
theorem each : Gives (dynsym.name_symbols (σ := World) old globals order) fun now => now.dynstr.val.length < 2^32 →
    SpelledNames.Spelled now.dynstr.val now.name_offsets.val [[97,98],[97,98]] ∧ ∀ o later, now.name_offsets.val[1]? = some o → NameText.Named (now.dynstr.val ++ later) (SymbolNames.at_ o) [97,98] := by
  refine Gives.imp (SymbolNames.symbols_named old globals order (by simp [order])) fun now ⟨texts,named⟩ small => ?_
  obtain rfl := two named.count named.names
  exact ⟨by simpa using SpelledSymbols.few named (by simp [old]) small (by decide),fun o later at_o => by
    simpa using SymbolNames.readable named later (i := 1) rfl (by simpa [old] using at_o) (by decide) small⟩
theorem parallel (par : bald_par.Par) : Gives (dynsym.name_in_parallel (σ := World) par old names order .Both) fun now => now.dynstr.val.length < 2^32 →
    SpelledNames.Spelled now.dynstr.val now.name_offsets.val [[97,98],[97,98]] :=
  Gives.imp (ParallelNames.many_named par old globals names order .Both (by simp [order]) (by simp [order,names]) given) fun now ⟨h,_,is,_⟩ small => by
    simpa [names,label,bytes] using SpelledSymbols.many is small (by simp [names,label,bytes])

/-- Symbol 1 is defined here, and 3 and 4 have their address in the PLT. -/
def defined : core.ops.function.Fn Unit GlobalId Bool where
  FnMutInst := ⟨⟨fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩
  call _ g := ok (decide (g = 1#u32))
def plt : bald_layout_types.GlobalSet := .Sparse ⟨[3#u32,4#u32]⟩
def ids (l : List Std.U32) (h : l.length ≤ 9 := by decide) : Slice GlobalId := .from l (by scalar_tac)

theorem groups : Gives (dynsym.import_groups defined (ids [1#u32,2#u32,3#u32]) plt ()) fun r => r.1.val = [2#u32] ∧ r.2.val = [3#u32] := by
  refine Gives.imp (SymbolOrder.grouped defined () (defined := fun g => decide (g = 1#u32)) (has := fun g => decide (g = 3#u32) || decide (g = 4#u32)) ?_ plt ?_ (ids [1#u32,2#u32,3#u32])) fun r is => ?_
  · intro g b h
    exact (Result.ok_injective h).symm
  · intro g b h
    have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq ⟨[3#u32,4#u32]⟩ g id (fun _ _ => rfl)
      fun x => ?_
    · have h : _ = ok b := h
      rw [← Result.ok_injective (this.symm.trans h)]
      simp
    · by_cases x = g <;> simp_all [GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]
  · simpa [ids,Slice.from_val] using is

/-- Symbol 6 stands before the hash tables, which cover the symbol of the PLT, a copied variable and symbol 5. -/
def hidden : core.ops.function.Fn Unit GlobalId Bool where
  FnMutInst := ⟨⟨fun _ _ => fail .panic⟩,fun _ _ => fail .panic⟩
  call _ g := ok (decide (g = 6#u32))
def copies : Slice bald_layout_types.CopyRelocation := .from [⟨7#u32,false,false,false,0#u64⟩] (by simp; scalar_tac)
theorem ordered : Gives (dynsym.symbol_order hidden (ids [2#u32]) (ids [3#u32]) copies (ids [5#u32,6#u32]) true ()) fun r =>
    r.val = [2#u32,6#u32,3#u32,7#u32,5#u32] ∧ r.val.drop 2 = [3#u32,7#u32,5#u32] := by
  refine Gives.imp (SymbolOrder.sequence hidden () (unhashed := fun g => decide (g = 6#u32)) ?_ (ids [2#u32]) (ids [3#u32]) copies (ids [5#u32,6#u32]) true) fun r is => ?_
  · intro g b h
    exact (Result.ok_injective h).symm
  · have behind := SymbolOrder.covered is
    have five : r.val = [2#u32,6#u32,3#u32,7#u32,5#u32] := by rw [is]; simp [ids,copies,SymbolOrder.out,SymbolOrder.kept]
    refine ⟨five,?_⟩
    have at_ : r.val.length - (copies.val.length + ((ids [5#u32,6#u32]).val.length - (SymbolOrder.out (fun g => decide (g = 6#u32)) true (ids [5#u32,6#u32]).val).length) + (ids [3#u32]).val.length) = 2 := by
      rw [five]; simp [ids,copies,SymbolOrder.out]
    rw [at_] at behind
    rw [behind]; simp [ids,copies,SymbolOrder.kept]

-- Bald's code runs to its end in these cases.
#guard (match (dynsym.name_symbols (σ := World) old globals order).match with
  | .ok r => some (r.dynstr.val.map UScalar.val,r.name_offsets.val.map SymbolNames.at_)
  | _ => none) = some ([0,97,98,0,97,98,0],[1,4])
#guard (match (dynsym.import_groups defined (ids [1#u32,2#u32,3#u32]) plt ()).match with
  | .ok r => some (r.1.val,r.2.val)
  | _ => none) = some ([2#u32],[3#u32])
#guard (match (dynsym.symbol_order hidden (ids [2#u32]) (ids [3#u32]) copies (ids [5#u32,6#u32]) true ()).match with
  | .ok r => some r.val
  | _ => none) = some [2#u32,6#u32,3#u32,7#u32,5#u32]

#print axioms short
#print axioms each
#print axioms parallel
#print axioms groups
#print axioms ordered
end NamesExample
