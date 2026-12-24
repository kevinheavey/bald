import LayoutDynImports

/-! The slots of some imports, and the tables that they enter. The foreign types have one value here, and no function of theirs runs. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_imports
namespace ImportEntriesCases

private instance : Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩
private instance : ForeignCalls Unit :=
  ⟨fun _ _ => fail .panic,fail .panic,fun _ _ => fail .panic,fun _ _ => fail .panic,fun _ _ _ _ _ _ _ => fail .panic,fun _ _ _ _ _ _ _ => fail .panic,
    fun _ _ _ _ => fail .panic,fun _ => fail .panic⟩

private def nothing {T : Type} : Slice T := .from [] (by simp)

private def shown : Slot → Nat
  | .RecoveredDirect _ => 0
  | .None => 1
  | .Plt false => 2
  | .Plt true => 3
  | .Copy => 4
  | .AbsImport => 5

/-- A program on x86-64 that calls a function, takes its address, reads a variable, and names it in writable data. -/
def SlotKinds : List (Option Nat) := [(2,8),(2,1),(1,1),(1,16)].map fun (type,flags) =>
  match (classify_executable (σ := Unit) ⟨nothing,⟨BitVec.ofNat 8 type⟩,8#u64,⟨BitVec.ofNat 16 flags⟩,true⟩
      ⟨nothing,false,false,.X86_64,false,true,false,false,none⟩).match with
  | .ok (.Ok s) => some (shown s)
  | _ => none

private def global (n : Nat) : bald_input_types.GlobalId := ⟨BitVec.ofNat 32 n⟩
private def none_ {T : Type} : alloc.vec.Vec T := .from [] (by simp)

/-- Two functions, of which only the first needs one address for all modules: the PLT entries, and those that are addresses. -/
def SlotTables : Option (List Nat × List Nat) :=
  match (do
    let (_,t,c) ← file_import ⟨none_,none_,.Sparse ⟨[]⟩,none_,none_,none_⟩ none_ (global 7) true (.Plt true)
    file_import t c (global 9) false (.Plt false)).match with
  | .ok (_,t,c) => some (t.plt_syms.val.map (·.val),c.val.map (·.val))
  | _ => none

end ImportEntriesCases
