import LayoutDynImports

/-! The slots of some imports, and the tables that they enter. The foreign types have one value here, and a set of names is what it was made of. No other foreign function runs. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_imports
namespace ImportEntriesCases

private instance : Foreign Unit := by constructor <;> exact Unit
private instance : ForeignCalls Unit :=
  ⟨ok (),fun _ _ => fail .panic,ok (.Sparse ⟨[]⟩),fun v _ => ok (.Sparse ⟨v.val⟩),fun _ _ => fail .panic,fun _ _ _ _ _ _ _ => fail .panic,fun _ _ _ _ _ _ _ => fail .panic,
    fun _ _ _ _ => fail .panic⟩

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

private def world : bald_resolve_types.Resolution (σ := Unit) := by
  repeat' first
  | exact alloc.vec.Vec.new _
  | exact none
  | exact false
  | exact 0#usize
  | exact ⟨[]⟩
  | exact ()
  | constructor!

/-- An optional name that nothing defines. -/
private def absent_ : bald_resolve_types.Global := ⟨nothing,0#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

/-- Three optional names in LLD mode: the program calls the first two, and loads the address of the last from the GOT. The names with a PLT entry, and those with a word. -/
def ImportOutcomes : Option (List Nat × List Nat) :=
  match (classify (σ := Unit) default nothing nothing {world with globals := .from [absent_,absent_,absent_] (by simp; scalar_tac)}
      ⟨nothing,false,false,.X86_64,false,false,true,false,none⟩ (.Sparse ⟨[(global 0,8#u16),(global 1,8#u16),(global 2,2#u16)]⟩)
      (.from [global 1,global 2,global 0] (by simp; scalar_tac)) ⟨[]⟩).match with
  | .ok (.Ok t) => some (t.plt_syms.val.map (·.val),t.glob_dat.val.map (·.val))
  | _ => none

end ImportEntriesCases
