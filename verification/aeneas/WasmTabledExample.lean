import WasmTabledSaid
import WasmSmallSaid
import WasmSmallFollowed

/-! A file with two tables, of which the table of functions has no symbol. Bald's object has the reference, and the small link stays the same if all of its files get one. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds
open WasmLink (WellFormed ObjectFile)
open WasmLink.Plain (Says SaysSymbol Unsymboled Agree)
open WasmChosenSaid (said plainSymbol nameOf kindOf)
open WasmChosenSaid.Example (agree_nil agree_cons name_env)
open WasmSmallLink (vec)
open WasmReplay.Tabled (reference)
namespace WasmTabledExample

def own_ : Str := toStr "t"
def functions_ : Str := toStr "__indirect_function_table"
theorem name_own : nameOf own_ = "t" := by decide +kernel
theorem name_functions : nameOf functions_ = "__indirect_function_table" := by decide +kernel

def table : WasmLink.TableType := ⟨WasmValues.value 0x70#u32,⟨0,none,false,false,none⟩⟩
def module_ : WasmLink.Module := {imports := #[⟨"env","t",.table table⟩,⟨"env","__indirect_function_table",.table table⟩]}
def file : ObjectFile := {(default : ObjectFile) with module := module_, symbols := #[⟨"t",.table,.undefined,some 0,0x10⟩]}

/-- Its object, with the reference that Bald adds. -/
def object : WasmWinner.Object := {WasmSmallLink.object (vec [⟨5#u8,0x10#u32,0#u32,0#u64,0#u64,0#u32,own_⟩,⟨5#u8,0x90#u32,1#u32,0#u64,0#u64,0#u32,functions_⟩]) (vec []) (vec []) with
  functions := vec [], code := vec []
  tables := vec [⟨toStr "env",own_,0#u32⟩,⟨toStr "env",functions_,0#u32⟩]
  table_types := vec [⟨0x70#u32,false,0#u64,none⟩,⟨0x70#u32,false,0#u64,none⟩]}

theorem good : WellFormed file where
  symbols := by decide +kernel
  names := by decide +kernel
  tables := by decide +kernel
  segments := rfl
  code := rfl
  data := rfl
  custom := rfl
  codeFields := by intro x h; cases h
  dataFields := by intro x h; cases h
  customFields := by intro x h; cases h
  parts := by intro x h; cases h
  groups := by decide +kernel
  inits := by intro x h; cases h

theorem lacks : Unsymboled file 1 where
  function := by decide +kernel
  other := by decide +kernel
  none := by
    intro s m _ k e
    have : s = ⟨"t",.table,.undefined,some 0,0x10⟩ := by simpa [file] using m
    subst this
    cases e
    decide +kernel

theorem told : Says file (said object) [] := by
  constructor
  case symbols =>
    refine ⟨[plainSymbol ⟨5#u8,0x10#u32,0#u32,0#u64,0#u64,0#u32,own_⟩],[plainSymbol ⟨5#u8,0x90#u32,1#u32,0#u64,0#u64,0#u32,functions_⟩],by simp [said,object,WasmSmallLink.object],
      agree_cons ?_ agree_nil,.inr ⟨1,by simp [plainSymbol,name_functions,kindOf],lacks⟩⟩
    constructor
    case import_ =>
      intro k
      have one : (WasmLink.importsIn file.module .table)[0]? = some 0 := by decide +kernel
      constructor
      · intro h; cases h; exact ⟨rfl,.table,rfl,one⟩
      · rintro ⟨-,_,h,at_⟩; cases h; exact one.symm.trans at_
    all_goals simp [plainSymbol,kindOf,name_own]
    all_goals decide
  case ordered => exact ⟨rfl,.nil⟩
  case tableImports => simp [said,object,name_env,name_own,name_functions]; rfl
  case tables => simp [said,object]; rfl
  case comdats => exact agree_nil
  all_goals simp [said,object,WasmSmallLink.object,file,module_]
  all_goals rfl

/-- **The object with the reference stands for the file with it.** -/
theorem read : WasmChosen.Stands (WasmTabledSaid.completed file) object ∧ WasmChosen.Read (WasmTabledSaid.completed file) object :=
  WasmTabledSaid.completed_said good told (by decide +kernel) WasmModel.unrejected fun _ => by simp [object,WasmSmallLink.object,file]

/-- The reference in each file of the small link. -/
def all_ (o : ObjectFile) : ObjectFile := {o with symbols := o.symbols.push (reference 0)}

/-- **The Lean linker selects the same with them.** -/
theorem same_link : WasmReplay.CommandLine.Links (WasmSmallOrder.inputs.map (WasmReplay.Tabled.given all_)) [] {WasmSmallLink.small with files := WasmSmallLink.small.files.map all_} := by
  refine WasmReplay.Tabled.links_so (fun o => .inr ⟨0,rfl⟩) WasmSmallFollowed.links (fun x m a b c e => by subst e; simp [WasmSmallOrder.inputs] at m) ?_
  have clear : ∀ o ∈ [WasmSmallLink.caller',WasmSmallLink.callee',WasmSmallLink.inline'], WasmReplay.Tabled.Clear o := by unfold WasmReplay.Tabled.Clear; decide +kernel
  intro x m
  simp only [WasmSmallOrder.inputs,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl
  · intro o m
    simp only [List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at m
    subst m; exact clear _ (by simp)
  · exact clear _ (by simp)
  · exact clear _ (by simp)

#print axioms read
#print axioms same_link
end WasmTabledExample
