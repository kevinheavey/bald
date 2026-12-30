import WasmParseCases
import WasmParseRelocated
import WasmParseExportsExample

/-! An object with a function that calls an import, and what Bald reads in it. LLD, Bald and the Lean linker all link it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_parse LinkBytes RunForward
open WasmLink (Module ObjectFile)
namespace WasmParse.Example
set_option linter.unusedSimpArgs false

deriving instance DecidableEq for WasmLink.Definition, WasmLink.Symbol, WasmLink.Function, WasmLink.Global, WasmLink.Export, WasmLink.Placement, WasmLink.Element, WasmLink.Data, WasmLink.Custom, WasmLink.Module

/-- What comes after the header: a type, an import, a function, its body, the linking section and one relocation. -/
def after : List Std.U8 := [1#u8,4#u8,1#u8,96#u8,0#u8,0#u8, 2#u8,9#u8,1#u8,3#u8,101#u8,110#u8,118#u8,1#u8,102#u8,0#u8,0#u8, 3#u8,2#u8,1#u8,0#u8,
  10#u8,10#u8,1#u8,8#u8,0#u8,16#u8,128#u8,128#u8,128#u8,128#u8,0#u8,11#u8,
  0#u8,23#u8,7#u8,108#u8,105#u8,110#u8,107#u8,105#u8,110#u8,103#u8,2#u8,8#u8,12#u8,2#u8,0#u8,0#u8,1#u8,4#u8,109#u8,97#u8,105#u8,110#u8,0#u8,16#u8,0#u8,
  0#u8,16#u8,10#u8,114#u8,101#u8,108#u8,111#u8,99#u8,46#u8,67#u8,79#u8,68#u8,69#u8,3#u8,1#u8,0#u8,4#u8,1#u8]
def input_ : Slice Std.U8 := .from after (by simp [after]; scalar_tac)

/-- `call f`, with room for five bytes. -/
def body : ByteArray := ⟨#[0,16,128,128,128,128,0,11]⟩
def module_ : Module := { types := #[⟨[],[]⟩], imports := #[⟨"env","f",.func 0⟩], functions := #[⟨0,body⟩] }

/-! ### The sections -/

def both (b : Slice Std.U8) : Result (Answer bald_wasm_object_sections.Module) := do
  let r ← bald_wasm_object_sections.frames b
  match r with
  | .Ok f => bald_wasm_object_sections.module f
  | .Err e => ok (.Err e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem accepted : ∃ o, both input_ = ok (.Ok o) := by
  unfold both bald_wasm_object_sections.frames
  forward [input_,after]

theorem parts_read : ∃ parts, WasmLink.Tables.frames.get (bytes input_.val) = .ok parts ∧ WasmLink.Tables.tables (parts.toList.filter (·.1 != 0)) #[] = .ok module_ := by
  have : (match WasmLink.Tables.frames.get (bytes after) with
      | .ok parts => decide (WasmLink.Tables.tables (parts.toList.filter (·.1 != 0)) #[] = .ok module_)
      | .error _ => false) = true := by decide +kernel
  rw [input_,Slice.from_val]
  split at this
  · next parts found => exact ⟨parts,found,of_decide_eq_true this⟩
  · cases this

/-- Bald finds the import, the function with its type, and its body. -/
theorem sections_found : ∃ f o parts, bald_wasm_object_sections.frames input_ = ok (.Ok f) ∧ bald_wasm_object_sections.module f = ok (.Ok o) ∧
    ModuleHeld parts o module_ := by
  obtain ⟨o,run⟩ := accepted
  obtain ⟨parts,found,made⟩ := parts_read
  obtain ⟨_,first,⟨f,rfl,-,_,second,⟨o',rfl,held⟩ | ⟨e,rfl⟩⟩ | ⟨e,rfl⟩⟩ := sections_read input_ found made
  · exact ⟨f,o',_,first,second,held⟩
  · exact absurd (WasmRun.same ((show both input_ = ok (.Err e) from (Straight.pass first _).trans second).symm.trans run)) (by simp)
  · exact absurd (WasmRun.same ((show both input_ = ok (.Err e) from Straight.pass first _).symm.trans run)) (by simp)

/-! ### The linking section -/

def vec {T : Type} (l : List T) (h : l.length ≤ 100 := by decide) : alloc.vec.Vec T := .from l (by scalar_tac)
/-- The function's body, two bytes after the start of its section. -/
def chunk : Part := { WasmParseCases.segment with bytes := .from [0#u8,16#u8,128#u8,128#u8,128#u8,128#u8,0#u8,11#u8] (by simp; scalar_tac), start := 2#u32 }
/-- Bald's object when it comes to the linking section. -/
def before : Object :=
  { WasmParseCases.object with imports := vec [⟨toStr "env",toStr "f",0#u32⟩], functions := vec [0#u32], code := vec [chunk], data := vec [] }

def linking : Slice Std.U8 := .from [2#u8,8#u8,12#u8,2#u8,0#u8,0#u8,1#u8,4#u8,109#u8,97#u8,105#u8,110#u8,0#u8,16#u8,0#u8] (by simp; scalar_tac)
def ids : Slice Std.U8 := .from [1#u8,2#u8,3#u8,10#u8,0#u8,0#u8] (by simp; scalar_tac)
def symbols_ : _root_.Array WasmLink.Symbol := #[⟨"main",.func,.index 1,none,0⟩,⟨"f",.func,.undefined,some 0,0x10⟩]

theorem before_referred (m : Module) (imports : m.imports = module_.imports) (functions : m.functions = module_.functions) 
    (none_ : m.globals = #[] ∧ m.tags = #[] ∧ m.tables = #[] ∧ m.data = #[]) :
    Referred before m := by
  obtain ⟨a,b,c,d⟩ := none_
  constructor
  case functions =>
    rw [imports]
    exact .cons ⟨by decide +kernel,by decide +kernel,rfl⟩ .nil
  case ownFunctions => rw [functions]; rfl
  case ownGlobals => rw [a]; rfl
  case ownTags => rw [b]; rfl
  case ownTables => rw [c]; rfl
  case data => rw [d]; rfl
  all_goals rw [imports]; exact .nil

theorem divided {n h} : (num .Usize n h / 3#usize : Result Std.Usize) = ok (num .Usize (n / 3) (Nat.lt_of_le_of_lt (Nat.div_le_self n 3) h)) := by
  obtain ⟨z,run,v⟩ := UScalar.div_spec (num .Usize n h) (y := 3#usize) (by decide)
  rw [run]; exact congrArg ok (UScalar.eq_of_val_eq v)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem linking_accepted : ∃ l o, parse.linking_section linking ids before = ok (.Ok l,o) := by
  unfold parse.linking_section
  forward [divided,linking,ids,before,vec,chunk,WasmParseCases.object,WasmParseCases.segment]

/-- The sections of the file, as the Lean linker finds them. Their places and most contents don't count here. -/
def listed : _root_.Array WasmLink.Section := #[⟨1,0,0,.empty⟩,⟨2,0,0,.empty⟩,⟨3,0,0,.empty⟩,⟨10,0,0,.empty⟩,⟨0,0,0,.empty⟩,⟨0,0,0,.empty⟩]

/-- Bald has the symbols of the file. -/
theorem linking_found : ∃ l o, parse.linking_section linking ids before = ok (.Ok l,o) ∧
    LinkingHeld (WasmLink.number module_ listed) before o l symbols_.toList none [] [] := by
  obtain ⟨l,o,run⟩ := linking_accepted
  have found : WasmLink.Tables.frames.get ((bytes linking.val).extract 1 (bytes linking.val).size) = .ok #[(8,⟨#[2,0,0,1,4,109,97,105,110,0,16,0]⟩)] := by
    rw [linking,Slice.from_val]; decide +kernel
  obtain ⟨_,_,run',⟨l',rfl,held⟩ | ⟨e,rfl⟩⟩ := linking_held (before_referred module_ rfl rfl ⟨rfl,rfl,rfl,rfl⟩) (ss := listed) linking ids rfl (by show 1 + 0 + 0 + 0 ≤ _; scalar_tac)
    (start := 1) (by rw [linking,Slice.from_val]; decide +kernel) found (xs := symbols_)
    (show WasmLink.whole (WasmLink.vec (WasmLink.symbolEntry (WasmLink.number module_ listed))) ⟨#[2,0,0,1,4,109,97,105,110,0,16,0]⟩ = .ok symbols_ by decide +kernel)
    (absent := #[]) (sg := #[]) rfl (cs := #[]) rfl (is_ := #[]) rfl
  · exact ⟨l',_,run',held⟩
  · exact absurd (WasmRun.same (run'.symm.trans run)) (by simp)

/-! ### The relocations -/

/-- `WasmLink.repeated` without hashes, which the kernel cannot compute. -/
def again {α : Type} [BEq α] : List α → List α → Option α
  | [],_ => none
  | x::xs,seen => if seen.contains x then some x else again xs (x::seen)

theorem again_same {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] (xs : List α) : WasmLink.repeated xs ∅ = again xs [] := by
  suffices ∀ (s : Std.HashSet α) l, (∀ x, s.contains x = l.contains x) → WasmLink.repeated xs s = again xs l from this ∅ [] (by simp)
  induction xs with
  | nil => intro s l _; rfl
  | cons x xs ih =>
    intro s l h
    rw [WasmLink.repeated,again,h]
    split
    · rfl
    · exact ih _ _ fun y => by rw [Std.HashSet.contains_insert,h,List.contains_cons,Bool.beq_comm]

deriving instance DecidableEq for WasmLink.Fixup

def file : ByteArray := ⟨#[0,97,115,109,1,0,0,0]⟩ ++ bytes after
def list_ : Slice Std.U8 := .from [3#u8,1#u8,0#u8,4#u8,1#u8] (by simp; scalar_tac)
def payloads : Slice (Slice Std.U8) := .from [list_] (by simp; scalar_tac)
/-- Bald's object when it comes to the relocations: with its symbols. -/
def named_ : Object := { before with symbols := vec [{ WasmParseCases.target 0#u8 with index := 1#u32 },{ WasmParseCases.target 0#u8 with flags := 0x10#u32 }] }

/-- What the Lean linker reads. The one relocation is that of the call. -/
theorem file_read : ∃ x ss, WasmLink.readWritten "" file = .ok x ∧ WasmLink.readLayout file = .ok (x.module,ss) ∧ x.module.functions = #[⟨0,body⟩] ∧
    x.module.data = #[] ∧ x.code = #[#[⟨2,0,.symbol 1,0⟩]] ∧ ss.toList.map (fun s => (s.id,if s.id = 10 then s.contents else .empty)) =
      [(1,.empty),(2,.empty),(3,.empty),(10,⟨#[1,8] ++ body.data⟩),(0,.empty),(0,.empty)] ∧ (x.module.customs.toList.filter WasmLink.Parse.isList).map (·.data) = [bytes list_.val] := by
  have : (match WasmLink.readWritten "" file,WasmLink.readLayout file with
      | .ok x,.ok (m,ss) => decide (m = x.module ∧ x.module.functions = #[⟨0,body⟩] ∧ x.module.data = #[] ∧ x.code = #[#[⟨2,0,.symbol 1,0⟩]] ∧
          ss.toList.map (fun s => (s.id,if s.id = 10 then s.contents else .empty)) =
            [(1,.empty),(2,.empty),(3,.empty),(10,⟨#[1,8] ++ body.data⟩),(0,.empty),(0,.empty)] ∧ (x.module.customs.toList.filter WasmLink.Parse.isList).map (·.data) = [⟨#[3,1,0,4,1]⟩])
      | _,_ => false) = true := by
    simp only [WasmLink.readWritten,WasmLink.decodeObject,WasmLink.audit,again_same]
    decide +kernel
  rw [list_,Slice.from_val]
  split at this
  · next x m ss a b =>
    obtain ⟨rfl,rest⟩ := of_decide_eq_true this
    exact ⟨x,ss,a,b,rest⟩
  · cases this

theorem not_type : decide (read_discriminant bald_wasm_reloc_field.Operand.Function = read_discriminant bald_wasm_reloc_field.Operand.Type) = false :=
  decide_eq_false (by simp [Discriminant.read_discriminant,bald_wasm_reloc_field.Operand.read_discriminant])
theorem first_ : UScalar.wrapping_add core.num.Usize.MAX 1#usize = num .Usize 0 (by simp) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq]
  show (Std.Usize.max + 1) % UScalar.size .Usize = 0
  have : UScalar.size .Usize = Std.Usize.max + 1 := by
    have := Nat.two_pow_pos Std.Usize.numBits
    rw [UScalar.size_UScalarTyUsize,Std.Usize.size_def,Std.Usize.max_def]; omega
  rw [this,Nat.mod_self]
theorem takes_function : bald_wasm_reloc_field.Operand.Function.accepts 0#u8 = ok true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem relocations_accepted : ∃ o, bald_wasm_input_relocs.input_relocs.read_relocations named_ ids payloads = ok (.Ok (),o) := by
  unfold bald_wasm_input_relocs.input_relocs.read_relocations bald_wasm_input_relocs.input_relocs.decode_relocations
    bald_wasm_input_relocs.input_relocs.decode_relocations_loop
  -- Its equations are about `settle`, which has no model that returns.
  delta bald_wasm_input_relocs.input_relocs.decode_relocations_loop.body
  forward [divided,first_,not_type,takes_function,alloc.vec.Vec.reserve,payloads,list_,ids,named_,before,vec,chunk,WasmParseCases.object,WasmParseCases.segment,WasmParseCases.target]

theorem waits {x : ObjectFile} {ss : _root_.Array WasmLink.Section} (functions : x.module.functions = #[⟨0,body⟩]) (data : x.module.data = #[])
    (there : ss.toList.map (fun s => (s.id,if s.id = 10 then s.contents else .empty)) =
      [(1,.empty),(2,.empty),(3,.empty),(10,⟨#[1,8] ++ body.data⟩),(0,.empty),(0,.empty)]) : Waits x ss ids named_ where
  ids_ := by
    have := congrArg (List.map Prod.fst) there
    rw [List.map_map] at this
    rw [ids,Slice.from_val]
    exact .trans (by decide +kernel) this.symm
  kinds_ := ⟨[.func,.func],.cons rfl (.cons rfl .nil)⟩
  code := by
    refine ⟨#[(2,body)],⟨by rw [functions]; decide +kernel,fun t s at_ id => ?_,fun none_ => ?_⟩,.cons ⟨rfl,rfl,?_⟩ .nil⟩
    · have here := congrArg (·[t]?) there
      simp only [List.getElem?_map,_root_.Array.getElem?_toList,at_,Option.map_some,id,ite_true] at here
      have is : s.contents = ⟨#[1,8] ++ body.data⟩ := by
        have mem := List.mem_of_getElem? here.symm
        simp at mem
        exact mem
      rw [is]; decide +kernel
    · have : (10,(⟨#[1,8] ++ body.data⟩ : ByteArray)) ∈ ss.toList.map (fun s => (s.id,if s.id = 10 then s.contents else .empty)) := by rw [there]; simp
      obtain ⟨s,mem,e⟩ := List.mem_map.mp this
      obtain ⟨t,lt,rfl⟩ := List.getElem_of_mem mem
      exact absurd (congrArg Prod.fst e) (none_ t _ (by simp))
    · show bytes chunk.bytes.val = body
      rw [chunk,Slice.from_val]; decide +kernel
  data := ⟨#[],⟨by rw [data]; rfl,fun t s at_ id => by
      have here := congrArg (·[t]?) there
      simp only [List.getElem?_map,_root_.Array.getElem?_toList,at_,Option.map_some,id] at here
      have mem := List.mem_of_getElem? here.symm
      simp at mem,fun _ => rfl⟩,.nil⟩
  globals := nofun
  custom := nofun
  apart := .nil
  few := by show 1 + 0 + 0 + 0 ≤ _; scalar_tac
  types := ⟨_,rfl⟩

/-- **Bald's object has the relocation of the call.** -/
theorem relocations_found : ∃ x ss o, WasmLink.readWritten "" file = .ok x ∧ x.code = #[#[⟨2,0,.symbol 1,0⟩]] ∧
    bald_wasm_input_relocs.input_relocs.read_relocations named_ ids payloads = ok (.Ok (),o) ∧
    RelocsHeld x ss ((x.module.customs.toList.filter WasmLink.Parse.isList).map WasmLink.Parse.listOf) named_ o := by
  obtain ⟨x,ss,read,layout,functions,data,code,there,lists⟩ := file_read
  obtain ⟨o,run⟩ := relocations_accepted
  obtain ⟨ss',layout',all_⟩ := object_relocations read
  obtain rfl : ss = ss' := congrArg Prod.snd (Except.ok.inj (layout.symm.trans layout'))
  obtain ⟨_,_,run',⟨l,rfl,held⟩ | ⟨e,rfl⟩⟩ := all_ (waits functions data there) payloads (by rw [lists,payloads,Slice.from_val]; rfl)
    (by rw [payloads,Slice.from_val]; show list_.val.length + 0 ≤ _; rw [list_,Slice.from_val]; simp; scalar_tac)
  · exact ⟨x,ss,_,read,code,run',held⟩
  · exact absurd (WasmRun.same (run'.symm.trans run)) (by simp)

#print axioms sections_found
#print axioms linking_found
#print axioms relocations_found
end WasmParse.Example
