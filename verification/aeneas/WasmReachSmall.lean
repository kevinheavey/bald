import WasmReachSaid
import WasmReachCases

/-! An object with a function that calls an import says what its file says, so the walk finds the call. -/
open Aeneas Aeneas.Std Result bald_wasm_gc_walk
open WasmLink (WellFormed)
open WasmLink.Plain (Says SaysSymbol Agree)
open WasmReachCases (vec slice object symbol chunk)
namespace WasmReachSaid.Example

private theorem vec_val {α : Type} (l : List α) (h) : (vec l h).val = l := Slice.from_val l h
private theorem slice_val {α : Type} (l : List α) (h) : (slice l h).val = l := Slice.from_val l h

/-- `call f`, with room for five bytes, and the end of the function. -/
def body : List Std.U8 := [0#u8,0x10#u8,0x80#u8,0x80#u8,0x80#u8,0x80#u8,0#u8,0x0b#u8]
def call : WasmReach.Reloc := ⟨0#u8,2#usize,1#u32,0#i64⟩
def main : WasmReach.Object := { object with
  imports := vec [⟨toStr "env",toStr "f",0#u32⟩]
  functions := vec [0#u32]
  symbols := vec [{ symbol with kind := 0#u8, flags := 0#u32, index := 1#u32, «name» := toStr "main" },
    { symbol with kind := 0#u8, flags := 0x10#u32, index := 0#u32, «name» := toStr "f" }]
  relocations := .Wide (vec [call])
  code := vec [{ chunk with bytes := slice body (by simp [body]; scalar_tac), relocs := ⟨0#usize,1#usize⟩ }] }

def file : WasmLink.ObjectFile := {(default : WasmLink.ObjectFile) with
  module := {types := #[⟨[],[]⟩], imports := #[⟨"env","f",.func 0⟩], functions := #[⟨0,⟨#[0,0x10,0x80,0x80,0x80,0x80,0,0x0b]⟩⟩]}
  symbols := #[⟨"main",.func,.index 1,none,0⟩,⟨"f",.func,.undefined,some 0,0x10⟩]
  code := #[#[⟨2,0,.symbol 1,0⟩]] }

theorem good : WellFormed file where
  symbols := by decide +kernel
  names := by decide +kernel
  tables := by decide +kernel
  segments := rfl
  code := rfl
  data := rfl
  custom := rfl
  codeFields := by
    intro x h
    simp [file] at h; subst h
    exact ⟨_,rfl,by decide +kernel,by decide +kernel,by decide +kernel,trivial⟩
  dataFields := by intro x h; cases h
  customFields := by intro x h; cases h
  parts := by intro x h; cases h
  groups := .nil
  inits := by intro x h; cases h

theorem found {b} : WasmReach.relocsOf main { chunk with bytes := b, relocs := ⟨0#usize,1#usize⟩ } = [call] := by
  obtain ⟨s,run,val,_⟩ := Straight.result (alloc.vec.Vec.index_Range_spec (vec [call]) ⟨0#usize,1#usize⟩ (by simp) (by simp [vec_val]))
  have copied : ∀ r : core.ops.range.Range Std.Usize, core.ops.range.CloneRange.clone core.clone.CloneUsize r = ok r := fun r => by
    simp [core.ops.range.CloneRange.clone]
  have cut : bald_wasm_object.object.Object.relocs main { chunk with bytes := b, relocs := ⟨0#usize,1#usize⟩ } = ok (.Wide s) := by
    unfold bald_wasm_object.object.Object.relocs
    rw [copied]
    simp only [bind_ok]
    have wide : bald_wasm_object.object.relocations.Relocations.slice main.relocations ⟨0#usize,1#usize⟩ =
        (do let r ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice _) (vec [call]) ⟨0#usize,1#usize⟩
            ok (bald_wasm_object.object.relocations.Records.Wide r)) := by
      unfold bald_wasm_object.object.relocations.Relocations.slice
      rfl
    rw [wide,run]; simp only [bind_ok]
  unfold WasmReach.relocsOf
  rw [cut]
  show s.val = [call]
  rw [val]; simp [vec_val,List.slice]

theorem names : nameOf (toStr "env") = "env" ∧ nameOf (toStr "f") = "f" ∧ nameOf (toStr "main") = "main" := by decide +kernel

theorem agree_nil {α β : Type} {R : α → β → Prop} : Agree R [] [] := ⟨rfl,fun i a b h => by cases h⟩
theorem agree_cons {α β : Type} {R : α → β → Prop} {a b l l'} (h : R a b) (t : Agree R l l') : Agree R (a::l) (b::l') := by
  refine ⟨congrArg (·+1) t.1,fun i x y hx hy => ?_⟩
  cases i with
  | zero => cases hx; cases hy; exact h
  | succ i => exact t.2 i x y hx hy

theorem main_says : Says file (said main) [] := by
  obtain ⟨env,f,main_⟩ := names
  constructor
  case functionImports => simp only [said,main,vec_val,List.map_cons,List.map_nil,plainImport,env,f]; rfl
  case symbols =>
    refine ⟨_,[],(List.append_nil _).symm,?_,.inl rfl⟩
    simp only [said,main,vec_val,List.map_cons,List.map_nil]
    refine agree_cons ?_ (agree_cons ?_ agree_nil)
    · constructor <;> simp [plainSymbol,kindOf,main_]
    · constructor
      case import_ =>
        intro k
        have one : (WasmLink.importsIn file.module .func)[0]? = some 0 := by decide +kernel
        constructor
        · intro h; cases h; exact ⟨rfl,.func,rfl,one⟩
        · rintro ⟨-,_,h,at_⟩; cases h; exact one.symm.trans at_
      all_goals simp [plainSymbol,kindOf,f]
      all_goals decide
  case ordered => exact ⟨rfl,.nil⟩
  case comdats => exact agree_nil
  case code =>
    simp only [said,main,vec_val,List.map_cons,List.map_nil,plainChunk,recordsOf]
    have := found (b := slice body (by simp [body]; scalar_tac))
    unfold main at this
    rw [this]
    simp only [file,slice_val,List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,WasmLink.Plain.chunk]
    have fixups_ : fixup call = ⟨2,0,.symbol 1,0⟩ := by decide +kernel
    have bytes_ : LinkBytes.bytes body = ⟨#[0,0x10,0x80,0x80,0x80,0x80,0,0x0b]⟩ := by decide +kernel
    rw [fixups_,bytes_]
    simp [WasmLink.Plain.tabled]
    decide
  all_goals simp [said,main,vec_val,file]
  all_goals rfl

def link : WasmLink.Meaning.Link := {(default : WasmLink.Meaning.Link) with files := #[file]}

/-- Another object comes before `main` in Bald's list. -/
theorem saying : Saying [object,main] link (·+1) := by
  intro f x h
  match f with
  | 0 => cases h; exact ⟨good,main,[],rfl,main_says.unmarked⟩
  | f+1 => cases h

/-- The call from `main` is a relocation that the walk follows. -/
theorem call_read : ∃ o c, [object,main][1]? = some o ∧ o.code.val[0]? = some c ∧ ∃ k ∈ WasmReach.named (WasmReach.relocsOf o c), k.val = 1 := by
  obtain ⟨o,c,ho,hc,all_⟩ := (reads_said saying).code 0 1 file 0 [⟨2,0,.symbol 1,0⟩] rfl (by decide +kernel) (by decide +kernel)
  exact ⟨o,c,ho,hc,all_ ⟨2,0,.symbol 1,0⟩ (by simp) (by decide) 1 rfl⟩

/-- `main` has number 1, after the import. -/
theorem numbered : WasmReach.Numbered main := numbered_said good main_says.unmarked

/-- `main` is a symbol of Bald's that defines something. -/
theorem main_mirrored : ∃ t, main.symbols.val[0]? = some t ∧ t.kind.val ≠ 3 ∧ ¬WasmReach.Undefined t := by
  have all_ : WasmReach.Mirrors [object,main] [true,true] link (·+1) := by
    refine mirrors_said saying fun r s h _ _ => ?_
    obtain ⟨f,i⟩ := r
    match f with
    | 0 => exact ⟨rfl,fun o t ho _ d => by cases ho; exact d.1 rfl⟩
    | f+1 => cases h
  obtain ⟨-,o,t,ho,ht,kind,own,-⟩ := all_.defined (0,0) ⟨"main",.func,.index 1,none,0⟩ rfl (by decide +kernel) (by decide)
  cases ho
  exact ⟨t,ht,kind,own⟩

#print axioms call_read
#print axioms numbered
#print axioms main_mirrored
end WasmReachSaid.Example
