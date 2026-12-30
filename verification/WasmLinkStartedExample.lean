import WasmLinkStarted

/-! A module with shared memory, for which the assumptions about start-up code hold together: read-only data, thread-locals with and without a template,
and zeros that no segment has. -/
namespace WasmLink.Meaning.StartedExample

def pieces : List Chunk := [⟨some 0,1024,5,false⟩,⟨some 1,1032,4,true⟩,⟨none,1036,4,true⟩,⟨none,1040,8,false⟩]

/-- Global 1 has the address of the variable that no segment has. -/
def block : Block := ⟨1032,8,0,[(1,4)],[]⟩
def home : Home := ⟨false,none⟩
def flag : Nat := 1048

/-- A function without locals. -/
def body (os : List Op) : Bytes := 0::(os.flatMap Op.code ++ [0x0b])

/-- What Bald writes, with the code of `__wasm_init_memory` and `__wasm_init_tls`. -/
def output (memory thread : Bytes) : Module where
  types := #[⟨[],[]⟩,⟨[.i32],[]⟩]
  functions := #[⟨0,⟨memory.toArray⟩⟩,⟨1,⟨thread.toArray⟩⟩]
  memories := #[⟨1,some 1,true,false,none⟩]
  globals := #[⟨⟨.i32,true⟩,⟨#[0x41,0,0x0b]⟩⟩,⟨⟨.i32,true⟩,⟨#[0x41,0,0x0b]⟩⟩]
  start := some 0
  data := #[⟨.passive,⟨#[1,2,0,0,3]⟩⟩,⟨.passive,⟨#[4,0,0,0]⟩⟩]

def out : Module := output (body (block.startOps home flag pieces)) (body (block.threadOps false pieces))

theorem good : ∀ p ∈ pieces, p.Good out false [] := by
  intro p m
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  all_goals refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,fun s h => ?_⟩
  · cases h; exact ⟨_,rfl,by decide +kernel,by decide⟩
  · cases h; exact ⟨_,rfl,by decide +kernel,by decide⟩
  · cases h
  · cases h

theorem ready : block.Ready out home flag pieces where
  home := ⟨by decide +kernel,by decide +kernel,show homeBase out = .fixed by decide +kernel⟩
  small := by decide +kernel
  filled := good
  other := nofun
  base := by decide +kernel
  pointers := by decide +kernel
  plain _ := rfl
  aligned := by decide +kernel
  apart := by decide +kernel

theorem laid : Laid out block pieces where
  apart := by unfold Chunk.Apart; decide +kernel
  inside := by decide +kernel
  distinct := by decide +kernel
  shared := by decide +kernel
  passive := by
    intro d m i e
    have m : d ∈ [(⟨.passive,⟨#[1,2,0,0,3]⟩⟩ : WasmLink.Data),⟨.passive,⟨#[4,0,0,0]⟩⟩] := Array.mem_toList_iff.mpr m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> intro h <;> cases h

theorem starts : functionAt out 0 = some (⟨[],[]⟩,body (block.startOps home flag pieces)) := by decide +kernel
theorem inlined : inlined? out (body (block.startOps home flag pieces)) = some ([] ++ block.startOps home flag pieces) := by decide +kernel

/-- **Memory has what the pieces say.** -/
theorem fills : writes out = (pieces.map (·.store out)).reverse.map Store.write := ready.writes laid .nil rfl starts inlined

#print axioms fills
end WasmLink.Meaning.StartedExample
