import RunForward
import WalkVisible
import SymbolStepCases

/-! An example for the visibility of a name: a file refers to it as hidden, a weak definition is protected, and the strong definition has the
default visibility. Bald's loop makes the name hidden. -/
open Aeneas Aeneas.Std Result bald_resolve_walk SymbolStepCases RunForward
namespace WalkVisibleExample
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def reference : bald_elf_abi.Sym := ⟨1#u32,0x10#u8,2#u8,0#u16,0#u64,0#u64⟩
def weak : bald_elf_abi.Sym := ⟨1#u32,0x20#u8,3#u8,1#u16,0#u64,0#u64⟩
def strong : bald_elf_abi.Sym := ⟨1#u32,0x10#u8,0#u8,1#u16,0#u64,0#u64⟩

def inputs : Inputs (σ := Unit) := ⟨list [file 1#u32 reference,file 2#u32 weak,file 3#u32 strong],list [none,none,none],⟨false,false⟩⟩
def nothing : ShardNotes := ⟨⟨alloc.vec.Vec.new _⟩,alloc.vec.Vec.new _,alloc.vec.Vec.new _,false⟩

theorem binds : (16#u8 >>> 4#i32 : Result Std.U8) = ok 1#u8 := rfl
theorem binds' : (32#u8 >>> 4#i32 : Result Std.U8) = ok 2#u8 := rfl

theorem apart_ : (bald_resolve_types.UniqueState.NONE = bald_resolve_types.UniqueState.SELECTED) = False :=
  eq_false fun e => absurd (congrArg (fun x : Std.U8 => x.val) (show (0#u8 : Std.U8) = 1#u8 from by
    simp [bald_resolve_types.UniqueState.NONE,bald_resolve_types.UniqueState.SELECTED] at e)) (by decide)

theorem runs : ∃ out g, walk_shard SymbolStepCases.table reports inputs none (list []) nothing [] = ok out ∧ out.1 = some g ∧ g.rank = 3#u8 := by
  forward [walk_shard,SymbolStepCases.table,reports,inputs,list,file,reference,weak,strong,nothing,fresh,binds,binds',apart_,Std.U32.rMax,
    bald_elf_abi.SHN_ABS,bald_elf_abi.SHN_COMMON,bald_elf_abi.SHN_UNDEF,bald_elf_types.SHF_EXCLUDE,bald_elf_types.SHF_TLS,bald_elf_types.SHN_LORESERVE,bald_elf_types.SHN_UNDEF,bald_elf_types.SHN_XINDEX,bald_elf_types.STB_GNU_UNIQUE,bald_elf_types.STB_WEAK,bald_elf_types.STT_NOTYPE,bald_elf_types.STT_TLS,bald_resolve_types.RANK_COMMON,bald_resolve_types.RANK_STRONG,bald_resolve_types.RANK_UNDEF,bald_resolve_types.RANK_WEAK,bald_resolve_types.StrongReference.FILE_BASE,bald_resolve_types.TLS_COMMON,bald_resolve_types.TLS_PLAIN_REFERENCE,bald_resolve_types.TLS_REFERENCE]

/-- Each file has one symbol, and all have the name 0. -/
def on : Contents := ⟨fun _ => (0,1),fun _ _ => ⟨0#usize,(0#u32 : Std.U32),false⟩,fun _ => false⟩
def shows (t : Option (bald_resolve_types.Global (σ := Unit))) (n : Nat) : Option (bald_resolve_types.Global (σ := Unit)) := if n = 0 then t else none

theorem lawful : Lawful SymbolStepCases.table on shows (fun _ _ _ => True) where
  enter _ _ _ _ _ _ _ ran := by simp only [SymbolStepCases.table,ok.injEq] at ran; cases ran; exact ⟨rfl,rfl,trivial⟩
  excludes _ _ _ _ _ ran := by simp only [SymbolStepCases.table,ok.injEq] at ran; cases ran; rfl
  number _ _ _ _ _ _ _ _ ran := by simp only [SymbolStepCases.table,ok.injEq] at ran; cases ran; exact ⟨rfl,by decide,rfl,trivial⟩
  global t _ _ _ _ _ _ _ ran := by
    simp only [SymbolStepCases.table,ok.injEq] at ran; cases ran
    constructor
    · cases t
      · exact .inr ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
      · exact .inl rfl
    · intro g _ _
      refine ⟨trivial,?_⟩
      funext n
      change shows (some g) n = Function.update (shows t) 0 (some g) n
      by_cases h : n = 0 <;> simp [shows,h]

/-- **The name is hidden**, as the reference asks: neither the weak definition nor the one that wins decides. -/
theorem hidden : ∃ out g, walk_shard SymbolStepCases.table reports inputs none (list []) nothing [] = ok out ∧ out.1 = some g ∧
    g.rank = 3#u8 ∧ g.visibility.val = 2 := by
  obtain ⟨out,g,run,some_,rank⟩ := runs
  refine ⟨out,g,run,some_,rank,?_⟩
  rw [walk_visible (n := 0) lawful (fun h => by cases h) (by decide) (fun p g made => ?_) trivial (fun n => by simp [shows]) run (.inr (.inr (by decide +kernel))) some_]
  · decide +kernel
  · obtain ⟨t,f,a,back,_,_,rfl,ran,none_⟩ := made
    have none_ : t = none := none_
    subst none_
    simp only [SymbolStepCases.table,ok.injEq] at ran
    rw [← (Prod.mk.inj ran).1]; rfl

#print axioms hidden
end WalkVisibleExample
