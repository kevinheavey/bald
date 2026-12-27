import IncrementalElfLeads
import IncrementalElfNamesCases

/-! Two E8 calls to the same symbol at different offsets. Exercise the
real writer and jump generator on success and refusal. -/
open Aeneas Aeneas.Std Result IncrementalElfNames bald_elf_replace_arch
open IncrementalElfNames.Cases (key weak fresh)
namespace IncrementalElfLeads.Cases

def caller : Site := (9#u32,1)
def strings : Strings := fun f i => if f = 9#u32 ∧ i.val = 1 then key else []
def call (i : Std.U64) : Rel := ⟨i,1#u32,2#u32,(-4)#i64⟩
def text : Section where
  index := 1#usize
  relas := .from [call 1#u64,call 6#u64] (by simp; scalar_tac)
  symbols := .from [⟨0#u32,0#u8,0#u8,0#u32,0#u64,0#u64⟩,
    ⟨1#u32,18#u8,0#u8,0#u32,0#u64,0#u64⟩] (by simp; scalar_tac)

def input : Data :=
  .from [232#u8,0#u8,0#u8,0#u8,0#u8,232#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac)

def calls (buf : Data) : Calls := ⟨caller,strings,text,4096#u64,buf⟩

def write (pc : Std.U64) : Option (List Nat) := do
  let .ok (.Ok none,mid) := (fixup 4096#u64 (call 1#u64) pc input).match | none
  let .ok (.Ok none,out) := (fixup 4096#u64 (call 6#u64) pc mid).match | none
  some (octets out)

#guard write 8192#u64 == some [232,251,15,0,0,232,246,15,0,0]
#guard write 12288#u64 == some [232,251,31,0,0,232,246,31,0,0]

def rejects (i pc : Std.U64) : Bool :=
  match (fixup 4096#u64 (call i) pc input).match with
  | .ok (.Err _,buf) => octets buf == octets input
  | _ => false

#guard rejects 7#u64 8192#u64
#guard rejects 1#u64 4294967296#u64
#guard (jump 8192 [0xe9#u8,1#u8,0#u8,0#u8]).isNone
#guard (jump 8192 [0x90#u8,0#u8,0#u8,0#u8,0#u8]).isNone

private theorem step (i pc : Std.U64) (src : Data) (len : src.val.length = 10)
    (offset : i = 1#u64 ∨ i = 6#u64) (dest : pc = 8192#u64 ∨ pc = 12288#u64) :
    ∃ dst, Applied 4096#u64 (call i) pc src dst ∧ dst.val.length = 10 := by
  have ordinary : OrdinaryCall (call i) := by
    refine ⟨rfl,rfl,?_⟩
    rcases offset with rfl | rfl <;> simp [call] <;> scalar_tac
  have fits : Fits 4096#u64 (call i) pc src := by
    unfold Fits
    rw [len]
    rcases offset with rfl | rfl <;> rcases dest with rfl | rfl <;> decide
  obtain ⟨_,dst,run,_,_,bytes⟩ | ⟨miss,_⟩ := decision 4096#u64 (call i) pc src ordinary
  · refine ⟨dst,run,?_⟩
    have eq := congrArg List.length bytes
    have size (x : Int) : (encoded x).length = 4 := rfl
    simp only [List.length_append,size,List.length_drop,List.length_take,octets,List.length_map,len] at eq
    have bound := fits.2
    omega
  · exact absurd fits miss

theorem written (pc : Std.U64) (dest : pc = 8192#u64 ∨ pc = 12288#u64) :
    ∃ dst, Fixed Applied (calls dst) (fun _ => pc) := by
  obtain ⟨mid,first,len⟩ := step 1#u64 pc input rfl (.inl rfl) dest
  obtain ⟨dst,second,_⟩ := step 6#u64 pc mid len (.inr rfl) dest
  refine ⟨dst,input,.cons first ?_ (.cons second ?_ .nil)⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    decide
  · intro _ h; cases h

theorem installed : ∃ code, Machine.thunk .X86_64 true 8192#u64 12288#u64 = ok (.Ok code) := by
  obtain ⟨r,eq,spec⟩ := thunk_exact true 8192#u64 12288#u64
  cases r with
  | Ok code => exact ⟨code,eq⟩
  | Err => exact False.elim (spec 4087#i32 (by unfold Reaches; decide))

theorem too_far : ∃ msg, Machine.thunk .X86_64 false 8192#u64 4294967296#u64 = ok (.Err msg) := by
  apply refused
  intro d
  have lo : -2^31 ≤ d.val := by scalar_tac
  have hi : d.val < 2^31 := by scalar_tac
  change ¬ Reaches (8192 + 5) d.val 4294967296
  unfold Reaches
  omega

#print axioms written
#print axioms installed
#print axioms too_far
end IncrementalElfLeads.Cases
