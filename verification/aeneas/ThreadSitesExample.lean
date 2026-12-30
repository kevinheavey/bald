import SiteExample
import ThreadMarks
/-! The words of `SiteExample` that hold the offset of a thread-local variable, and a second file that needs no search for them. -/
open Aeneas Aeneas.Std Result bald_layout_dyn_inputs AllPaths SiteExample DroppedSites
open bald_input_types (ObjectFile)
namespace ThreadSitesExample

theorem left : Every (bald_reloc_recovery.tls.retain files names flags 0#usize sites) fun left => Leaves file (Own files names flags 0#usize file) sites.val left.val :=
  thread_targets files names flags 0#usize sites file (by simp [Slice.index_usize,files]) rfl

/-- The reader noted that the file has no thread-local symbol. -/
@[instance_reducible] def noted : ForeignCalls World := ⟨fun _ _ => ok (.Ok (.Full rows)),fun _ => ok (some false),fun _ _ => ok (() : Unit),fun _ _ => fail .panic,fun _ _ _ _ _ _ => fail .panic,fun _ _ _ _ _ => fail .panic,fun _ _ _ _ => fail .panic⟩
/-- Its globals are the first and the third of `names`, which aren't thread-local. -/
def plain : ObjectFile (σ := World) := { bare with
  e_machine := 62#u16, first_global := 2#usize
  symbols := .from [symbol 0#u8 0#u16,symbol 1#u8 1#u16,symbol 0x11#u8 0#u16,symbol 0x10#u8 0#u16] (by simp; scalar_tac) }
def both : Slice (ObjectFile (σ := World)) := .from [file,plain] (by simp; scalar_tac)
def shared : bald_resolve_types.Resolution (σ := World) := { names with
  file_globals := .from [.from [0#u32,1#u32,2#u32] (by simp; scalar_tac),.from [0#u32,2#u32] (by simp; scalar_tac)] (by simp; scalar_tac) }

/-- **The search of the second file may be left out.** -/
theorem spared (par : bald_par.Par) : Every (bald_reloc_recovery.tls.tls_globals par both shared flags) fun bits =>
    Every (@bald_reloc_recovery.tls.keeps_all World _ noted both shared (alloc.vec.Vec.deref bits) 1#usize) fun yes => yes = true → ∀ n, ¬ Own both shared flags 1#usize plain n :=
  @skipped World _ noted par both shared flags 1#usize plain (by simp [Slice.index_usize,both]) fun _ y m thread => by
    have kind : bald_elf_types.STT_TLS = 6#u8 := by unfold bald_elf_types.STT_TLS; rfl
    have a : (1#u8 : Std.U8) &&& 15#u8 = 1#u8 := by decide
    have b : (0x11#u8 : Std.U8) &&& 15#u8 = 1#u8 := by decide
    have c : (0x10#u8 : Std.U8) &&& 15#u8 = 0#u8 := by decide
    have d : (0#u8 : Std.U8) &&& 15#u8 = 0#u8 := by decide
    simp only [plain,Slice.from_val,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> simp [bald_elf_abi.Sym.sym_type,symbol,kind,a,b,c,d] at thread

-- Bald spares the second file. The first names the thread-local variable, so it would be searched whatever its reader noted.
#guard ([0#usize,1#usize].map fun f => match (do
    let bits ← bald_reloc_recovery.tls.tls_globals .alone both shared flags
    @bald_reloc_recovery.tls.keeps_all World _ noted both shared (alloc.vec.Vec.deref bits) f).match with
  | .ok yes => some yes
  | _ => none) = [some false,some true]

#print axioms left
#print axioms spared
end ThreadSitesExample
