import LinkBatchSymbols

/-! Both views share the ELF local/global boundary. A global ID
selects the symbol slot of its owner in the normalized defining
file. A weak miss has no definition. The view is fixed before
the relocation loop begins. -/
open Aeneas Aeneas.Std Result Direct Relr.Extracted.Reader
open Direct.bald_input_types Direct.bald_resolve_types
open LinkReference.Dispatch LinkReference.Dispatch.Sizes
namespace LinkReference.Batch.Symbols
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

private def one {α : Type} (x : α) : Slice α := ⟨1,.cons x .nil,by scalar_tac⟩

private def blank : Global := by
  repeat' first | exact default | exact ⟨0⟩ | constructor!

private def header : bald_elf_abi.Shdr :=
  ⟨0#u32,1#u32,2#u64,0#u64,0#u64,1#u64,0#u32,0#u32,1#u64,0#u64⟩

private def symbol (t : Destination) : bald_elf_abi.Sym :=
  ⟨1#u32,17#u8,0#u8,1#u16,t.address,t.size⟩

private def winner (s : Symbols) (n : Std.U32) : Global :=
  let t := s.rows[n.val]?.join.getD Binding.nullTarget
  { blank with «def» := if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ }

private def owner (s : Symbols) (o : ObjectFile) :=
  { o with symbols := s.slice symbol, sections := one header, first_global := s.firstGlobal }

private def res (s : Symbols) (r : Direct.bald_resolve_types.Resolution) :=
  { r with
    file_globals := ⟨one s.row⟩
    globals := ⟨s.byGlobal s.winner⟩
    discarded_dynamic_sizes := ⟨0⟩
    defsym_aliases := ⟨0,.nil,Nat.zero_le _⟩ }

def configure (s : Symbols) (x : ApplyInput) : ApplyInput :=
  let file := s.owner x.obj
  { x with
    obj := file
    job := { x.job with «section» := ⟨0#u32,0#u32⟩ }
    resolution := s.res x.resolution
    layout := { profile x.layout with
      arch := .X86_64
      files := one file
      global_flags := s.byGlobal (fun _ => 0#u8)
      deletions := { x.layout.deletions with «map» := ⟨0⟩ } } }

variable {s : Symbols} {n : Std.U32} {t : Destination}

private theorem zero : (index 0#u32).val = 0 := by unfold index; scalar_tac

theorem global (x : ApplyInput) (hit : s.rows[n.val]? = some (some t))
    (gl : s.firstGlobal.val ≤ n.val) {m : Std.U32} (ownerId : s.owners.val[(s.redirect n).val]? = some m) :
    Row (s.owner x.obj) (s.res x.resolution) ⟨0#u32,n⟩ (s.redirect n) (s.winner m) := by
  refine ⟨by simpa [owner,index] using gl, ⟨s.row,?_,?_⟩,?_⟩
  · change [s.row][(index 0#u32).val]? = _
    rw [zero]; rfl
  · simpa [owner,index] using globalId hit gl
  · change (s.byGlobal s.winner).val[(index (s.redirect n)).val]? = _
    simp [byGlobal,index,ownerId]

theorem owner_size (x : ApplyInput) {id : Std.U32} {o : Option Destination}
    (atId : s.owners.val[id.val]? = some n) (hit : s.rows[n.val]? = some o) :
    ∃ g, (s.configure x).resolution.globals.val[id.val]? = some g ∧
      g.def = (if (o.getD Binding.nullTarget).weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩) ∧
      ∃ file, (s.configure x).layout.files.val[0]? = some file ∧
        Entry file ⟨0#u32,n⟩ (o.getD Binding.nullTarget).size := by
  refine ⟨s.winner n,?_,?_,s.owner x.obj,rfl,symbol (o.getD Binding.nullTarget),?_,rfl⟩
  · change (s.byGlobal s.winner).val[id.val]? = _
    simp [byGlobal,atId]
  · simp [winner,hit]
  · simp [owner,index,slice,hit]

private theorem present (s : Symbols) (x : ApplyInput) : FilePresent (s.configure x) := by
  refine ⟨s.row,?_⟩
  change [s.row][(index 0#u32).val]? = _
  rw [zero]; rfl

def prepared (x : ApplyInput) (tag : Std.U32) (hit : s.rows[n.val]? = some (some t))
    (weak : t.weak_undefined → t.size = 0#u64) : Prepared n tag t.size := by
  refine ⟨s.configure x,s.present x,fun _ => ⟨⟨rfl,rfl,rfl,rfl,rfl,header,?_⟩,?_⟩⟩
  · change [header][(index 0#u32).val]? = some header
    rw [zero]; rfl
  have atRow : Entry (s.owner x.obj) ⟨0#u32,n⟩ t.size := by
    refine ⟨symbol t,?_,rfl⟩
    simpa [owner,index] using entry symbol hit
  let _ := queries
  by_cases gl : s.firstGlobal.val ≤ n.val
  · obtain ⟨m,ownerId,chosen⟩ := s.preserves hit gl
    refine .fromGlobal (global x hit gl ownerId) ?_ rfl ⟨0#u8,?_,by decide⟩
    · have target : (s.winner m).def =
          if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,m⟩ := by
        simp [winner,chosen]
      rw [target]
      split
      · rename_i undef
        rw [weak undef]
        exact .weak (by rfl)
      · refine .defined (file := s.owner x.obj) ?_ ⟨symbol t,?_,rfl⟩
        · change [s.owner x.obj][(index 0#u32).val]? = _
          rw [zero]; rfl
        · simpa [owner,index] using entry symbol chosen
    · have inside := (List.getElem?_eq_some_iff.mp ownerId).1
      simp [configure,profile,index,byGlobal,inside]
  · exact .fromLocal (by simp [configure,owner,index]; omega) atRow

end LinkReference.Batch.Symbols
