import LinkBatchSymbols

/-! A normalized size view of the entire input symbol table. Preserve
the ELF local/global boundary and give each global reference an ID
equal to its symbol number. The size query can follow that ID to the
corresponding slot of the file of resolved definitions. A weak miss has
no definition. This view is fixed before the relocation loop begins. -/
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

private def ids (s : Symbols) := (List.range s.rows.length).map (scalar (ty := .U32))

private def row (s : Symbols) : Slice GlobalId :=
  .from (s.ids.drop s.firstGlobal.val) (by simp [ids]; have := s.fits; omega)

private def winner (s : Symbols) (n : Std.U32) : Global :=
  let t := s.rows[n.val]?.join.getD Binding.nullTarget
  { blank with «def» := if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ }

private def owner (s : Symbols) (o : ObjectFile) :=
  { o with symbols := s.slice symbol, sections := one header, first_global := s.firstGlobal }

private def res (s : Symbols) (r : Direct.bald_resolve_types.Resolution) :=
  { r with
    file_globals := ⟨one s.row⟩
    globals := .from (s.ids.map s.winner) (by simpa [ids] using s.fits)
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
      global_flags := s.slice (fun _ => 0#u8)
      deletions := { x.layout.deletions with «map» := ⟨0⟩ } } }

variable {s : Symbols} {n : Std.U32} {t : Destination}

private theorem zero : (index 0#u32).val = 0 := by unfold index; scalar_tac

private theorem idAt (hit : s.rows[n.val]? = some (some t)) :
    s.ids[n.val]? = some n := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have same : (scalar n.val : Std.U32) = n := by
    apply UScalar.eq_of_val_eq
    change (BitVec.ofNat 32 n.val).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by scalar_tac)]
  simp [ids,lt,same]

theorem global (x : ApplyInput) (hit : s.rows[n.val]? = some (some t))
    (gl : s.firstGlobal.val ≤ n.val) :
    Row (s.owner x.obj) (s.res x.resolution) ⟨0#u32,n⟩ n (s.winner n) := by
  refine ⟨by simpa [owner,index] using gl, ⟨s.row,?_,?_⟩,?_⟩
  · change [s.row][(index 0#u32).val]? = _
    rw [zero]; rfl
  · simpa [row,owner,index,List.getElem?_drop,Nat.add_sub_of_le gl] using idAt hit
  · simp [res,alloc.vec.Vec.from,alloc.vec.Vec.val,index,idAt hit]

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
  · refine .fromGlobal (global x hit gl) ?_ rfl ⟨0#u8,?_,by decide⟩
    · have target : (s.winner n).def =
          if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ := by
        simp [winner,hit]
      rw [target]
      split
      · rename_i undef
        rw [weak undef]
        exact .weak (by rfl)
      · refine .defined (file := s.owner x.obj) ?_ atRow
        change [s.owner x.obj][(index 0#u32).val]? = _
        rw [zero]; rfl
    · simpa [configure,profile,index] using entry (fun _ => 0#u8) hit
  · exact .fromLocal (by simp [configure,owner,index]; omega) atRow

end LinkReference.Batch.Symbols
