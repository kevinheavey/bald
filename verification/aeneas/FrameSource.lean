import EhFrame
import FrameParsed

/-! `Source` in `bald-eh-frame` answers what the walk over an input section asks: `Asks` holds for it. -/
open Aeneas Aeneas.Std Result bald_eh_frame
namespace FrameSource
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `bald-elf-abi` is translated for each caller. -/
def row (r : bald_eh_frame.bald_elf_abi.Rela) : _root_.bald_eh_frame_collect.bald_elf_abi.Rela := ⟨r.r_offset,r.r_info,r.r_addend⟩

def answer {K : Type} : core.result.Result K anyhow.Error → core.result.Result K (_root_.bald_eh_frame_collect.anyhow.Error (σ := FrameParsed.Shipped))
  | .Ok k => .Ok k
  | .Err _ => .Err ()

/-- The questions of the walk, as `bald-eh-frame-collect` sees them. -/
def input {I K : Type} (i : bald_eh_frame.bald_eh_frame_collect.walk.Input I K) : _root_.bald_eh_frame_collect.walk.Input (σ := FrameParsed.Shipped) I K where
  bald_eh_frame_runsliveTargetsInst := ⟨i.bald_eh_frame_runsliveTargetsInst.own,i.bald_eh_frame_runsliveTargetsInst.global,i.bald_eh_frame_runsliveTargetsInst.absolute⟩
  bald_eh_frame_runsrelocsOffsetsInst := ⟨i.bald_eh_frame_runsrelocsOffsetsInst.count,i.bald_eh_frame_runsrelocsOffsetsInst.offset⟩
  data := i.data
  rela s n := do let r ← i.rela s n; ok (row r)
  undefined := i.undefined
  empty := i.empty
  prefetch := i.prefetch
  key s a b c d := do let k ← i.key s a b c d; ok (answer k)

/-- The rows of a relocation table. -/
structure Table (t : bald_reloc_records.Relocations) (rs : List bald_elf_abi.Rela) : Prop where
  count : ∃ n, t.len = ok n ∧ n.val = rs.length
  get : ∀ i : Std.Usize, t.get i = ok rs[i.val]?

private theorem usize_get {T : Type} (s : Slice T) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get,core.slice.index.Usize.get]

theorem decoded (c : bald_reloc_records.CompactRela) : ∃ r, c.decode = ok r := by
  unfold bald_reloc_records.CompactRela.decode bald_reloc_records.KIND_BITS
  obtain ⟨w,sub,sub',_⟩ := Straight.minus32 ⟨(1#u32 : Std.U32).bv <<< 12⟩ 1#u32 (by decide)
  have wrap : Std.U32.wrapping_shl 1#u32 12#u32 = ⟨(1#u32 : Std.U32).bv <<< 12⟩ := rfl
  have one : (1#u32 : Std.U32) <<< 12#u32 = ok ⟨(1#u32 : Std.U32).bv <<< 12⟩ := Straight.shlBy _ _ (by decide)
  have down : c.info >>> 12#u32 = ok ⟨c.info.bv >>> 12⟩ := Straight.shrBy _ _ (by decide)
  have up (x : Std.U64) : x <<< 32#i32 = ok ⟨x.bv <<< 32⟩ := Straight.shl x 32#i32 (by decide)
  have all := And.intro one wrap
  have minus := And.intro sub sub'
  have steps := And.intro (And.intro all minus) (And.intro down up)
  simp only [lift,steps,bind_ok]
  exact ⟨_,rfl⟩

/-- The relocation that a compact row stands for. -/
noncomputable def full (c : bald_reloc_records.CompactRela) : bald_elf_abi.Rela := (decoded c).choose

theorem full_is (c : bald_reloc_records.CompactRela) : c.decode = ok (full c) := (decoded c).choose_spec

theorem full_table (rows : Slice bald_elf_abi.Rela) : Table (.Full rows) rows.val := by
  refine ⟨⟨_,rfl,by simp⟩,fun i => ?_⟩
  simp only [bald_reloc_records.Relocations.get,usize_get,bind_ok]
  cases rows.val[i.val]? <;> rfl

theorem compact_table (rows : Slice bald_reloc_records.CompactRela) : Table (.Compact rows) (rows.val.map full) := by
  refine ⟨⟨_,rfl,by rw [List.length_map]; exact Slice.len_val _⟩,fun i => ?_⟩
  simp only [bald_reloc_records.Relocations.get,usize_get,bind_ok,List.getElem?_map]
  cases rows.val[i.val]? with
  | none => rfl
  | some c =>
    simp only [core.option.Option.map,bald_reloc_records.Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,
      full_is,bind_tc_ok,Option.map]

/-- Both forms of a table have rows. -/
theorem table (t : bald_reloc_records.Relocations) : ∃ rs, Table t rs := by
  cases t with
  | Full rows => exact ⟨_,full_table rows⟩
  | Compact rows => exact ⟨_,compact_table rows⟩

theorem Table.at {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela} (h : Table t rs) {i : Std.Usize} {r : bald_elf_abi.Rela}
    (is : rs[i.val]? = some r) : t.at i = ok r := by
  unfold bald_reloc_records.Relocations.at
  rw [h.get,is,bind_ok]
  rfl

/-- Symbol `s` of the file is in section `n`. -/
def In (o : bald_input_types.ObjectFile) (s n : Nat) : Prop := ∃ y, o.symbols.val[s]? = some y ∧
  (y.st_shndx.val ≠ 0 ∧ y.st_shndx.val < 65280 ∧ n = y.st_shndx.val ∨
    y.st_shndx.val = 65535 ∧ ∃ x, o.shndx_ext.val[s]? = some x ∧ n = x.val)

omit [Calls σ] in
theorem section_exact {o : bald_input_types.ObjectFile} {i : Std.Usize} {n : Nat} (h : In o i.val n) :
    ∃ k, o.sym_real_section i = ok (some k) ∧ (UScalar.cast .Usize k : Std.Usize).val = n := by
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨y,at_,h⟩ := h
  have here : Slice.index_usize o.symbols i = ok y := by simp [Slice.index_usize,at_]
  unfold bald_input_types.ObjectFile.sym_real_section bald_elf_types.SHN_UNDEF bald_elf_types.SHN_LORESERVE bald_elf_types.SHN_XINDEX
  simp only [here,bind_ok]
  rcases h with ⟨some_,low,rfl⟩ | ⟨high,x,ext,rfl⟩
  · have a : (y.st_shndx != 0#u16) = true := by simpa using fun h => some_ (by rw [h])
    have b : y.st_shndx < 65280#u16 := low
    refine ⟨UScalar.cast .U32 y.st_shndx,by simp only [a,b,ite_true,lift,bind_ok,bald_input_types.SectionId.from_u32],?_⟩
    rw [wide,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  · have a : y.st_shndx = 65535#u16 := UScalar.eq_of_val_eq high
    have there : Slice.index_usize o.shndx_ext i = ok x := by simp [Slice.index_usize,ext]
    refine ⟨x,?_,wide x⟩
    rw [a]
    simp only [there,bind_ok,bald_input_types.SectionId.from_u32]
    rfl

/-- Whether the link drops section `n` of the file. -/
def drops (ps : List bald_layout_placement.Placement) (n : Nat) : Bool := (ps[n]?).any fun p => p.out_sec = bald_layout_placement.DROPPED

/-- A cached row names the home section of the relocation at offset eight
in its record. Record ends form a chain up to the input section size. -/
def Chain (home : Nat → Nat) (size : Nat) : Nat → List (Std.U32 × Std.U32) → List bald_elf_abi.Rela → Prop
  | start, [], [] => start = size
  | start, (target,stop) :: xs, r :: rs =>
      r.r_offset.val = start+8 ∧ target.val = home (r.r_info.val/2^32) ∧ Chain home size stop.val xs rs
  | _, _, _ => False


/-- A symbol that a relocation of the unwind section names is in a section `home` of its file. -/
structure Sound (s : Source) (rs : List bald_elf_abi.Rela) (home : Nat → Nat) : Prop where
  table : Table s.relas rs
  few : rs.length < 2^31
  names : ∀ r ∈ rs, In s.obj (r.r_info.val/2^32) (home (r.r_info.val/2^32)) ∧ home (r.r_info.val/2^32) < s.obj.sections.val.length
  cached : s.obj.local_frames.isSome = true → ∀ i, ∃ result,
    bald_input_types.ObjectFile.frame_run (σ := σ) s.obj i s.data s.relas = ok result ∧
    ∀ run, result = some run → run.data = s.data ∧ rs ≠ [] ∧ Chain home s.data.val.length run.cie.val run.rows.val rs

/-- The key of the CIE at the start. All CIEs with the same bytes and no relocations have equal keys. -/
def key (data : Slice Std.U8) : CieKey := ⟨.from (data.val.slice 0 24) (by have := data.property; simp [List.slice]),none,.new _⟩

variable {s : Source (σ := σ)} {rs : List bald_elf_abi.Rela} {home : Nat → Nat}

theorem offsets (table : Table s.relas rs) : FrameRelocs.Lists (FrameParsed.offsets (input Source.Insts.Bald_eh_frame_collectWalkInputCieKey).bald_eh_frame_runsrelocsOffsetsInst) s
    ((rs.map row).map (·.r_offset)) := by
  constructor
  · obtain ⟨n,run,is⟩ := table.count
    exact ⟨n,run,by simpa using is⟩
  · intro i x h
    simp only [List.getElem?_map,Option.map_map,Option.map_eq_some_iff] at h
    obtain ⟨r,at_,rfl⟩ := h
    change Source.Insts.Bald_eh_frame_runsRelocsOffsets.offset s i = _
    simp only [Source.Insts.Bald_eh_frame_runsRelocsOffsets.offset,table.at at_,bind_ok]
    rfl

theorem rows (table : Table s.relas rs) : ∀ (i : Std.Usize) r, (rs.map row)[i.val]? = some r → (input Source.Insts.Bald_eh_frame_collectWalkInputCieKey).rela s i = ok r := by
  intro i r h
  simp only [List.getElem?_map,Option.map_eq_some_iff] at h
  obtain ⟨r,at_,rfl⟩ := h
  simp only [input,Source.Insts.Bald_eh_frame_collectWalkInputCieKey.rela,table.at at_,bind_ok]

/-- Whether the section of a symbol has no bytes. -/
theorem empties {n : Std.U32} (at_ : In s.obj n.val (home n.val)) (room : home n.val < s.obj.sections.val.length) :
    ∃ b, (input Source.Insts.Bald_eh_frame_collectWalkInputCieKey).empty s n = ok b := by
  have cast : (UScalar.cast .Usize n : Std.Usize).val = n.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨k,run,index⟩ := section_exact (i := UScalar.cast .Usize n) (by rw [cast]; exact at_)
  refine ⟨decide ((s.obj.sections.val[home n.val]'room).sh_size = 0#u64),?_⟩
  have header : Slice.index_usize s.obj.sections (UScalar.cast .Usize k) = ok (s.obj.sections.val[home n.val]'room) := by
    simp [Slice.index_usize,index,room]
  change Source.Insts.Bald_eh_frame_collectWalkInputCieKey.empty s n = _
  simp only [Source.Insts.Bald_eh_frame_collectWalkInputCieKey.empty,lift,run,bind_ok,core.option.Option.is_some_and,
    InputSourceCieKey.empty.closure.Insts.CoreOpsFunctionFnOnceTupleSectionIdBool.call_once,bald_input_types.SectionId.index,header]

theorem fetches (table : Table s.relas rs) (few : rs.length < 2^31) (i : Std.Usize) (le : i.val ≤ rs.length) :
    (input Source.Insts.Bald_eh_frame_collectWalkInputCieKey).prefetch s i = ok () := by
  have target (ahead : Std.Usize) (small : ahead.val ≤ 16) :
      ∃ o, InputSourceCieKey.prefetch.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionShared2Sym.call (s,i) ahead = ok o := by
    obtain ⟨j,plus,plus',_⟩ := Straight.plusSize i ahead (by scalar_tac)
    have sum := And.intro plus plus'
    unfold InputSourceCieKey.prefetch.closure.Insts.CoreOpsFunctionFnTupleUsizeOptionShared2Sym.call
    simp only [uncurry_apply_pair,sum,lift,bind_ok,table.get]
    cases rs[j.val]? with
    | none => exact ⟨none,by simp only [core.option.Try.branch,bind_ok]; rfl⟩
    | some r =>
      obtain ⟨y,sym⟩ : ∃ y, r.sym = ok y := (FrameParsed.sym_exact (row r)).imp fun _ h => h.1
      refine ⟨s.obj.symbols.val[(UScalar.cast .Usize y : Std.Usize).val]?,?_⟩
      simp only [core.option.Try.branch,bind_ok,sym,usize_get]
  obtain ⟨a,first⟩ := target 16#usize (by simp)
  obtain ⟨b,second⟩ := target 8#usize (by simp)
  change Source.Insts.Bald_eh_frame_collectWalkInputCieKey.prefetch s i = _
  simp only [Source.Insts.Bald_eh_frame_collectWalkInputCieKey.prefetch,first,second,bind_ok]
  cases a <;> cases b <;> first
    | (simp only [bald_parallel_write.prefetch_read,bind_ok,lift,usize_get]; done)
    | (simp only [bald_parallel_write.prefetch_read,bind_ok,lift,usize_get]; split <;> rfl)

/-- Whether the link drops the section of a symbol. -/
theorem owns {n : Std.U32} (at_ : In s.obj n.val (home n.val)) :
    (FrameParsed.targets (input Source.Insts.Bald_eh_frame_collectWalkInputCieKey).bald_eh_frame_runsliveTargetsInst).own s n = ok (some (drops s.file_placements.val (home n.val))) := by
  have cast : (UScalar.cast .Usize n : Std.Usize).val = n.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  obtain ⟨k,run,index⟩ := section_exact (i := UScalar.cast .Usize n) (by rw [cast]; exact at_)
  change Source.Insts.Bald_eh_frame_runsLiveTargets.own s n = _
  simp only [Source.Insts.Bald_eh_frame_runsLiveTargets.own,lift,run,bind_ok,core.option.Try.branch,bald_input_types.SectionId.index,usize_get,
    index,drops]
  cases s.file_placements.val[home n.val]? <;>
    simp only [core.option.Option.is_some_and,TargetsSource.own.closure.Insts.CoreOpsFunctionFnOnceTupleShared3PlacementBool.call_once,
      bald_layout_placement.PlacementTarget.Insts.CoreCmpPartialEqPlacementTarget.eq,bind_ok,Option.any]


/-- **The answers of `Source`.** -/
theorem asks {s : Source} {rs : List bald_elf_abi.Rela} {home : Nat → Nat} (sound : Sound s rs home) (long : 24 ≤ s.data.val.length) :
    FrameParsed.Asks (input Source.Insts.Bald_eh_frame_collectWalkInputCieKey) s s.data (rs.map row)
      (fun n => some (drops s.file_placements.val (home n.val))) (key s.data) where
  data := rfl
  rows := offsets sound.table
  rela := rows sound.table
  empty := by
    intro r m n is
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
    have is : n.val = r.r_info.val/2^32 := is
    obtain ⟨at_,room⟩ := sound.names r member
    rw [← is] at at_ room
    exact empties at_ room
  prefetch := fun i le => fetches sound.table sound.few i (by simpa using le)
  key := by
    have bytes : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨0#usize,24#usize⟩ s.data = ok (key s.data).bytes := by
      have fits : (0#usize : Std.Usize) ≤ 24#usize ∧ (24#usize : Std.Usize) ≤ s.data.length := ⟨by simp,by simpa [Slice.length] using long⟩
      simp only [core.slice.index.SliceIndexRangeUsizeSlice.index,fits]
      rfl
    have none_ : ∃ i, (do
        let r ← s.relas.slice (core.slice.index.SliceIndexRangeUsizeSlice bald_elf_abi.Rela)
          (core.slice.index.SliceIndexRangeUsizeSlice bald_reloc_records.CompactRela) ⟨0#usize,0#usize⟩
        Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter r) = ok i ∧
        bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next i = ok (none,i) := by
      cases s.relas with
      | Full rows =>
        refine ⟨.Full ⟨.from (rows.val.slice 0 0) (by simp [List.slice]),0⟩,?_,?_⟩
        · unfold bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
          simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,core.option.Option.map,List.slice,
            P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceRelaRelocations.call_once,bald_reloc_records.Relocations.Full.constructor,
            core.option.Option.expect,Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter,
            bald_reloc_records.Relocations.iter,core.slice.Slice.iter]
        · unfold bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
          simp [core.slice.iter.IteratorSliceIter.next,List.slice]
      | Compact rows =>
        refine ⟨.Compact ⟨.from (rows.val.slice 0 0) (by simp [List.slice]),0⟩,?_,?_⟩
        · unfold bald_reloc_records.Relocations.slice bald_reloc_records.Relocations.get_range
          simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,core.option.Option.map,List.slice,
            P.Insts.CoreOpsFunctionFnOnceTupleSharedASliceCompactRelaRelocations.call_once,bald_reloc_records.Relocations.Compact.constructor,
            core.option.Option.expect,Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter,
            bald_reloc_records.Relocations.iter,core.slice.Slice.iter]
        · unfold bald_reloc_records.iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next
          simp [core.slice.iter.IteratorSliceIter.next,List.slice]
    obtain ⟨i,made,ends⟩ := none_
    change (do let k ← Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key s 0#usize 24#usize 0#usize 0#usize; ok (answer k)) = _
    have run : Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key s 0#usize 24#usize 0#usize 0#usize = ok (.Ok (key s.data)) := by
      unfold Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key
      have loop_ : Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key_loop s i s.file 0#usize 24#usize (.new _) = ok (.Ok (key s.data)) := by
        unfold Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key_loop
        refine LoopRounds.last ?_
        simp only [Source.Insts.Bald_eh_frame_collectWalkInputCieKey.key_loop.body,ends,bind_ok,uncurry_apply_pair,core.slice.index.Slice.index,bytes]
        rfl
      cases r : s.relas.slice (core.slice.index.SliceIndexRangeUsizeSlice bald_elf_abi.Rela)
          (core.slice.index.SliceIndexRangeUsizeSlice bald_reloc_records.CompactRela) ⟨0#usize,0#usize⟩ with
      | ret t =>
        rw [r] at made
        simp only [bind_ok] at made
        simp only [bind_ok,made,loop_]
      | _ => rw [r] at made; simp at made
    rw [run,bind_tc_ok]; rfl
  symbols := by
    intro r m n is
    obtain ⟨r,member,rfl⟩ := List.mem_map.mp m
    have is : n.val = r.r_info.val/2^32 := is
    obtain ⟨at_,_⟩ := sound.names r member
    rw [← is] at at_
    exact owns at_

#print axioms asks
end FrameSource
