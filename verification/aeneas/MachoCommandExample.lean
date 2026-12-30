import MachoReadableStage
import MachoCommandCases

/-! The hypotheses of `header_asked`, `header_readable` and `tables_follow` hold together: a signed arm64 bundle without sections or libraries, whose load
commands Bald writes. -/
open Aeneas Aeneas.Std Result
open MachoOctets (octets)
open MachoWriteAt (At)
open MachoSegmentWords (Room is_wide)
open MachoCommandPuts MachoCommandSegments MachoCommandWriter MachoCommandHeader MachoCommandWhole MachoHeaderStage MachoReadableStage
open bald_macho_commands MachoCommandCases
namespace MachoCommandExample
set_option linter.unusedSimpArgs false

/-- A file of `n` bytes with the cursor at `k`. -/
structure Spot (out : Slice Std.U8) (off : Std.Usize) (k n : Nat) : Prop where
  at_ : off.val = k
  size : out.val.length = n

theorem Spot.room {out off k n} (h : Spot out off k n) {m : Nat} (fits : k+m ≤ n) :
    Room out off ((octets out.val).take k) m ((octets out.val).drop (k+m)) := by
  obtain ⟨rfl,size⟩ := h
  refine ⟨((octets out.val).drop off.val).take m,by simp; omega,?_,by simp; omega⟩
  rw [← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem _root_.MachoSegmentWords.Room.spot {out off pre n tail} (h : Room out off pre n tail) : Spot out off pre.length (pre.length+n+tail.length) := by
  obtain ⟨mid,rfl,is,at_⟩ := h
  exact ⟨at_,by have := congrArg List.length is; simp at this; omega⟩

theorem puts {out off k n} (h : Spot out off k n) (b : Slice Std.U8) (fits : k+b.val.length ≤ n) :
    ∃ o f, bald_macho_core.put out off b = ok (o,f) ∧ Spot o f (k+b.val.length) n := by
  obtain ⟨o,f,run,r⟩ := MachoSegmentWords.put_room (h.room fits) b rfl (by simp) (Nat.le_refl _)
  have r := r.spot
  have size := h.size
  refine ⟨o,f,run,?_,?_⟩
  · rw [r.at_]; simp; omega
  · rw [r.size]; simp; omega

theorem words_go (l : Slice Std.U32) : ∀ (left : Nat) (i : Std.Usize) (o : Slice Std.U8) (f : Std.Usize), i.val+left = l.val.length → Spot o f (4*i.val) (4*l.val.length) →
    ∃ o', bald_macho_core.put_words_loop l o f i = ok o' ∧ o'.val.length = 4*l.val.length := by
  have top : l.val.length ≤ Std.Usize.max := l.property
  intro left
  induction left with
  | zero =>
    intro i o f here h
    refine ⟨o,?_,h.size⟩
    unfold bald_macho_core.put_words_loop
    rw [loop.eq_def]
    unfold bald_macho_core.put_words_loop.body
    have : ¬ i < Slice.len l := by change ¬ i.val < (Slice.len l).val; simp; omega
    simp only [this,ite_false,bind_ok]
  | succ left ih =>
    intro i o f here h
    have less : i.val < l.val.length := by omega
    obtain ⟨x,get,_⟩ := Straight.result (Slice.index_usize_spec l i less)
    have bytes : (Array.to_slice (core.num.U32.to_le_bytes x)).val.length = 4 := by simp [Array.to_slice]
    obtain ⟨o1,f1,put_,h1⟩ := puts h (Array.to_slice (core.num.U32.to_le_bytes x)) (by rw [bytes]; omega)
    obtain ⟨j,add,wadd,j_⟩ := Straight.plusSize i 1#usize (by change i.val+1 ≤ _; omega)
    have j_ : j.val = i.val+1 := j_
    obtain ⟨o',run,size⟩ := ih j o1 f1 (by omega) (by rw [bytes] at h1; rw [j_]; exact ⟨by rw [h1.at_]; omega,h1.size⟩)
    refine ⟨o',?_,size⟩
    unfold bald_macho_core.put_words_loop
    rw [loop.eq_def]
    dsimp only
    rw [show bald_macho_core.put_words_loop.body l o f i = ok (.cont (o1,f1,j)) from ?_,bind_ok]
    · exact run
    unfold bald_macho_core.put_words_loop.body
    have : i < Slice.len l := by change i.val < (Slice.len l).val; simp; omega
    simp only [this,ite_true,get,lift,bind_ok,put_,uncurry,add,wadd]

theorem words {out off k n} (h : Spot out off k n) (l : Slice Std.U32) {m : Nat} (count : l.val.length = m) (fits : k+4*m ≤ n) :
    ∃ o f, bald_macho_core.put_words out off l = ok (o,f) ∧ Spot o f (k+4*m) n := by
  have top : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨at_,size⟩ := h
  subst count
  have len : (Slice.len l).val = l.val.length := by simp
  obtain ⟨m,mul,wmul,m_⟩ := Straight.timesSize 4#usize (Slice.len l) (by rw [len]; change 4*_ ≤ _; omega)
  have m_ : m.val = 4*l.val.length := by rw [m_,len]; rfl
  obtain ⟨e,add,wadd,e_⟩ := Straight.plusSize off m (by omega)
  obtain ⟨⟨s,back⟩,cut,_,long,put_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨off,e⟩ out (by show off.val ≤ e.val; omega)
    (by show e.val ≤ out.val.length; omega))
  have cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) out { start := off, «end» := e } = ok (s,back) := cut
  have long : s.val.length = e.val-off.val := long
  obtain ⟨o',run,_⟩ := words_go l l.val.length 0#usize s 0#usize (by simp) ⟨rfl,by omega⟩
  refine ⟨back o',e,?_,by omega,?_⟩
  · unfold bald_macho_core.put_words
    simp only [mul,wmul,lift,add,wadd,bind_ok,cut,uncurry,run]
  · rw [put_,Slice.setSlice!_val,List.length_setSlice!]; exact size

/-! ## A bundle -/

def header : CommandHeader := { (sample .Bundle 392#u32).header with
  dylib_uses := vec [], dylib_names := vec [], dylib_versions := vec [], rpaths := few [], install_name := few [] }

/-- 11 commands behind the 32 bytes of the header, on a page of their own. -/
def segments : CommandSegments := { (sample .Bundle 392#u32).segments with
  data_segs := vec [], linkedit_fileoff := 0x4000#u64, linkedit_vmaddr := 0x8000#u64, linkedit_size := 64#u64 }

/-- Only the strings and the signature have bytes. -/
def places : Array Std.U32 11#usize := Array.make 11#usize (List.replicate 10 0x4000#u32 ++ [0x4010#u32]) (by simp)
def sizes : Array Std.U32 9#usize := Array.make 9#usize (List.replicate 9 0#u32) (by simp)
def last : Array Std.U32 2#usize := Array.make 2#usize [8#u32,48#u32] (by simp)
def symbols : SymbolCounts := ⟨0#u32,0#u32,0#u32,0#u32,0#u32⟩

theorem made : ∃ l, CommandLinkedit.new places sizes last symbols = ok l ∧ l.nlocal = 0#u32 ∧ l.ndef = 0#u32 := by
  have get {n : Std.Usize} (v : Array Std.U32 n) (i : Std.Usize) (x : Std.U32) (h : v.val[i.val]? = some x) : Array.index_usize v i = ok x := by
    unfold Array.index_usize
    rw [show v[i]? = some x from h]
  unfold CommandLinkedit.new
  simp only [Payload.new,bind_ok]
  simp [Array.index_usize,places,sizes,last,Array.make,symbols]

noncomputable def tables : CommandLinkedit := made.choose
theorem few_locals : tables.nlocal = 0#u32 ∧ tables.ndef = 0#u32 := made.choose_spec.2
noncomputable def input : CommandInputs := ⟨header,segments,tables⟩

/-! ## Each writer succeeds -/

theorem none_found {α : Type} (f : core.ops.function.FnMut Unit α Bool) (h : (0:Nat) ≤ 100) :
    core.slice.iter.IteratorSliceIter.any f ⟨(few [] h : Slice α),0⟩ () = ok (false,⟨few [] h,0⟩) := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default core.iter.traits.iterator.Iterator.find.default
  rw [loop.eq_def]
  simp [core.iter.traits.iterator.IteratorSliceIter,core.slice.iter.IteratorSliceIter.next,few]

theorem flags_run : ∃ f, header_flags header tables noSections = ok f := by
  unfold header_flags
  simp only [header,sample,noSections,core.slice.Slice.iter,none_found,bind_ok]
  simp [bald_macho_core.OutputMode.is_dynamic_executable,lift]

theorem nothing (n : Std.Usize) (h : n.val = 0) : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from n = ok (.Ok 0#u32) := by
  obtain ⟨r,run,is⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec n)
  rw [run]
  cases r <;> simp_all
  scalar_tac

theorem sum (a b c : Std.U32) (h : U32.checked_add a b = some c) : add a b = ok (.Ok c) := by
  unfold add
  simp only [lift,h,bind_ok,core.option.Option.ok_or]

/-! The parts of the header that decide what is written. -/
theorem h_mode : header.mode = .Bundle := rfl
theorem h_arch : header.arch = .Arm64 := rfl
theorem h_chained : header.chained = true := rfl
theorem h_names : header.dylib_names.val = [] := by simp [header,vec]
theorem h_paths : header.rpaths.val = [] := by simp [header,few]
theorem h_guards : header.options.segment_protections.val = [] := by simp [header,sample,few]
theorem h_strings : header.options.string_commands.val = [] := by simp [header,sample,vec]
theorem s_data : segments.data_segs.val = [] := by simp [segments,vec]

theorem change_run : bald_macho_core.HeaderOptions.command_count_change header.options .Bundle = ok 0#i32 := by
  have none_ : (core.convert.num.FromI32Bool.from false : Std.I32) = 0#i32 := rfl
  have zero (h) : (IScalar.ofIntCore 0 h : Std.I32) = 0#i32 := rfl
  have plus : (0#i32 + 0#i32 : Result Std.I32) = ok 0#i32 := rfl
  have minus : (0#i32 - 0#i32 : Result Std.I32) = ok 0#i32 := rfl
  unfold bald_macho_core.HeaderOptions.command_count_change
  simp [header,sample,vec,few,lift,I32.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,bald_macho_core.OutputMode.is_dylib_like,none_,zero,plus,minus,
    show Std.I32.wrapping_add 0#i32 0#i32 = 0#i32 from rfl,show Std.I32.wrapping_sub 0#i32 0#i32 = 0#i32 from rfl]

theorem count_run : count_commands header segments = ok (.Ok 12#u32) := by
  have one : (core.convert.num.FromU32Bool.from true : Std.U32) = 1#u32 := rfl
  have none_ : (core.convert.num.FromU32Bool.from false : Std.U32) = 0#u32 := rfl
  unfold count_commands
  dsimp only
  rw [nothing (alloc.vec.Vec.len segments.data_segs) (by simp [s_data]),nothing (alloc.vec.Vec.len header.dylib_names) (by simp [h_names]),
    nothing (Slice.len header.rpaths) (by simp [h_paths])]
  simp only [h_mode,h_chained,change_run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bald_macho_core.OutputMode.has_dyld,lift,bind_ok,
    show core.option.Option.is_some segments.init_routine = false from rfl,one,none_,sum 11#u32 0#u32 11#u32 rfl,sum 11#u32 1#u32 12#u32 rfl,sum 12#u32 0#u32 12#u32 rfl,ite_true,
    show U32.checked_add_signed 12#u32 0#i32 = some 12#u32 from rfl,core.option.Option.ok_or,Bool.false_eq_true,not_false_eq_true,decide_true]

theorem puts2 {out off k n} (h : Spot out off k n) (l : List Std.U32) (m : Nat) (long : l.length = m) (few_ : l.length ≤ 100) (fits : k+4*m ≤ n) :
    ∃ o f, bald_macho_core.put_words out off (Slice.from l (by scalar_tac)) = ok (o,f) ∧ Spot o f (k+4*m) n := words h _ (by simp [long]) fits

/-- A list in an array is as long as it says. -/
theorem listed_long {n : Std.Usize} {l : List Std.U32} {h : l.length = n.val} : (Array.to_slice (Array.make n l h)).val.length = n.val := by simp [Array.to_slice,h]

theorem mach_run {out off n} (h : Spot out off 0 n) (fits : 32 ≤ n) :
    ∃ o f, put_mach_header out off header segments tables noSections = ok (.Ok (),o,f) ∧ Spot o f 32 n := by
  obtain ⟨fl,flags_⟩ := flags_run
  unfold put_mach_header
  simp only [count_run,flags_,bind_ok,h_mode,h_arch,core.result.Result.Insts.CoreOpsTry.branch,lift,is_wide,bald_macho_core.OutputMode.is_dynamic_executable,
    show MachoSegmentWords.wide .Arm64 = true from rfl,ite_true,Bool.false_eq_true,ite_false]
  obtain ⟨o1,f1,run1,h1⟩ := words h (Array.to_slice (Array.make 7#usize [bald_macho_types.MH_MAGIC_64,IScalar.hcast .U32 header.cputype,
    IScalar.hcast .U32 header.cpusubtype,bald_macho_types.MH_BUNDLE,12#u32,segments.sizeofcmds,fl] (by simp))) listed_long (by show 0+4*7 ≤ n; omega)
  obtain ⟨o2,f2,run2,h2⟩ := puts h1 (Array.to_slice (Array.repeat 4#usize 0#u8)) (by simp [Array.to_slice]; omega)
  simp only [run1,run2,bind_ok,uncurry]
  exact ⟨o2,f2,rfl,by simpa [Array.to_slice] using h2⟩

theorem table_run {K : Type} (inst : LinkeditCommand K) (p : Payload K) {c} (is : inst.COMMAND = ok c) {out off k n} (h : Spot out off k n) (fits : k+16 ≤ n) :
    ∃ o f, Payload.write_command inst p out off = ok (o,f) ∧ Spot o f (k+16) n := by
  obtain ⟨x,at_,_⟩ := present_is p.offset p.size
  unfold Payload.write_command
  simp only [is,bind_ok,lift]
  split
  · rw [bind_ok]; exact words (m := 4) h _ (listed_long (n := 4#usize)) (by omega)
  · rw [bind_ok]; exact words (m := 4) h _ (listed_long (n := 4#usize)) (by omega)
  · rw [at_,bind_ok]
    exact words (m := 4) h _ (listed_long (n := 4#usize)) (by omega)

theorem dyld_run {out off k n} (h : Spot out off k n) (fits : k+32 ≤ n) :
    ∃ o f, write_dyld_commands out off header tables = ok (o,f) ∧ Spot o f (k+32) n := by
  unfold write_dyld_commands
  obtain ⟨o1,f1,run1,h1⟩ := table_run Chained.Insts.Bald_macho_commandsLinkeditCommand tables.chained rfl h (by omega)
  obtain ⟨o2,f2,run2,h2⟩ := table_run Export.Insts.Bald_macho_commandsLinkeditCommand tables.export rfl h1 (by omega)
  simp only [h_mode,h_chained,bald_macho_core.OutputMode.has_dyld,bind_ok,ite_true,run1,run2,uncurry,Bool.false_eq_true,not_false_eq_true,decide_true]
  exact ⟨o2,f2,rfl,h2⟩

theorem symbols_run {out off k n} (h : Spot out off k n) (fits : k+104 ≤ n) :
    ∃ o f, write_symbol_commands out off tables false = ok (o,f) ∧ Spot o f (k+104) n := by
  obtain ⟨l1,l2⟩ := few_locals
  obtain ⟨x,at_,_⟩ := present_is tables.indirect_off tables.nindirect
  unfold write_symbol_commands
  obtain ⟨o1,f1,run1,h1⟩ := words (m := 6) h (Array.to_slice (Array.make 6#usize [bald_macho_types.LC_SYMTAB,bald_macho_core.SYMTAB_CMD_SIZE,tables.symoff,tables.nsyms,
    tables.stroff,tables.strsize] (by simp))) listed_long (by omega)
  simp only [lift,bind_ok,run1,uncurry,at_,l1,l2,Bool.false_eq_true,ite_false,show (0#u32+0#u32 : Result Std.U32) = ok 0#u32 from rfl]
  exact words (m := 20) h1 _ (listed_long (n := 20#usize)) (by omega)

theorem identity_run {out off} : write_dylib_identity out off header = ok (.Ok (),out,off) := by
  unfold write_dylib_identity
  simp only [h_mode,bind_ok,Bool.false_eq_true,ite_false]

theorem routine_run {out off} : write_init_routine out off header.arch segments.init_routine = ok (.Ok (),out,off) := rfl
theorem umbrella_run {out off} : write_umbrella out off header = ok (.Ok (),out,off) := rfl

theorem strings_run {out off} : write_strings out off header = ok (.Ok (),out,off) := by
  unfold write_strings alloc.vec.IntoIteratorSharedVec.into_iter write_strings_loop
  simp only [core.slice.Slice.iter,bind_ok]
  rw [loop.eq_def]
  have : (alloc.vec.Vec.deref header.options.string_commands).val = [] := by simp [alloc.vec.Vec.deref,h_strings]
  simp [write_strings_loop.body,core.slice.iter.IteratorSliceIter.next,this]

theorem encryption_run {out off} : write_encryption out off header segments.text_filesize noSections (few []) = ok (.Ok (),out,off) := rfl

theorem identity2_run {out off k n} (h : Spot out off k n) (fits : k+64 ≤ n) :
    ∃ u o f, write_uuid_and_versions out off header = ok (some u,o,f) ∧ Spot o f (k+64) n := by
  unfold write_uuid_and_versions
  simp only [show header.options.no_uuid = false from rfl,show header.options.no_version_command = false from rfl,show header.options.no_source_version = false from rfl,
    show header.options.platform_variant = none from rfl,Bool.false_eq_true,ite_false,lift,bind_ok]
  obtain ⟨o1,f1,run1,h1⟩ := words (m := 2) h (Array.to_slice (Array.make 2#usize [bald_macho_types.LC_UUID,bald_macho_types.UUID_CMD_SIZE] (by simp))) listed_long (by omega)
  obtain ⟨o2,f2,run2,h2⟩ := puts h1 (Array.to_slice (Array.repeat 16#usize 0#u8)) (by simp [Array.to_slice]; omega)
  have h2 : Spot o2 f2 (k+24) n := by simpa [Array.to_slice,Nat.add_assoc] using h2
  have version : ∃ o f, write_version o2 f2 header header.platform_version = ok (o,f) ∧ Spot o f (k+24+24) n := by
    obtain ⟨r,modern,is⟩ := device_is 1#u32 0xb0000#u32 true
    obtain rfl : r = none := by simpa [oldDevice] using is
    have same : bald_macho_core.Arch.Insts.CoreCmpPartialEqArch.eq header.arch .Arm64 = ok true := by
      unfold bald_macho_core.Arch.Insts.CoreCmpPartialEqArch.eq
      simp [h_arch,Discriminant.read_discriminant,bald_macho_core.Arch.read_discriminant]
    unfold write_version
    simp only [show header.platform_version = (1#u32,0xb0000#u32,0xc0000#u32) from rfl,show core.option.Option.is_none header.options.platform_variant = true from rfl,
      ite_true,same,bind_ok,modern,lift,uncurry]
    exact words (m := 6) h2 _ (listed_long (n := 6#usize)) (by omega)
  obtain ⟨o3,f3,run3,h3⟩ := version
  obtain ⟨o4,f4,run4,h4⟩ := words (m := 2) h3 (Array.to_slice (Array.make 2#usize [bald_macho_types.LC_SOURCE_VERSION,bald_macho_core.SOURCE_VERSION_CMD_SIZE] (by simp)))
    listed_long (by omega)
  obtain ⟨o5,f5,run5,h5⟩ := puts h4 (Array.to_slice (core.num.U64.to_le_bytes header.options.source_version)) (by simp [Array.to_slice]; omega)
  simp only [run1,run2,run3,run4,run5,bind_ok,uncurry]
  exact ⟨_,_,_,rfl,by simpa [Array.to_slice,Nat.add_assoc] using h5⟩

theorem room_ {out off k n} (h : Spot out off k n) (fits : k+72 ≤ n) : Room out off ((octets out.val).take k) 72 ((octets out.val).drop (k+72)) := h.room fits

/-- A cursor after a command of 72 bytes. -/
theorem after {out off k n} (h : Spot out off k n) {o f} {c tail : List UInt8} (long : c.length = 72) (tail_ : tail.length = n-(k+72)) (fits : k+72 ≤ n)
    (done_ : octets o.val = (octets out.val).take k ++ c ++ tail ∧ f.val = ((octets out.val).take k ++ c).length) : Spot o f (k+72) n := by
  have size := h.size
  have at_ := h.at_
  obtain ⟨is,at2⟩ := done_
  have := congrArg List.length is
  simp at this at2
  exact ⟨by omega,by omega⟩

theorem text_run {out off k n} (h : Spot out off k n) (fits : k+72 ≤ n) (p : Std.I32 × Std.I32) :
    ∃ o f, put_segment_with_sects out off noSections header.arch ⟨toStr "__TEXT",segments.base,segments.text_vmsize,0#u64,segments.text_filesize,p.1,p.2,0#u32,few []⟩ =
      ok (.Ok (),o,f) ∧ Spot o f (k+72) n := by
  obtain ⟨label,named,_⟩ := MachoSegmentWords.name_exact (toStr "__TEXT")
  obtain ⟨r,o,f,run,is⟩ := MachoSegmentCommand.segment_exact noSections header.arch
    ⟨toStr "__TEXT",segments.base,segments.text_vmsize,0#u64,segments.text_filesize,p.1,p.2,0#u32,few []⟩ (l := []) named (by simp [MachoSegmentCommand.Listed,few])
    (by decide) (h.room fits)
  rcases is with ⟨_,rfl,done_⟩ | ⟨no,_⟩
  · refine ⟨o,f,run,after h ?_ (by simp [h.size]; rfl) fits done_⟩
    simp [MachoSegmentCommand.command,MachoSegmentCommand.head,MachoSegmentCommand.rows,h_arch,MachoSegmentWords.word_length,MachoSegmentWords.unit,MachoSegmentWords.wide,
      Array.to_slice]
  · refine absurd ⟨?_,?_,?_,?_,by simp⟩ no <;> (show UScalar.val _ < 256^8; scalar_tac)

theorem linkedit_run {out off k n} (h : Spot out off k n) (fits : k+72 ≤ n) (a : Array Std.U8 16#usize) (v : Std.U64) (p : Std.I32) :
    ∃ o f, put_segment out off header.arch ⟨bald_macho_types.LC_SEGMENT_64,72#u32,a,segments.linkedit_vmaddr,v,segments.linkedit_fileoff,segments.linkedit_size,p,p,0#u32,0#u32⟩ =
      ok (.Ok (),o,f) ∧ Spot o f (k+72) n := by
  obtain ⟨r,o,f,run,is⟩ := MachoSegmentCommand.head_exact (h.room fits) header.arch
    ⟨bald_macho_types.LC_SEGMENT_64,72#u32,a,segments.linkedit_vmaddr,v,segments.linkedit_fileoff,segments.linkedit_size,p,p,0#u32,0#u32⟩ (by decide) (by show 72+80*0 < 2^32; decide)
  rcases is with ⟨_,rfl,done_⟩ | ⟨no,_⟩
  · refine ⟨o,f,run,?_⟩
    have d := done_.spot
    have size := h.size
    have at_ := h.at_
    simp [MachoSegmentCommand.head,h_arch,MachoSegmentWords.word_length,MachoSegmentWords.unit,MachoSegmentWords.wide,Array.to_slice,size] at d
    exact ⟨by rw [d.at_]; omega,by rw [d.size]; omega⟩
  · refine absurd ⟨?_,?_,?_,?_⟩ no <;> (show UScalar.val _ < 256^8; scalar_tac)

theorem segments_run {out off k n} (h : Spot out off k n) (fits : k+144 ≤ n) :
    ∃ o f, write_segment_commands out off header segments noSections (few []) = ok (.Ok (),o,f) ∧ Spot o f (k+144) n := by
  obtain ⟨size,size_⟩ : ∃ x, bald_macho_core.HeaderOptions.base_for header.options header.mode header.arch = ok x := by
    unfold bald_macho_core.HeaderOptions.base_for
    simp only [h_mode,bald_macho_core.OutputMode.is_dylib_like,bind_ok,ite_true]
    exact ⟨_,rfl⟩
  have zero : write_page_zero out off header = ok (.Ok (),out,off) := by
    unfold write_page_zero
    rw [size_]
    simp only [bind_ok,h_mode,bald_macho_core.OutputMode.is_dylib_like,ite_true]
  obtain ⟨o1,f1,run1,h1⟩ := text_run h (by omega) (bald_macho_types.VM_PROT_READ ||| bald_macho_types.VM_PROT_EXECUTE,bald_macho_types.VM_PROT_READ ||| bald_macho_types.VM_PROT_EXECUTE)
  have data : write_data_segments o1 f1 header.arch (alloc.vec.Vec.deref segments.data_segs) noSections = ok (.Ok (),o1,f1) := by
    have : (alloc.vec.Vec.deref segments.data_segs).val = [] := by simp [alloc.vec.Vec.deref,s_data]
    unfold write_data_segments write_data_segments_loop
    simp only [core.slice.Slice.iter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    rw [loop.eq_def]
    simp [write_data_segments_loop.body,core.slice.iter.IteratorSliceIter.next,this]
  obtain ⟨label,named,_⟩ := MachoSegmentWords.name_exact (toStr "__LINKEDIT")
  obtain ⟨o2,f2,run2,h2⟩ := linkedit_run h1 (by omega) label (core.cmp.impls.OrdU64.max segments.linkedit_vmsize segments.page) bald_macho_types.VM_PROT_READ
  unfold write_segment_commands
  simp only [zero,bind_ok,uncurry,goes,lift,protections_none h_guards,run1,data,named,run2]
  exact ⟨o2,f2,rfl,h2⟩

theorem names_run : check_names header = ok (.Ok ()) := by
  have long : (Slice.len header.install_name).val = 0 := by simp [header,few]
  obtain ⟨r,cast_,is,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec (Slice.len header.install_name))
  obtain ⟨m,rfl,m_⟩ := is (by rw [long]; scalar_tac)
  obtain ⟨z,size,is⟩ := MachoRpath.size_exact 24#u32 m
  have m_ : m.val = 0 := m_.trans long
  cases z with
  | none => rw [m_] at is; exact absurd is (by decide)
  | some z =>
    have fits (field : Str) : string_size 24#u32 (Slice.len header.install_name) field = ok (.Ok z) := by
      unfold string_size
      simp only [cast_,bind_ok,size,core.option.Option.ok_or]
    unfold check_names check_names_loop0 check_names_loop1
    simp only [core.str.Str.len,fits,bind_ok,goes,alloc.vec.IntoIteratorSharedVec.into_iter,core.slice.Slice.iter,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    have none_ : (alloc.vec.Vec.deref header.dylib_names).val = [] := by simp [alloc.vec.Vec.deref,h_names]
    rw [loop.eq_def]
    simp only [check_names_loop0.body,core.slice.iter.IteratorSliceIter.next]
    rw [dite_eq_right (by simp [none_])]
    simp only [bind_ok,uncurry]
    rw [loop.eq_def]
    simp only [check_names_loop1.body,core.slice.iter.IteratorSliceIter.next]
    rw [dite_eq_right (by simp [h_paths])]
    simp only [bind_ok,uncurry]

theorem libraries_run {out off} : write_dependencies out off header = ok (out,off) := by
  have none_ : (alloc.vec.Vec.deref header.dylib_names).val = [] := by simp [alloc.vec.Vec.deref,h_names]
  unfold write_dependencies write_dependencies_loop0 write_dependencies_loop1
  simp only [core.slice.Slice.iter,bind_ok,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  rw [loop.eq_def]
  simp only [write_dependencies_loop0.body,core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.traits.iterator.IteratorSliceIter,
    core.slice.iter.IteratorSliceIter.next]
  rw [dite_eq_right (by simp [none_])]
  simp only [bind_ok,uncurry]
  rw [loop.eq_def]
  simp only [write_dependencies_loop1.body,core.slice.iter.IteratorSliceIter.next]
  rw [dite_eq_right (by simp [h_paths])]
  simp only [bind_ok,uncurry]

/-- A file with room for the commands and no more. -/
def blank : Slice Std.U8 := Array.to_slice (Array.repeat 424#usize 0#u8)
theorem blank_long : blank.val.length = 424 := by unfold blank Array.to_slice Array.repeat; rw [Slice.from_val,Array.from_val,List.length_replicate]; rfl

theorem end_run : ∃ e, core.option.Option.ok_or (Usize.checked_add (UScalar.cast .Usize (32#u64 : Std.U64)) (UScalar.cast .Usize segments.sizeofcmds)) Refused.Range =
    ok (.Ok e) ∧ e = 424#usize := by
  have spec := Std.Usize.checked_add_bv_spec (UScalar.cast .Usize (32#u64 : Std.U64)) (UScalar.cast .Usize segments.sizeofcmds)
  have cast_ {t : UScalarTy} (x : UScalar t) (small : x.val < 2^32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small ?_)
    exact Nat.pow_le_pow_right (by decide) (by change 32 ≤ System.Platform.numBits; rcases System.Platform.numBits_eq with h | h <;> omega)
  have a := cast_ (32#u64) (by decide)
  have b := cast_ segments.sizeofcmds (by decide)
  cases q : Usize.checked_add (UScalar.cast .Usize (32#u64 : Std.U64)) (UScalar.cast .Usize segments.sizeofcmds) with
  | none =>
    rw [q,a,b] at spec
    have : segments.sizeofcmds.val = 392 := rfl
    exact absurd spec (by scalar_tac)
  | some e =>
    refine ⟨e,rfl,UScalar.eq_of_val_eq ?_⟩
    have := room_is (size := segments.sizeofcmds) (e := e) (by rw [q]; rfl)
    exact this

/-- **The writer succeeds.** -/
theorem written : ∃ u out, write_commands blank input noSections (few []) = ok (.Ok (some u),out) := by
  have h0 : Spot blank 0#usize 0 424 := ⟨rfl,blank_long⟩
  obtain ⟨o1,f1,run1,h1⟩ := mach_run h0 (by omega)
  obtain ⟨o2,f2,run2,h2⟩ := segments_run h1 (by omega)
  obtain ⟨o3,f3,run3,h3⟩ := dyld_run h2 (by omega)
  obtain ⟨o4,f4,run4,h4⟩ := symbols_run h3 (by omega)
  obtain ⟨o5,f5,run5,h5⟩ := table_run FuncStarts.Insts.Bald_macho_commandsLinkeditCommand tables.func_starts rfl h4 (by omega)
  obtain ⟨o6,f6,run6,h6⟩ := table_run DataInCode.Insts.Bald_macho_commandsLinkeditCommand tables.data_in_code rfl h5 (by omega)
  obtain ⟨u,o7,f7,run7,h7⟩ := identity2_run h6 (by omega)
  obtain ⟨o8,f8,run8,h8⟩ := table_run CodeSig.Insts.Bald_macho_commandsLinkeditCommand tables.code_sig rfl h7 (by omega)
  have f8_ : f8 = 424#usize := UScalar.eq_of_val_eq h8.at_
  subst f8_
  obtain ⟨e,end_,rfl⟩ := end_run
  have inside : ¬ 424#usize > Slice.len blank := by change ¬ (Slice.len blank).val < 424; simp [blank_long]
  have head : bald_macho_core.Arch.header_size header.arch = ok 32#u64 := by
    unfold bald_macho_core.Arch.header_size
    rw [is_wide,h_arch]
    simp only [bind_ok,show MachoSegmentWords.wide .Arm64 = true from rfl,ite_true]
  refine ⟨u,o8,?_⟩
  unfold write_commands
  simp only [show input.header = header from rfl,show input.segments = segments from rfl,show input.linkedit = tables from rfl,head,bind_ok,lift,end_,
    core.result.Result.Insts.CoreOpsTry.branch,inside,ite_false,names_run,run1,run2,run3,run4,run5,run6,run7,run8,uncurry,identity_run,routine_run,umbrella_run,strings_run,
    encryption_run,h_mode,show header.options.no_dysymtab = false from rfl,show header.options.no_function_starts = false from rfl,
    show header.options.no_data_in_code = false from rfl,show header.options.no_code_signature = false from rfl,bald_macho_core.OutputMode.is_dylib_like,Bool.false_eq_true,ite_true,ite_false,libraries_run,bne_self_eq_false]

/-! ## The examples -/

/-- `-bundle` for macOS 11 and later. -/
def link : MachoLink.Meaning.Link := { (default : MachoLink.Meaning.Link) with
  job := { (default : MachoLink.Job) with options := { kind := .bundle }, arch := .arm64, platform := ⟨1,0xb0000,0xc0000⟩ } }

theorem stands : Stands input noSections.val (few [] : Slice Std.U32).val link where
  ready := {
    plain := ⟨by show Loaded .Bundle; simp [Loaded],rfl,h_guards,rfl,rfl,h_strings,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    names := ⟨by show ∀ s ∈ header.dylib_names.val, _; simp [h_names],by show ∀ r ∈ header.rpaths.val, _; simp [h_paths]⟩
    sections := by simp [noSections,few]
    segments := by show ∀ t ∈ segments.data_segs.val, _; simp [s_data]
    locals := by show tables.nlocal.val+tables.ndef.val < _; rw [few_locals.1,few_locals.2]; decide }
  grouped := ⟨by simp [Grouped,listed,few],by show ∀ t ∈ segments.data_segs.val, _; simp [s_data]⟩
  named := ⟨fun h => absurd h (by show ¬ isDylib .Bundle = true; decide),by show ∀ s ∈ header.dylib_names.val, _; simp [h_names],
    by show ∀ r ∈ header.rpaths.val, _; simp [h_paths]⟩
  arch := rfl
  kind := rfl
  platform := rfl
  intel h := absurd h (by show ¬ (true = false); decide)
  install h := absurd h (by show ¬ (MachoLink.Kind.bundle = .library); decide)
  runpaths := by show header.rpaths.val.map _ = _; rw [h_paths]; rfl
  strippable := rfl
  signed := rfl

/-- `header_asked` says something. -/
theorem asked : ∃ (u : Std.Usize) (out : Slice Std.U8), ∀ {n rest : List UInt8} {b : ByteArray} {x : MachoLink.Meaning.Seen}, Stamped u.val n (octets out.val) rest b →
    MachoLink.Meaning.Readable x b → link.Asked x := by
  obtain ⟨u,out,run⟩ := written
  obtain ⟨p,said,all⟩ := header_asked stands run
  obtain rfl := Option.some.inj said
  exact ⟨u,out,fun stamped readable => (all stamped readable).1⟩

/-- So does `header_readable`. -/
theorem readable : ∃ (flags : Nat) (u : Std.Usize) (out : Slice Std.U8), let all := commandsOf input noSections.val (few [] : Slice Std.U32).val flags
    ∀ {n rest : List UInt8} {b : ByteArray} {v : MachoLink.View} {r : MachoLink.Runtime.Contents}, Stamped u.val n (octets out.val) rest b →
      MachoLink.Image.read b = .ok v → Sound input .arm64 b.size → ({all with uuid := n} : MachoLink.Loads.Commands).Laid .arm64 b → MachoLink.Loads.Listed b v →
      r.header = ({all with uuid := n} : MachoLink.Loads.Commands).runtime .arm64 b →
      MachoLink.Loads.Commands.Used r b (v.pointers.toList.filter (·.stage == .start)) → MachoLink.Meaning.Readable (MachoLink.Meaning.seen b v r) b := by
  obtain ⟨u,out,run⟩ := written
  obtain ⟨flags,p,said,all⟩ := header_readable stands run
  obtain rfl := Option.some.inj said
  exact ⟨flags,u,out,fun stamped => all stamped⟩

/-- The tables follow each other: nothing before the strings, and then the signature at a multiple of 16. -/
theorem follow : MachoLink.Loads.Follow 0x4000 (tabled tables true) 0x4040 := by
  refine tables_follow made.choose_spec.1 (at_ := List.replicate 9 0x4000) (names := 0x4000) (final := 0x4010) ?_ ?_ ?_
  · simp [places]
  · simp [sizes,symbols]
  · intro strings signature is
    obtain ⟨rfl,rfl⟩ : 8 = strings ∧ 48 = signature := by simpa [last] using is
    simp only [sizes,Array.make]
    simp [MachoLink.Loads.Follow]

#print axioms asked
#print axioms readable
#print axioms follow
end MachoCommandExample
