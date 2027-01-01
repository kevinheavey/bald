import CommandClaim

/-! A driver that keeps all of `CommandClaim.Driver` exists. So the theorems about every driver say something about one: the assumptions about
the parser's first state, the search for libraries and the reader of library scripts hold together, for all files at once. -/
open Aeneas Aeneas.Std Result
open bald_args LinkReference LinkReference.ScriptSource
open CoreLink (Files)
open CommandFiles LibraryFormats
open bald_library_target (Library)
open LibraryJudge (neighbour)
namespace CommandDriver

/-! ## A reader of files -/

theorem raw_of (l : List UInt8) : raw (l.map fun b => (⟨b.toBitVec⟩ : Std.U8)) = l := by
  unfold raw
  rw [List.map_map]
  exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)

theorem raw_length (l : List Std.U8) : (raw l).length = l.length := by simp [raw]

/-- The bytes as an array, if there are as many. -/
theorem array_of {n : Usize} {l : List UInt8} (h : l.length = n.val) : ∃ a : Std.Array Std.U8 n, raw a.val = l :=
  ⟨Std.Array.make n (l.map fun b => ⟨b.toBitVec⟩) (by simpa using h),by simpa using raw_of l⟩

theorem vec_of {l : List UInt8} (h : l.length ≤ Usize.max) : ∃ v : alloc.vec.Vec Std.U8, raw v.val = l :=
  ⟨alloc.vec.Vec.from (l.map fun b => ⟨b.toBitVec⟩) (by simpa using h),by
    rw [show (alloc.vec.Vec.from _ _).val = _ from Slice.from_val _ _]; exact raw_of l⟩

open Classical in
/-- Read an array out of an answer. -/
noncomputable def arrayOf (n : Usize) (o : Option (List UInt8)) : Option (Std.Array Std.U8 n) :=
  o.bind fun l => if h : ∃ a : Std.Array Std.U8 n, raw a.val = l then some h.choose else none

theorem arrayOf_exact {n : Usize} {o : Option (List UInt8)} (h : ∀ l ∈ o, l.length = n.val) :
    (arrayOf n o).map (fun a => raw a.val) = o := by
  cases o with
  | none => rfl
  | some l =>
    have there := array_of (h l rfl)
    simp only [arrayOf,Option.bind_some,dite_eq_left there,Option.map_some,there.choose_spec]

open Classical in
noncomputable def vecOf (o : Option (List UInt8)) : Option (alloc.vec.Vec Std.U8) :=
  o.bind fun l => if h : ∃ v : alloc.vec.Vec Std.U8, raw v.val = l then some h.choose else none

theorem vecOf_exact {o : Option (List UInt8)} (h : ∀ l ∈ o, l.length ≤ Usize.max) : (vecOf o).map (fun v => raw v.val) = o := by
  cases o with
  | none => rfl
  | some l =>
    have there := vec_of (h l rfl)
    simp only [vecOf,Option.bind_some,dite_eq_left there,Option.map_some,there.choose_spec]

theorem piece_length {b : ByteArray} {p n : Nat} : ∀ l ∈ piece b p n, l.length = n := by
  intro l m
  unfold piece at m
  split at m
  · cases m
    simp only [Array.length_toList]
    change (b.extract p (p+n)).size = n
    rw [ByteArray.size_extract]
    omega
  · cases m

/-- A reader whose state is the path and the bytes of a file. -/
noncomputable def reader (files : Files) : Library (String × ByteArray) where
  head f i := ok (arrayOf 20#usize (piece f.2 i.val 20),f)
  header f i := ok (arrayOf 60#usize (piece f.2 i.val 60),f)
  bytes f i n := ok (vecOf (piece f.2 i.val n.val),f)
  text f := ok (vecOf (some f.2.data.toList),f)
  beside f title := ok ((neighbour files.read f.1 (raw title.val)).map (("",·)),f)

/-- The states for the file at a path. -/
def Of (p : String) (b : ByteArray) (f : String × ByteArray) : Prop := f = (p,b) ∧ b.size ≤ Usize.max

theorem reads (files : Files) (p : String) (b : ByteArray) : LibraryMember.Reads (reader files) b (Of p b) where
  head := by rintro f i ⟨rfl,small⟩; exact ⟨_,_,rfl,⟨rfl,small⟩,arrayOf_exact piece_length⟩
  header := by rintro f i ⟨rfl,small⟩; exact ⟨_,_,rfl,⟨rfl,small⟩,arrayOf_exact piece_length⟩
  bytes := by
    rintro f i n ⟨rfl,small⟩
    exact ⟨_,_,rfl,⟨rfl,small⟩,vecOf_exact fun l m => by rw [piece_length l m]; scalar_tac⟩
  text := by
    rintro f ⟨rfl,small⟩
    have all := vecOf_exact (o := some b.data.toList) (by rintro l ⟨⟩; exact small)
    cases e : vecOf (some b.data.toList) with
    | none => rw [e] at all; cases all
    | some v => rw [e] at all; exact ⟨v,_,congrArg (fun o => ok (o,_)) e,⟨rfl,small⟩,Option.some.inj all⟩

theorem beside {files : Files} (fits : Fits files) (p : String) (b : ByteArray) :
    LibraryJudge.Beside (reader files) (Of p b) (neighbour files.read p) := by
  rintro f title ⟨rfl,small⟩
  refine ⟨_,_,rfl,⟨rfl,small⟩,?_⟩
  cases e : neighbour files.read p (raw title.val) with
  | none => simp only [Option.map_none]
  | some c =>
    simp only [Option.map_some]
    have short : c.size ≤ Usize.max := by
      unfold neighbour at e
      obtain ⟨t,_,there⟩ := Option.bind_eq_some_iff.mp e
      exact (fits.disk _ _ there).2
    exact ⟨c,Of "" c,rfl,reads files "" c,⟨rfl,short⟩,short⟩

/-- The bytes of a text. -/
theorem slice_of (t : String) (small : t.toUTF8.size ≤ U32.max) : ∃ s : Slice Std.U8, raw s.val = t.toUTF8.data.toList :=
  ⟨Slice.from (t.toUTF8.data.toList.map fun b => ⟨b.toBitVec⟩) (by
    have : t.toUTF8.data.toList.length = t.toUTF8.size := rfl
    simp only [List.length_map]; scalar_tac),by rw [Slice.from_val]; exact raw_of _⟩

theorem lookup_possible {files : Files} (fits : Fits files) : Nonempty (Lookup files (taken files)) := by
  obtain ⟨machine,is_⟩ := array_of (n := 4#usize) (l := [2,1,62,0]) rfl
  obtain ⟨format,named_⟩ := slice_of "elf64-x86-64" (by
    have : "elf64-x86-64".toUTF8.size = 12 := by decide +kernel
    rw [this]; scalar_tac)
  have small p b (h : files.read p = some b) := (fits.disk p b h).2
  refine ⟨{
    reader := reader files, machine, machine_is := is_, format, alias_ := format, format_is := named_, alias_is := named_
    Of, reads := reads files, beside := beside fits, small
    opens := fun p => ?_}⟩
  obtain ⟨t1,t2,t3⟩ := LibraryJudge.takes_table (reader files) machine format format
  cases h : files.read p with
  | none => exact ⟨_,.nothing h,fun yes g run => by rw [t1] at run; rw [taken_absent h]; simp at run; exact run.1.symm⟩
  | some b =>
    by_cases long : b.size < 20
    · refine ⟨_,.unread h long,fun yes g run => ?_⟩
      rw [t2] at run
      simp only [ok.injEq,Prod.mk.injEq] at run
      rw [taken_verdict h,← run.1]
      unfold LibraryJudge.verdict judge
      have : (b.extract 0 20).data.toList.length < 20 := by simp [ByteArray.size_data]; omega
      simp only [this,ite_true]
    have twenty : (b.extract 0 20).data.toList.length = 20 := by
      change (b.extract 0 20).size = 20
      rw [ByteArray.size_extract]; omega
    obtain ⟨first,start⟩ := array_of (n := 20#usize) twenty
    refine ⟨_,.file h (by omega) start ⟨rfl,small p b h⟩,fun yes g run => ?_⟩
    have names (w : List UInt8) : named format format w = LinkReference.ScriptSource.fits .x86 w := by
      unfold named
      rw [named_,Bool.or_self,LibraryJudge.names_x86]
    obtain ⟨g',run',_⟩ := LibraryJudge.judged .x86 files.read p machine (is_.trans LibraryJudge.bytes_x86.symm)
      format format names first start (reads files p b) (beside fits p b) (small p b h) small (p,b) ⟨rfl,small p b h⟩
    rw [t3 _ _ _ _ run'] at run
    rw [taken_verdict h]
    simp only [ok.injEq,Prod.mk.injEq] at run
    exact run.1

/-! ## The search and the first state -/

theorem bytes_unique {x : Str} {v w : String} (h : LibraryReference.Bytes x v) (k : LibraryReference.Bytes x w) : v = w := by
  have : v.toByteArray = w.toByteArray := by
    apply ByteArray.ext
    exact Array.toList_inj.mp (h.symm.trans k)
  exact String.toByteArray_inj.mp this

open Classical in
/-- The text of a word. -/
noncomputable def nameOf (x : Str) : String := if h : ∃ w, LibraryReference.Bytes x w then h.choose else ""

theorem named_ {x : Str} {w : String} (h : LibraryReference.Bytes x w) : nameOf x = w := by
  have there : ∃ w, LibraryReference.Bytes x w := ⟨w,h⟩
  simp only [nameOf,dite_eq_left there]
  exact bytes_unique there.choose_spec h

theorem search_possible {files : Files} (fits : Fits files) (dirs : List String) : Nonempty (Search files dirs) := by
  obtain ⟨judges⟩ := lookup_possible fits
  have run : IteratorStream.Reads (fun l : List String => ok (l.head?,l.tail)) dirs dirs := by
    induction dirs with
    | nil => exact .nil rfl
    | cons d ds ih => exact .cons rfl ih
  exact ⟨{
    D := String, T := String, F := Unit, I := List String, J := List String, N := String, H := String, G := String
    copy := {cloneInst := {clone := ok}}
    into := {iteratorInst := {next := fun l => ok (l.head?,l.tail)}, into_iter := ok}
    lookup := {
      FnOnceInst := {call_once := fun _ _ => ok none}
      call_mut := fun _ at_ => ok (let p := at_.1 ++ "/" ++ nameOf at_.2; if taken files p then some p else none,())}
    places := dirs, iter := dirs, list := dirs, start := rfl, reads := run, dir := id, same := List.map_id _
    first := (), found := id, injective := Function.injective_id, takes := taken files, judges
    honest := fun _ d file w h => ⟨(),by simp only [named_ h,id]⟩
    ask := {
      FnOnceInst := {call_once := fun _ _ => ok none}
      call_mut := fun n place => ok (if taken files (spot id id id n place) then some (spot id id id n place) else none,n)}
    about := id, begins := fun n => ⟨n,rfl⟩, near := id, here := id, nears := fun p => ⟨p,rfl⟩, heres := fun p => ⟨p,rfl⟩
    answers := fun g place => ⟨g,rfl,rfl⟩}⟩

/-- Types and functions that the translation leaves open, as small as they can be. -/
instance world : Foreign Unit where
  type0 := Unit
  type1 := Unit
  type2 := Unit
  type3 := Unit
  type4 := Unit
  type5 := Unit
  type6 := Unit
  type7 := Unit
  type8 := Unit
  type9 := Unit
  type10 := Unit
  type11 := Unit
  type12 := Unit
  type13 := Unit
  function0 s := ok (.Ok (),s)
  function1 := ok ()
  function2 := ok ()
  function3 := ok ()
  function4 := ok ()

theorem begins : ∃ s : bald_args_state.ParseState (σ := Unit), bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s := by
  obtain ⟨_,i,_⟩ := CommandStart.input
  obtain ⟨_,c,_⟩ := CommandStart.common
  obtain ⟨_,y,_⟩ := CommandStart.layout (l := ()) rfl
  obtain ⟨_,l,_⟩ := CommandStart.link
  obtain ⟨_,d,_⟩ := CommandStart.dynamic
  obtain ⟨_,o,_⟩ := CommandStart.optimization
  obtain ⟨_,m,_⟩ := CommandStart.macho
  obtain ⟨_,s⟩ : ∃ x, bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default = ok x := by
    simp [bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default,
      bald_args_common.side_output.Destination.Insts.CoreDefaultDefault.default]
  simp [bald_args_state.ParseState.Insts.CoreDefaultDefault.default,i,c,y,l,d,o,m,s,
    bald_args_common.IgnoredArgs.Insts.CoreDefaultDefault.default,bald_args_state.DiagnosticsState.Insts.CoreDefaultDefault.default,
    bald_args_elf.DiagnosticsArgs.Insts.CoreDefaultDefault.default,bald_args_state.ScriptState.Insts.CoreDefaultDefault.default,
    bald_script_types.names.ScriptNames.Insts.CoreDefaultDefault.default,
    std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
    bald_script_text.replay.InsertScripts.Insts.CoreDefaultDefault.default,Pair.Insts.CoreDefaultDefault.default,
    bald_args_pe.PeArgs.Insts.CoreDefaultDefault.default,bald_args_pe.entry.Request.Insts.CoreDefaultDefault.default,
    bald_args_state.pe_sizes.SizeErrors.Insts.CoreDefaultDefault.default,bald_args_last_wins.Deferred.Insts.CoreDefaultDefault.default,
    core.default.DefaultBool.default,core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    Foreign.function1,Foreign.function2,Foreign.function3]

/-- **All assumptions about the driver hold together.** -/
theorem driver_possible : Nonempty (CommandClaim.Driver Unit) := by
  classical
  obtain ⟨first,fresh⟩ := begins
  exact ⟨{
    first
    before := ⟨none,none,none,⟨false,alloc.vec.Vec.new _,0#usize⟩,alloc.vec.Vec.new _,false,true⟩
    start := ⟨fresh,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩
    search := fun files fits _ _ _ _ _ _ _ dirs _ => (search_possible fits dirs).some
    scripts := fun files base closed start => (scripts_possible files base closed start).some}⟩

#print axioms driver_possible
end CommandDriver
