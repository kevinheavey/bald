import RunForward
import WasmLoaderAlign
import WasmPrefixSteps

/-! The start of a shared library that needs another one, exports a thread-local variable and imports a weak function. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix LinkBytes ParseRun WasmPrefixLoader WasmFramed WasmPrefix WasmPrefixSteps
open WasmLink.Tables (Laid customParts)
namespace WasmPrefixExample

macro "small" : tactic => `(tactic| first | (simp; done) | (simp; scalar_tac))
def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by small) : Slice α := .from l h

def variable_ : Str := slice [116#u8]
def env : Str := slice [101#u8]
def function : Str := slice [102#u8]
def tls : alloc.vec.Vec (Str × Std.U32) := ⟨slice [(variable_,256#u32)]⟩
def weak : alloc.vec.Vec ((Str × Str) × (Std.U32 × Str)) := ⟨slice [((env,function),(1#u32,function))]⟩

instance foreign : Foreign Unit := by constructor <;> (intros; exact Unit)
/-- Some value of a type, field by field. -/
macro "any" : tactic => `(tactic| repeat' first | exact () | exact default | exact false | exact none | exact 0#usize | exact Slice.new _ | exact Nat.zero_le _ | constructor!)
noncomputable def segment : bald_wasm_object.object.Chunk := by any
noncomputable def buffer : bald_wasm_object.object.Symbol := by any
noncomputable def object : bald_wasm_object.object.Object := by any
/-- The object file has a segment that is aligned to 8, and a common symbol that is aligned to 16. -/
noncomputable def file : bald_wasm_object.object.Object := {object with
  data := ⟨slice [{segment with alignment_and_flags := 131#u8}]⟩
  symbols := ⟨slice [{buffer with flags := 7#u32, alignment := 4#u32}]⟩}
noncomputable def files : alloc.vec.Vec bald_wasm_object.object.Object := ⟨slice [file]⟩
def used : Slice Bool := slice [true]

/-- What the functions say that have no model: the link is for position-independent code with threads, and its one object is in it. -/
noncomputable instance calls : Calls Unit := by
  constructor <;> (intros; first | exact ok true | exact ok tls | exact ok weak | exact ok files | exact ok used | exact fail .panic)

noncomputable def some_ : Prefix := by any
noncomputable def needed : bald_wasm_dso.dso.Library := by any

/-- The library has 64 bytes of data and three table entries. -/
noncomputable def input : Prefix := {some_ with
  opts := {some_.opts with runtime_paths := ⟨slice []⟩}
  libraries := slice [{needed with «name» := "c"}]
  data_end := 64#u64
  table_size := 3#u64
  data := slice [(0#usize,0#usize)]
  function_layout := {some_.function_layout with initializer := some ⟨1#u32,.ImportedBss⟩}}

def header : Buffer := ⟨slice [0#u8,97#u8,115#u8,109#u8,1#u8,0#u8,0#u8,0#u8]⟩

theorem libraries : input.libraries.val = [{needed with «name» := "c"}] := Slice.from_val _ _
theorem paths : input.opts.runtime_paths.val = [] := Slice.from_val _ _

/-- A writer returns something longer by what it writes. -/
theorem wrote {out : Buffer} {s : ByteArray} {r : Result Buffer} (h : Puts out s r) {n : Nat} (k : Nat) (before : out.val.length ≤ n) (long : s.size ≤ k)
    (small : n+k ≤ 1000) : ∃ w, r = ok w ∧ w.val.length ≤ n+k := by
  obtain ⟨w,run,is⟩ := h (by scalar_tac)
  have := congrArg ByteArray.size is
  simp only [ByteArray.size_append,bytes_size] at this
  exact ⟨w,run,by omega⟩

theorem tls_one : (UScalar.cast .U32 (alloc.vec.Vec.len tls) : Std.U32).val = 1 := by rw [UScalar.cast_val_eq,show (alloc.vec.Vec.len tls).val = 1 from rfl]; rfl
theorem weak_one : (UScalar.cast .U32 (alloc.vec.Vec.len weak) : Std.U32).val = 1 := by rw [UScalar.cast_val_eq,show (alloc.vec.Vec.len weak).val = 1 from rfl]; rfl

theorem narrow {v : Std.U64} {w : Std.U32} (same_ : w.val = v.val) : core.convert.num.TryFromU32U64.try_from v = ok (.Ok w) := by
  obtain ⟨r,run,yes,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  obtain ⟨y,rfl,is⟩ := yes (by scalar_tac)
  rw [run,UScalar.eq_of_val_eq (is.trans same_.symm)]

theorem aligned : dylink.alignment input = ok 4#u32 := by
  unfold dylink.alignment
  forward [input, files, file, used, slice, calls]

/-- `alignment_enough` speaks of the segment, the common symbol and the word that marks shared memory as filled. -/
theorem enough : ∃ c s, file.data.val[0]? = some c ∧ file.symbols.val = [s] ∧ c.alignment_and_flags.val % 128 ≤ 4 ∧ s.alignment.val ≤ 4 ∧ 2 ≤ 4 := by
  obtain ⟨objects,active,a,b,segments,commons,flag⟩ := WasmLoaderAlign.alignment_enough aligned
  obtain rfl := Result.ok_injective (show ok files = ok objects from a)
  obtain rfl := Result.ok_injective (show ok used = ok active from b)
  have one : files.val = [file] := Slice.from_val _ _
  have live : input.data.val = [(0#usize,0#usize)] := Slice.from_val _ _
  have symbols : file.symbols.val = [{buffer with flags := 7#u32, alignment := 4#u32}] := Slice.from_val _ _
  obtain ⟨o,c,object_,segment_,low⟩ := segments (0#usize,0#usize) (by simp [live])
  obtain rfl : file = o := by simpa [one] using object_
  exact ⟨c,_,segment_,symbols,low,commons 0#usize file (by simp [one]) (by simp [used,slice]) _ (by simp [symbols]) rfl,flag rfl rfl rfl⟩

theorem said : ∃ p, dylink.describe input (alloc.vec.Vec.from [] (by simp)) = ok (.Ok (),p) ∧ p.val.length ≤ 200 := by
  obtain ⟨p1,r1,l1⟩ := wrote (n := 0) (WasmBytes.name_put (alloc.vec.Vec.from [] (by simp)) (toStr "dylink.0") (by decide +kernel)) 20 (by simp) (by decide +kernel) (by decide)
  obtain ⟨p2,r2,l2⟩ := wrote (WasmSections.dylink_sizes_put p1 64#u32 4#u32 3#u32) 20 l1 (by decide +kernel) (by decide)
  have short : (letters "c").val.length < 2^32 := letters_short (by decide)
  have rows := mapped dylink.describe.closure.Insts.CoreOpsFunctionFnMutTupleShared4LibraryShared5Str () (fun l => letters l.name)
    (core.iter.traits.iterator.Iterator.Yields.ofSlice input.libraries 0) (fun l hl => by
      rw [libraries] at hl
      obtain rfl := List.mem_singleton.mp (List.mem_of_mem_drop hl)
      exact bind_ok.mpr ⟨_,(letters_exact (s := "c") (by decide)).1,rfl⟩)
  rw [libraries] at rows
  obtain ⟨p3,r3,l3⟩ := wrote (WasmSections.dylink_names_put _ _ _ rows (by simpa using short) 2#u8 1#u32 (by simp) (by
    simp only [List.drop_zero,List.map_cons,List.map_nil,named_letters (t := "c") (by decide)]; decide +kernel) p2) 20 l2 (by
    simp only [List.drop_zero,List.map_cons,List.map_nil,named_letters (t := "c") (by decide)]; decide +kernel) (by decide)
  have exports_ := copied_yields (BuiltinCopy (Str × Std.U32)) (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref tls) 0)
  rw [show (alloc.vec.Vec.deref tls).val.drop 0 = [(variable_,256#u32)] from Slice.from_val _ _] at exports_
  obtain ⟨p4,r4,l4⟩ := wrote ((WasmSections.dylink_exports_put _ _ _ exports_ (by simp [variable_,slice]) (UScalar.cast .U32 (alloc.vec.Vec.len tls)) tls_one (by decide +kernel) p3).as (q := bald_wasm_image_prefix.bald_wasm_index_sections.dylink.exports _ p3 _ _) rfl) 20 l3 (by decide +kernel) (by decide)
  have imports_ := mapped dylink.describe.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4PairPairShared5StrShared6StrPairU32Shared7StrTupleShared8StrShared9StrU32 ()
    (fun i => (i.1.1,i.1.2,i.2.1)) (core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref weak) 0) (fun ⟨⟨_,_⟩,_,_⟩ _ => rfl)
  rw [show (alloc.vec.Vec.deref weak).val.drop 0 = [((env,function),(1#u32,function))] from Slice.from_val _ _] at imports_
  obtain ⟨p5,r5,l5⟩ := wrote ((WasmSections.dylink_imports_put _ _ _ imports_ (by simp [env,function,slice]) (UScalar.cast .U32 (alloc.vec.Vec.len weak)) weak_one (by decide +kernel) p4).as (q := bald_wasm_image_prefix.bald_wasm_index_sections.dylink.imports _ p4 _ _) rfl) 20 l4 (by decide +kernel) (by decide)
  refine ⟨p5,?_,by omega⟩
  unfold dylink.describe
  refine bind_ok.mpr ⟨true,rfl,bind_ok.mpr ⟨(64#u64,3#u64),rfl,?_⟩⟩
  refine bind_ok.mpr ⟨.Ok 64#u32,narrow rfl,bind_ok.mpr ⟨.Ok 64#u32,rfl,bind_ok.mpr ⟨_,rfl,?_⟩⟩⟩
  refine bind_ok.mpr ⟨p1,r1,bind_ok.mpr ⟨4#u32,aligned,?_⟩⟩
  refine bind_ok.mpr ⟨.Ok 3#u32,narrow rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨p2,r2,?_⟩⟩⟩
  have full : core.slice.Slice.is_empty input.libraries = ok false := by
    obtain ⟨b,run⟩ : ∃ b, core.slice.Slice.is_empty input.libraries = ok b := ⟨_,rfl⟩
    have := empty_exact run
    rw [libraries] at this
    rw [run,this]; rfl
  have count : UScalar.cast .U32 (Slice.len input.libraries) = 1#u32 := UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq,Slice.len_val,Slice.length,libraries]; rfl)
  refine bind_ok.mpr ⟨false,full,bind_ok.mpr ⟨p3,?_,?_⟩⟩
  · rw [← count] at r3
    exact bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,r3⟩⟩⟩
  refine bind_ok.mpr ⟨tls,rfl,bind_ok.mpr ⟨false,rfl,bind_ok.mpr ⟨p4,?_,?_⟩⟩⟩
  · exact bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,r4⟩⟩⟩
  refine bind_ok.mpr ⟨weak,rfl,bind_ok.mpr ⟨false,rfl,bind_ok.mpr ⟨p5,?_,?_⟩⟩⟩
  · exact bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,rfl,r5⟩⟩⟩
  exact bind_ok.mpr ⟨true,rfl,rfl⟩

theorem started : bytes header.val = WasmLink.Tables.header := by
  rw [show header.val = _ from Slice.from_val _ _]; rfl

/-- The file starts with a section that says what the loader has to do: load `c`, make room for the data and the table, and look for `f`. -/
def asks : WasmLink.Dylink where
  memorySize := 64
  memoryAlign := 4
  tableSize := 3
  tableAlign := 0
  needed := ["c"]
  exports := [("t",256)]
  imports := [("e","f",1)]
  runpaths := []
def told : WasmLink.Custom := ⟨"dylink.0",WasmLink.Tables.dylink.put asks⟩

/-- **The start of the library**, as `loader_laid` has it. -/
theorem laid : ∃ o p, dylink.write input header (alloc.vec.Vec.new Std.U8) = ok (.Ok (),o,p) ∧ Laid (bytes o.val) (customParts [told]) := by
  obtain ⟨p,run,small⟩ := said
  have eight : header.val.length = 8 := by rw [show header.val = _ from Slice.from_val _ _]; rfl
  have same_ : (alloc.vec.Vec.deref p).val = p.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨o,wrote_,is⟩ := section_plain header 0#u8 (alloc.vec.Vec.deref p) (by rw [same_]; omega) (by
    have := unsigned_five (n := p.val.length) (by omega)
    simp [WasmLink.Tables.Frame.bytes,WasmLink.Tables.Frame.plain,same_]
    scalar_tac)
  have wrote_ : dylink.write input header (alloc.vec.Vec.new Std.U8) = ok (.Ok (),o,p) := by
    unfold dylink.write
    exact bind_ok.mpr ⟨true,rfl,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨_,run,bind_ok.mpr ⟨_,rfl,bind_ok.mpr ⟨o,wrote_,rfl⟩⟩⟩⟩⟩
  refine ⟨o,p,wrote_,?_⟩
  rcases loader_laid started wrote_ with ⟨fs,_,same_,none_⟩ | ⟨pic,size,align,entries,t,w,a,sizes,b,c,d,h⟩
  · cases List.map_eq_nil_iff.mp none_
    rw [same_] at is
    have := congrArg ByteArray.size is
    simp [WasmLink.Tables.file,started,WasmLink.Tables.Frame.bytes] at this
  · obtain rfl := Result.ok_injective (show ok true = ok pic from a)
    obtain rfl := Result.ok_injective (aligned.symm.trans b)
    obtain rfl := Result.ok_injective (show ok tls = ok t from c)
    obtain rfl := Result.ok_injective (show ok weak = ok w from d)
    obtain rfl : size = 64#u32 := UScalar.eq_of_val_eq sizes.1
    obtain rfl : entries = 3#u32 := UScalar.eq_of_val_eq sizes.2
    have is : WasmPrefixLoader.meant input 64#u32 4#u32 3#u32 tls.val weak.val = asks := by
      unfold WasmPrefixLoader.meant
      rw [libraries,paths,show tls.val = _ from Slice.from_val _ _,show weak.val = _ from Slice.from_val _ _]
      simp only [List.map_cons,List.map_nil,show CoreLink.named "c" = "c" by decide +kernel,show WasmBytes.named variable_ = "t" by decide +kernel,
        show WasmBytes.named env = "e" by decide +kernel,show WasmBytes.named function = "f" by decide +kernel]
      rfl
    have is' : described input 64#u32 4#u32 3#u32 tls.val weak.val = told := by unfold described; rw [is]; rfl
    rw [is',is] at h
    refine h ?_ ?_ ?_ ?_ ?_ (by decide +kernel) ?_
    · rw [libraries]; simp; decide +kernel
    · rw [show tls.val = _ from Slice.from_val _ _]; simp [variable_,slice]
    · rw [show weak.val = _ from Slice.from_val _ _]; simp [env,function,slice]
    · rw [paths]; nofun
    · constructor <;> decide +kernel
    · exact Nat.le_trans (show _ ≤ 1000 by decide +kernel) (by scalar_tac)

#print axioms laid
#print axioms enough
end WasmPrefixExample
