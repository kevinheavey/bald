import NativeLine

/-! Command lines for which the assumptions of the proofs about native arguments hold together: `a.o`, `-o` with a name that is no UTF-8, and `@` with one. -/
open Aeneas Aeneas.Std Result bald_native_argv
open NativeMarks NativeHex NativeWords NativeReads NativeLine OwnedText
namespace NativeExample
set_option linter.unusedSimpArgs false

/-- The text of `-o` is two letters. Only a marked word is noted. -/
local instance : Foreign Unit where
  type0 := Unit
  function0 _ := ok 2#usize
  function1 s := ok (if mark <+: Slice.val s then (1#usize,1#usize) else (0#usize,0#usize))
  function2 _ := ok (.Ok ())

theorem reads : Reads Unit := by
  intro b two
  refine ⟨2#usize,rfl,Nat.le_refl _,two.length_le,fun p is => ?_⟩
  have : Slice.val p = Slice.val (toStr "-o") := by
    rw [is,show ((2#usize : Std.Usize).val) = [45#u8,111#u8].length from rfl,← List.prefix_iff_eq_take.mp two]
    decide +kernel
  rw [show p = toStr "-o" from Slice.ext _ _ this]
  exact literal_valid _ _

/-- `-o` and a byte that no text has. -/
def raw : List Std.U8 := [45#u8,111#u8,255#u8]
/-- `@` and such a name. -/
def file : List Std.U8 := [64#u8,97#u8,255#u8]
/-- `a.o` -/
def plain : List Std.U8 := [97#u8,46#u8,111#u8]

theorem small : raw.length + 100 ≤ Std.Usize.max ∧ file.length + 100 ≤ Std.Usize.max ∧ plain.length + 100 ≤ Std.Usize.max := by
  simp only [raw,file,plain,List.length_cons,List.length_nil]
  refine ⟨?_,?_,?_⟩ <;> scalar_tac

theorem native : ∃ t pre suf m, native_token (.from raw (by have := small; omega)) = ok t ∧ Cut raw pre suf m ∧ bytes t = pre ++ m ++ digits suf := by
  have := native_exact reads (.from raw (by have := small; omega)) (by rw [Slice.from_val]; have := small; simp only [raw,List.length_cons,List.length_nil] at this ⊢; omega)
  rwa [Slice.from_val] at this

theorem raw_file : std.ffi.os_str.OsString.into_string file = ok (.Err file) := by
  have no : String.fromUTF8? ⟨(file.map fun b => b.val.toUInt8).toArray⟩ = none := by decide +kernel
  simp only [std.ffi.os_str.OsString.into_string,no]

theorem token_file : token file true = response.reference (.from file (by have := small; omega)) := by
  rw [NativeLine.token_native file true (by have := small; omega) raw_file,ite_eq_left ⟨rfl,by simp [file]⟩]

/-- `@` and the name, as the parser reads the word that stands for it. -/
theorem reference : ∃ w, response.reference (.from file (by have := small; omega)) = ok w ∧
    ∀ s : Str, Slice.val s = bytes w → ∃ path whole, response.native_reference s = ok (.Ok (some (path,whole))) := by
  have few : (Slice.from file (by have := small; omega) : Slice Std.U8).val = 64#u8 :: [97#u8,255#u8] := by rw [Slice.from_val]; rfl
  obtain ⟨w,run,is⟩ := reference_exact _ [97#u8,255#u8] few (by rw [few]; have := small; simp only [file,List.length_cons,List.length_nil] at this ⊢; omega)
  refine ⟨w,run,fun s same => ?_⟩
  obtain ⟨whole,_,rest⟩ := is s same
  rw [ite_eq_right (by decide)] at rest
  obtain ⟨v,_,rest⟩ := rest
  exact ⟨_,whole,rest () rfl⟩

theorem text_plain : std.ffi.os_str.OsString.into_string plain = ok (.Ok "a.o") := by
  have yes : String.fromUTF8? ⟨(plain.map fun b => b.val.toUInt8).toArray⟩ = some "a.o" := by decide +kernel
  simp only [std.ffi.os_str.OsString.into_string,yes]

theorem text : ∃ w, token plain true = ok w ∧ (bytes w = plain ∨ bytes w = quote ++ plain) :=
  (text_returns plain true (by have := small; omega) "a.o" text_plain).imp fun _ h => ⟨h.1,h.2.1⟩

theorem token_raw : token raw true = native_token (.from raw (by have := small; omega)) := by
  have no : String.fromUTF8? ⟨(raw.map fun b => b.val.toUInt8).toArray⟩ = none := by decide +kernel
  rw [NativeLine.token_native raw true (by have := small; omega) (by simp only [std.ffi.os_str.OsString.into_string,no]),
    ite_eq_right (by simp [raw,List.cons_prefix_cons])]

/-- `a.o` and `-o` with its name. -/
theorem line : ∃ (args : alloc.vec.Vec std.ffi.os_str.OsString) (t u : String), args.val = [plain,raw] ∧ token plain true = ok t ∧ token raw true = ok u ∧
    ∃ v, transport_words args true = ok v ∧ v.val = [t,u].take (placed ([t,u].map bytes)) ++ [header] ++ [t,u].drop (placed ([t,u].map bytes)) := by
  obtain ⟨t,first,shape⟩ := text
  obtain ⟨u,pre,suf,m,second,cut,is_u⟩ := native
  have second : token raw true = ok u := token_raw.trans second
  have big : 200 ≤ Std.Usize.max := by scalar_tac
  let args : alloc.vec.Vec std.ffi.os_str.OsString := .from [plain,raw] (by simp only [List.length_cons,List.length_nil]; omega)
  have is : args.val = [plain,raw] := by simp [args]
  refine ⟨args,t,u,is,first,second,line_exact args true [t,u] (by rw [is]; exact .cons first (.cons second .nil))
    (by rw [is]; simp only [List.length_cons,List.length_nil]; omega) ?_⟩
  have marks : mark.length = 28 ∧ whole.length = 30 ∧ quote.length = 29 := by decide +kernel
  have few : pre.length + suf.length = 3 := by rw [← List.length_append,← cut.split]; rfl
  have long : m.length ≤ 30 := by rcases cut.marker with rfl | ⟨rfl,_⟩ <;> omega
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · rcases shape with e | e <;> rw [e] <;> simp only [List.length_append,marks,plain,List.length_cons,List.length_nil] <;> omega
  · rw [is_u,List.length_append,List.length_append,count]; omega

/-- The parser holds one word. It gives back `-o` with its name. -/
theorem word : ∃ s : Str, Slice.val s = [45#u8,111#u8] ++ mark ++ digits [255#u8] ∧
    ∃ (w : alloc.vec.Vec Std.U8) (p : Parse), Parse.word_bytes ⟨true,.from [(1#usize,1#usize)] (by simp; scalar_tac),0#usize⟩ s = ok (.Ok (some w),p) ∧
      w.val = raw ∧ p.consumed.val = 1 := by
  let s : Str := .from ([45#u8,111#u8] ++ mark ++ digits [255#u8]) (by
    rw [List.length_append,List.length_append,mark_bytes,count]; simp; scalar_tac)
  have is : Slice.val s = [45#u8,111#u8] ++ mark ++ digits [255#u8] := Slice.from_val ..
  refine ⟨s,is,?_⟩
  have h := word_exact ⟨true,.from [(1#usize,1#usize)] (by simp; scalar_tac),0#usize⟩ s [45#u8,111#u8] mark [255#u8] (.inl rfl) is
    (fun t same => ⟨rfl,(1#usize,1#usize),by
      change ok (if mark <+: Slice.val t then _ else _) = _
      rw [ite_eq_left (same ▸ List.prefix_append ..)],by simp⟩)
    (fun _ => ⟨rfl,(0#usize,0#usize),by
      change ok (if mark <+: Slice.val s then _ else _) = _
      rw [ite_eq_right (by rw [is,mark_bytes]; simp [List.cons_prefix_cons])],by simp⟩)
    (by simp; scalar_tac)
  rw [ite_eq_right (by decide)] at h
  obtain ⟨w,c,run,same,one⟩ := h
  exact ⟨w,_,run,same,by simpa using one⟩

#print axioms native
#print axioms token_file
#print axioms token_raw
#print axioms reference
#print axioms text
#print axioms line
#print axioms word
end NativeExample
