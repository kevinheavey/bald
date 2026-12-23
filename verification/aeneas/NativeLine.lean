import NativeReads

/-! A whole command line keeps the order and the number of its arguments, and a response file with a native name keeps
both of its readings. -/
open Aeneas Aeneas.Std Result ControlFlow bald_native_argv
namespace NativeLine
set_option linter.unusedSimpArgs false
open NativeMarks NativeHex NativeWords OwnedText

variable {σ : Type} [Foreign σ]

def header : String := "--bald-internal-native-argv"

/-- How many words at `rest` choose the driver. -/
def dispatch (word : List Std.U8) : Nat :=
  if word = Slice.val (toStr "--flavor") ∨ word = Slice.val (toStr "-flavor") then 2
  else if word = Slice.val (toStr "-run") ∨ word = Slice.val (toStr "--run") then 1 else 0

/-- The header follows the words that the process reads before it parses any option. -/
def placed (words : List (List Std.U8)) : Nat :=
  let first := if words.head? = some (Slice.val bald_env.isolated.HEADER) then 1 else 0
  first + min ((words[first]?.map dispatch).getD 0) (words.length - first)

private theorem same (s t : Str) : core.str.traits.PartialEqStr.eq s t = ok (decide (Slice.val s = Slice.val t)) := by
  unfold core.str.traits.PartialEqStr.eq
  congr 1
  exact decide_eq_decide.mpr ⟨congrArg _,fun h => by apply Slice.ext; exact h⟩

private theorem dispatch_exact (words : Slice String) (i : Std.Usize) (inside : i.val ≤ words.val.length)
    (short : ∀ w ∈ words.val, (bytes w).length ≤ Std.Usize.max) :
    ∃ n, dispatch_words words i = ok n ∧ n.val = (((words.val.map bytes)[i.val]?).map dispatch).getD 0 := by
  unfold dispatch_words
  by_cases e : i = Slice.len words
  · have : i.val = words.val.length := by rw [e]; simp
    exact ⟨0#usize,by simp [e],by simp [this]⟩
  · have lt : i.val < words.val.length := by
      have : i.val ≠ words.val.length := fun h => e (UScalar.eq_of_val_eq (by simp [h]))
      omega
    have pick : Slice.index_usize words i = ok words.val[i.val] := by
      simp [Slice.index_usize,lt]
    obtain ⟨s,run,sv,-⟩ := borrow words.val[i.val] (short _ (List.getElem_mem lt))
    have run : alloc.string.String.as_str words.val[i.val] = ok s := run
    simp only [e,ite_false,pick,run,bind_ok,same,sv,List.getElem?_map,List.getElem?_eq_getElem lt,Option.map_some,Option.getD_some,dispatch,
      decide_eq_true_eq]
    generalize bytes words.val[i.val] = w
    split
    · next h => exact ⟨2#usize,rfl,by simp [h]⟩
    · next h =>
      split
      · next k => exact ⟨2#usize,rfl,by simp [k]⟩
      · next k =>
        split
        · next l => exact ⟨1#usize,rfl,by rw [ite_eq_right (not_or.mpr ⟨h,k⟩),ite_eq_left (.inl l)]; rfl⟩
        · next l =>
          split
          · next r => exact ⟨1#usize,rfl,by rw [ite_eq_right (not_or.mpr ⟨h,k⟩),ite_eq_left (.inr r)]; rfl⟩
          · next r => exact ⟨0#usize,rfl,by rw [ite_eq_right (not_or.mpr ⟨h,k⟩),ite_eq_right (not_or.mpr ⟨l,r⟩)]; rfl⟩

private theorem position_exact (words : Slice String) (short : ∀ w ∈ words.val, (bytes w).length ≤ Std.Usize.max) :
    ∃ n, header_position words = ok n ∧ n.val = placed (words.val.map bytes) ∧ n.val ≤ words.val.length := by
  have first : ∃ f : Std.Usize, f.val = (if (words.val.map bytes).head? = some (Slice.val bald_env.isolated.HEADER) then 1 else 0) ∧
      f.val ≤ words.val.length ∧ ∀ n r z, dispatch_words words f = ok n →
        Slice.len words - f = ok r → Std.Usize.wrapping_sub (Slice.len words) f = r →
        f + core.cmp.impls.OrdUsize.min n r = ok z → Std.Usize.wrapping_add f (core.cmp.impls.OrdUsize.min n r) = z →
        header_position words = ok z := by
    cases e : words.val with
    | nil =>
      refine ⟨0#usize,by simp,by simp,fun n r z run sub subw add addw => ?_⟩
      unfold header_position
      simp only [core.slice.Slice.is_empty,Slice.length,e,List.length_nil,decide_true,ite_true,bind_ok,lift,core.convert.num.FromUsizeBool.from,
        Bool.false_eq_true,ite_false,run,sub,subw,add,addw]
    | cons w rest =>
      obtain ⟨s,view,sv,-⟩ := borrow w (short w (by rw [e]; exact List.mem_cons_self))
      have pick : Slice.index_usize words 0#usize = ok w := by simp [Slice.index_usize,e]
      refine ⟨core.convert.num.FromUsizeBool.from (decide (bytes w = Slice.val bald_env.isolated.HEADER)),?_,?_,fun n r z run sub subw add addw => ?_⟩
      · by_cases h : bytes w = Slice.val bald_env.isolated.HEADER <;> simp [core.convert.num.FromUsizeBool.from,h]
      · by_cases h : bytes w = Slice.val bald_env.isolated.HEADER <;> simp [core.convert.num.FromUsizeBool.from,h]
      · unfold header_position is_isolated_header
        simp only [core.slice.Slice.is_empty,Slice.length,e,List.length_cons,pick,view,same,sv,bind_ok,lift,Nat.add_one_ne_zero,decide_false,
          Bool.false_eq_true,ite_false,run,sub,subw,add,addw]
  obtain ⟨f,fv,le,start⟩ := first
  obtain ⟨n,run,nv⟩ := dispatch_exact words f le short
  have len : (Slice.len words).val = words.val.length := by simp
  obtain ⟨r,sub,subw,rv⟩ := Straight.minusSize (Slice.len words) f (by omega)
  have least : (core.cmp.impls.OrdUsize.min n r).val = min n.val r.val := core.cmp.impls.OrdUsize.min_val n r
  obtain ⟨z,add,addw,zv⟩ := Straight.plusSize f (core.cmp.impls.OrdUsize.min n r) (by
    rw [least]; have := (Slice.len words).hBounds; scalar_tac)
  refine ⟨z,start n r z run sub subw add addw,?_,by omega⟩
  rw [zv,least,nv,rv,len,fv]
  simp only [placed,List.length_map]

private theorem words_exact (expand : Bool) (args : List (List Std.U8)) (it : alloc.vec.into_iter.IntoIter std.ffi.os_str.OsString)
    (yields : (core.iter.traits.iterator.IteratorVecIntoIter std.ffi.os_str.OsString).Yields it args) (ts : List String)
    (each : List.Forall₂ (fun a t => token a expand = ok t) args ts) (v : alloc.vec.Vec String)
    (few : v.val.length + ts.length ≤ Std.Usize.max) :
    ∃ w, transport_words_loop it expand v = ok w ∧ w.val = v.val ++ ts := by
  induction yields generalizing ts v with
  | nil stop =>
    cases each
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    refine ⟨v,?_,by simp⟩
    unfold transport_words_loop
    rw [loop.eq_def]
    simp [transport_words_loop.body,stop]
  | @cons i j a args next _ ih =>
    cases each with | @cons _ t _ ts one more =>
    have next : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := next
    simp only [List.length_cons] at few
    obtain ⟨p,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec v t (by omega))
    obtain ⟨w,run,is⟩ := ih ts more p (by rw [pv]; simp; omega)
    refine ⟨w,?_,by rw [is,pv]; simp⟩
    have step : transport_words_loop.body expand i v = ok (cont (j,p)) := by
      simp only [transport_words_loop.body,next,uncurry,bind_ok,one,push]
    unfold transport_words_loop
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact run

/-- One word for each argument in order, and one header in the place where its reader looks. -/
theorem line_exact (args : alloc.vec.Vec std.ffi.os_str.OsString) (expand : Bool) (ts : List String)
    (each : List.Forall₂ (fun a t => token a expand = ok t) args.val ts) (few : args.val.length + 1 ≤ Std.Usize.max)
    (short : ∀ t ∈ ts, (bytes t).length ≤ Std.Usize.max) :
    ∃ v, transport_words args expand = ok v ∧
      v.val = ts.take (placed (ts.map bytes)) ++ [header] ++ ts.drop (placed (ts.map bytes)) := by
  have same_ : args.val.length = ts.length := each.length_eq
  obtain ⟨n,add,addw,-⟩ := Straight.plusSize (alloc.vec.Vec.len args) 1#usize (by simpa using few)
  obtain ⟨w,run,wv⟩ := words_exact expand args.val _ (core.iter.traits.iterator.Iterator.Yields.ofVec args) ts each
    (alloc.vec.Vec.with_capacity String n) (by simp [alloc.vec.Vec.with_capacity]; omega)
  have wv : w.val = ts := by simpa [alloc.vec.Vec.with_capacity] using wv
  have dv : (alloc.vec.Vec.deref w).val = ts := (Slice.from_val ..).trans wv
  obtain ⟨k,pos,kv,inside⟩ := position_exact (alloc.vec.Vec.deref w) (by rw [dv]; exact short)
  rw [dv] at kv inside
  have cut : ∃ a b : alloc.vec.Vec String, alloc.vec.Vec.split_off core.clone.CloneGlobal w k = ok (b,a) ∧ a.val = ts.take k.val ∧
      b.val = ts.drop k.val := by
    simp [alloc.vec.Vec.split_off,wv,inside]
  obtain ⟨a,b,cut,av,bv⟩ := cut
  have title : Str.Insts.AllocBorrowToOwnedString.to_owned HEADER = ok header := by unfold HEADER; exact owned _ _
  obtain ⟨c,push,cv⟩ := Straight.result (alloc.vec.Vec.push_spec a header (by rw [av]; simp; omega))
  have room : (c.val ++ b.val).length ≤ Std.Usize.max := by
    rw [cv,av,bv]; simp; omega
  refine ⟨alloc.vec.Vec.from (c.val ++ b.val) room,?_,by simp [cv,av,bv,kv]⟩
  unfold transport_words
  simp only [add,addw,lift,bind_ok]
  refine (Straight.pass (x := args) rfl _).trans ?_
  refine (Straight.pass run _).trans ?_
  simp only [pos,cut,bind_ok,uncurry,title,push]
  exact alloc.vec.Vec.extend_vec c b room

/-- An argument that is not UTF-8 gets one of the native words, and a response file its own. -/
theorem token_native (arg : List Std.U8) (expand : Bool) (few : arg.length ≤ Std.Usize.max)
    (raw : std.ffi.os_str.OsString.into_string arg = ok (.Err arg)) :
    token arg expand = if expand = true ∧ [64#u8] <+: arg then response.reference (.from arg few) else native_token (.from arg few) := by
  have view : (Slice.from arg few).val = arg := Slice.from_val ..
  have word : std.ffi.os_str.OsStr.as_encoded_bytes arg = ok (.from arg few) := dite_eq_left few
  simp only [token,raw,bind_ok,std.ffi.os_str.OsString.Insts.CoreOpsDerefDerefOsStr.deref,word,lift,starts]
  cases expand <;> simp [view]

/-- A response file with a native name opens the bytes after its `@`. If there is no such file, the whole word is left
as an ordinary native path. -/
theorem reference_exact (b : Slice Std.U8) (file : List Std.U8) (is : b.val = 64#u8 :: file) (few : 30 + 2 * b.val.length ≤ Std.Usize.max) :
    ∃ w, response.reference b = ok w ∧ ∀ s : Str, Slice.val s = bytes w → ∃ whole : Str, Slice.val whole = mark ++ digits b.val ∧
      if 0#u8 ∈ file then ∃ e, response.native_reference s = ok (.Err e) else
        ∃ v : alloc.vec.Vec Std.U8, v.val = file ∧ ∀ path, native_path v = ok (.Ok path) →
          response.native_reference s = ok (.Ok (some (path,whole))) := by
  have valid : (FILE : Str).utf8.IsValidUTF8 := by unfold FILE; exact literal_valid _ _
  have w1 : (Slice.val FILE).length = 28 := mark_length
  obtain ⟨t,run,tv⟩ := encode_exact FILE b valid (by omega)
  have start : alloc.string.String.Insts.CoreConvertFromShared0Str.from response.PREFIX = ok "@\x00" := by unfold response.PREFIX; exact owned _ _
  have size : (bytes t).length = 28 + 2 * b.val.length := by rw [tv,List.length_append,w1,count]
  obtain ⟨u,borrow_,uv,good⟩ := borrow t (by omega)
  obtain ⟨w,push,wv⟩ := append "@\x00" u good
  have pre : Slice.val response.PREFIX = [64#u8,0#u8] := by decide +kernel
  have pre' : bytes "@\x00" = [64#u8,0#u8] := by decide +kernel
  have forty : digits [64#u8] = [52#u8,48#u8] := by decide +kernel
  have forty' : Slice.val (toStr "40") = [52#u8,48#u8] := by decide +kernel
  refine ⟨w,by simp only [response.reference,start,run,borrow_,bind_ok]; exact push,fun s sv => ?_⟩
  have sv : Slice.val s = [64#u8,0#u8] ++ (mark ++ digits b.val) := by rw [sv,wv,pre',uv,tv]; rfl
  have parts : digits b.val = [52#u8,48#u8] ++ digits file := by rw [is,← forty]; simp [digits]
  have v1 : Slice.val (Str.dropBytes s 2) = mark ++ digits b.val := by simp [Str.dropBytes,sv]
  have v2 : Slice.val (Str.dropBytes (Str.dropBytes s 2) 28) = digits b.val := by
    simp only [Str.dropBytes,Slice.from_val] at v1 ⊢
    rw [v1,← mark_length,List.drop_left]
  have v3 : Slice.val (Str.dropBytes (Str.dropBytes (Str.dropBytes s 2) 28) 2) = digits file := by
    simp only [Str.dropBytes,Slice.from_val] at v2 ⊢
    rw [v2,parts]; rfl
  refine ⟨Str.dropBytes s 2,v1,?_⟩
  have read := payload_exact _ file v3
  have p1 : Slice.val response.PREFIX <+: Slice.val s := by rw [pre,sv]; exact List.prefix_append ..
  have p2 : Slice.val FILE <+: Slice.val (Str.dropBytes s 2) := by rw [v1]; exact List.prefix_append ..
  have p3 : Slice.val (toStr "40") <+: Slice.val (Str.dropBytes (Str.dropBytes s 2) 28) := by rw [v2,parts,forty']; exact List.prefix_append ..
  have strip1 : core.str.Str.strip_prefix core.str.pattern.PatternStr s response.PREFIX = ok (some (Str.dropBytes s 2)) := by
    rw [strip_str,ite_eq_left p1,pre]; rfl
  have strip2 : core.str.Str.strip_prefix core.str.pattern.PatternStr (Str.dropBytes s 2) FILE =
      ok (some (Str.dropBytes (Str.dropBytes s 2) 28)) := by rw [strip_str,ite_eq_left p2,w1]
  have strip3 : core.str.Str.strip_prefix core.str.pattern.PatternStr (Str.dropBytes (Str.dropBytes s 2) 28) (toStr "40") =
      ok (some (Str.dropBytes (Str.dropBytes (Str.dropBytes s 2) 28) 2)) := by rw [strip_str,ite_eq_left p3,forty']; rfl
  split
  · next nul =>
    rw [ite_eq_left nul] at read
    obtain ⟨e,read⟩ := read
    exact ⟨e,by simp [response.native_reference,strip1,strip2,strip3,core.option.Option.and_then,core.option.Option.ok_or,
      response.native_reference.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrOptionShared2Str.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,read,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame]⟩
  · next nul =>
    rw [ite_eq_right nul] at read
    obtain ⟨v,read,vv⟩ := read
    refine ⟨v,vv,fun path open_ => ?_⟩
    simp [response.native_reference,strip1,strip2,strip3,core.option.Option.and_then,core.option.Option.ok_or,
      response.native_reference.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrOptionShared2Str.call_once,
      core.result.Result.Insts.CoreOpsTry.branch,read,open_]

end NativeLine

open NativeLine
#print axioms token_native
#print axioms line_exact
#print axioms reference_exact
