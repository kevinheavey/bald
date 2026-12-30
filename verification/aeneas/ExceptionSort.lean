import PeImageMetadata
import ParLaws
import Straight
import StubBytes

/-! The exception directory (clanker-docs/pe-link-claim.md): `exceptions::write` leaves the rows of `.pdata` in order of address and changes nothing else. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_metadata
namespace ExceptionSort
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Where the function of a row starts. -/
def key (row : List Std.U8) : Nat := Stub.unsigned (row.take 4)

/-- `m` is `n` whole rows of `w` bytes in another order, with addresses that rise. -/
def Sorts (w : Nat) (old new : List Std.U8) : Prop :=
  ∃ rows out : List (List Std.U8), old = rows.flatten ∧ new = out.flatten ∧ (∀ r ∈ rows, r.length = w) ∧ out.Perm rows ∧
    out.Pairwise fun a b => key a ≤ key b

theorem key_reads {n : Std.Usize} (wide : 4 ≤ n.val) (row : Array Std.U8 n) :
    ∃ v : Std.U32, exceptions.sort_records.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU8NU32.call (N := n) () row = ok v ∧ v.val = key row.val := by
  have len : row.to_slice.val.length = n.val := by simp [Array.to_slice]
  have top : row.to_slice.val.length ≤ Std.Usize.max := row.to_slice.property
  obtain ⟨m,add,wadd,is⟩ := Straight.plusSize 0#usize 4#usize (by scalar_tac)
  obtain ⟨s,cut,part⟩ := Stub.middle row.to_slice 0#usize m (by omega) (by rw [is,len]; exact wide)
  have part : s.val = row.val.take 4 := by rw [part,is]; simp [Array.to_slice]
  obtain ⟨a,copy,same⟩ := Stub.array (n := 4#usize) s (by rw [part,List.length_take]; simp; omega)
  refine ⟨core.num.U32.from_le_bytes a,?_,by rw [Stub.word32,same,part]; rfl⟩
  unfold exceptions.sort_records.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU8NU32.call bald_binary_read.endian.ByteOrder.get_at.default
  simp only [U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,lift,add,wadd,bind_ok,core.slice.index.Slice.index,cut,
    core.convert.TryInto.Blanket.try_into,copy,bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false]
  rfl

theorem records_sorted (par : bald_par.Par) (n : Std.Usize) (wide : 4 ≤ n.val) (bytes : Slice Std.U8) (whole : n.val ∣ bytes.val.length) :
    ∃ out, exceptions.sort_records n par bytes = ok out ∧ out.val.length = bytes.val.length ∧ Sorts n.val bytes.val out.val := by
  obtain ⟨⟨⟨records,rest⟩,back⟩,run,count,none_,_,_,same,put⟩ := Straight.result (core.slice.Slice.as_chunks_mut.spec n bytes (by omega))
  dsimp only at *
  have empty : rest.val = [] := List.length_eq_zero_iff.mp (by rw [none_]; exact Nat.mod_eq_zero_of_dvd whole)
  have reads := fun row : Array Std.U8 n => key_reads wide row
  obtain ⟨out,sort,is⟩ := ParLaws.stable_ok (s := records) (ParLaws.order_nat (fun a : Array Std.U8 n => key a.val)
    (cmp := bald_par.sort.keyed core.cmp.OrdU32 (exceptions.sort_records.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU8NU32 n) ())
    fun a _ b _ => by
      obtain ⟨x,hx,ex⟩ := reads a
      obtain ⟨y,hy,ey⟩ := reads b
      change Std.bind (exceptions.sort_records.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU8NU32.call (N := n) () a) (fun x =>
        Std.bind (exceptions.sort_records.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU8NU32.call (N := n) () b) fun y => core.cmp.OrdU32.cmp x y) = _
      simp only [hx,hy,bind_ok,← ex,← ey])
  have perm : out.val.Perm records.val := by rw [is]; exact List.mergeSort_perm _ _
  have after := put out rest perm.length_eq rfl
  refine ⟨back (out,rest),?_,?_,records.val.map (·.val),out.val.map (·.val),?_,?_,?_,perm.map _,?_⟩
  · have sort' : bald_par.Par.sort_by_key core.cmp.OrdU32 (exceptions.sort_records.closure.Insts.CoreOpsFunctionFnTupleShared2ArrayU8NU32 n) par records () = ok out := sort
    unfold exceptions.sort_records
    simp only [run,bind_ok,core.slice.Slice.is_empty]
    simp only [empty,massert,uncurry_apply_pair,Slice.length,List.length_nil,decide_true,ite_true,bind_ok]
    exact Straight.pass sort' _
  · rw [after,← same,List.length_append,List.length_append,List.Perm.length_eq (perm.flatMap_right _)]
  · rw [← same,empty,List.append_nil,List.flatMap_def]
  · rw [after,empty,List.append_nil,List.flatMap_def]
  · intro r mem; obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem; exact a.property
  · rw [is,List.pairwise_map]
    refine (List.pairwise_mergeSort (le := fun a b : Array Std.U8 n => !decide (key b.val < key a.val)) ?_ ?_ _).imp ?_
    · intro a b c; simp; omega
    · intro a b; simp; omega
    · intro a b; simp

/-- `n` bytes from `a` on. -/
def part (l : List α) (a n : Nat) : List α := (l.drop a).take n

theorem table_sorted (par : bald_par.Par) (arm64 : Bool) (bytes : Slice Std.U8) (whole : (if arm64 then 8 else 12) ∣ bytes.val.length) :
    ∃ out, exceptions.sort par bytes arm64 = ok out ∧ out.val.length = bytes.val.length ∧ Sorts (if arm64 then 8 else 12) bytes.val out.val := by
  unfold exceptions.sort
  cases arm64
  · exact records_sorted par 12#usize (by simp) bytes whole
  · exact records_sorted par 8#usize (by simp) bytes whole

/-- The loop only writes chunks of its slice. -/
theorem fills (last : Slice Std.U8) (iter : core.slice.iter.ChunksExactMut Std.U8) (back : core.slice.iter.ChunksExactMut Std.U8 → core.slice.iter.ChunksExactMut Std.U8)
    (width : last.val.length = iter.width.val) (some_ : 0 < iter.width.val)
    (keeps : ∀ c, (back c).slice.val.length = c.slice.val.length) :
    ∃ r, exceptions.repeat_last_loop iter back last = ok r ∧ r.slice.val.length = iter.slice.val.length := by
  unfold exceptions.repeat_last_loop
  generalize left : iter.slice.val.length - iter.i = m
  induction m using Nat.strong_induction_on generalizing iter back with
  | _ m ih =>
    rw [loop]
    by_cases more : iter.i+iter.width.val ≤ iter.slice.length
    · have size : (core.slice.iter.chunkAt iter.slice iter.i iter.width).len = last.len := by
        apply UScalar.eq_of_val_eq
        simp only [Slice.len_val,Slice.length,core.slice.iter.chunkAt_val,List.length_take,List.length_drop]
        simp only [Slice.length] at more
        omega
      have step : exceptions.repeat_last_loop.body last iter back = ok (.cont ({iter with i := iter.i+iter.width.val},
          fun c => back {c with slice := c.slice.setSlice! iter.i last.val})) := by
        simp only [exceptions.repeat_last_loop.body,core.slice.iter.IteratorChunksExactMut.next,more,ite_true,bind_ok,uncurry_apply_pair,
          core.slice.Slice.copy_from_slice,size]
      simp only [step,bind_ok]
      exact ih _ (by simp only [Slice.length] at more; subst left; dsimp only; omega) {iter with i := iter.i+iter.width.val}
        (fun c => back {c with slice := c.slice.setSlice! iter.i last.val}) width some_ (fun c => by rw [keeps]; simp) rfl
    · have step : exceptions.repeat_last_loop.body last iter back = ok (.done (back iter)) := by
        simp only [exceptions.repeat_last_loop.body,core.slice.iter.IteratorChunksExactMut.next,more,ite_false,bind_ok,uncurry_apply_pair]
      simp only [step,bind_ok]
      exact ⟨_,rfl,keeps _⟩

private theorem refused (e : core.num.error.TryFromIntError) : ∃ f : exceptions.Fault, core.result.Result.map_err (T := Std.Usize)
    exceptions.repeat_last.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFault (.Err e) () = ok (.Err f) :=
  ⟨_,by simp only [core.result.Result.map_err]; exact bind_ok _ _⟩

/-- `?` passes an error on unchanged. -/
private theorem fails {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

/-- Only the bytes after the table change. -/
theorem repeats (file : Slice Std.U8) (base start : Std.Usize) (len : Std.U64) (w : Std.Usize) (some_ : 0 < w.val) (row : w.val ≤ start.val)
    (inside : base.val+start.val ≤ file.val.length) : ∃ r out, exceptions.repeat_last file base start len w = ok (r,out) ∧
      out.val.length = file.val.length ∧ ∀ p, p < base.val+start.val ∨ base.val+start.val+len.val ≤ p → out.val[p]? = file.val[p]? := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨r,go,fits,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec len)
  unfold exceptions.repeat_last
  simp only [go,bind_ok]
  cases r with
  | Err e =>
    obtain ⟨f,go⟩ := refused e
    exact ⟨.Err f,file,by simp only [go,core.result.Result.Insts.CoreOpsTry.branch,fails,bind_ok],rfl,fun _ _ => rfl⟩
  | Ok n =>
    have small : len.val ≤ Std.Usize.max := by
      by_contra far
      exact absurd (wide (by omega)) nofun
    obtain ⟨_,same,is⟩ := fits small
    cases same
    obtain ⟨m,add,wadd,mid⟩ := Straight.plusSize base start (by omega)
    obtain ⟨⟨⟨table,rest⟩,back⟩,cut,tl,rl,tv,rv,put⟩ := Straight.result (core.slice.Slice.split_at_mut.spec file m (by simp only [Slice.length]; scalar_tac))
    obtain ⟨k,minus,wminus,ks⟩ := Straight.minusSize m w (by omega)
    obtain ⟨last,tail,lv,ll⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨k⟩ table (by dsimp only at tl ⊢; scalar_tac))
    dsimp only at tl rl tv rv put lv ll
    have small : (core.cmp.impls.OrdUsize.min n rest.len).val = min len.val rest.val.length := by
      have : (core.cmp.impls.OrdUsize.min n rest.len).val = min n.val rest.len.val := by
        simp only [core.cmp.impls.OrdUsize.min]; split <;> scalar_tac
      rw [this,is]; simp
    obtain ⟨⟨some',back'⟩,cut',sv,sl,put'⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec
      ⟨core.cmp.impls.OrdUsize.min n rest.len⟩ rest (by simp only [Slice.length]; omega))
    dsimp only at sv sl put'
    obtain ⟨r,fill,rl'⟩ := fills last ⟨some',0,w⟩ (fun c => c) (by simp only [Slice.length] at *; omega) some_ fun _ => rfl
    dsimp only at rl'
    have len' : (back' r.slice).length = rest.length := by simp only [Slice.length]; rw [put']; simp
    obtain ⟨are,al⟩ := put table (back' r.slice) tl (by rw [len',rl])
    refine ⟨.Ok (),back (table,back' r.slice),?_,by simpa [Slice.length] using al,fun p out => ?_⟩
    · simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,add,wadd,cut,uncurry_apply_pair,minus,wminus,
        Slice.index_SliceIndexRangeFromUsizeSliceInst,tail,lift,Slice.index_mut_SliceIndexRangeToUsizeSliceInst,cut',
        core.slice.Slice.chunks_exact_mut,some_,ite_true,fill]
    · rw [are,put']
      simp only [Slice.length] at *
      have room : m.val ≤ file.val.length := by omega
      rcases out with low | high
      · rw [List.getElem?_append_left (by omega),tv,List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_append_right (by omega),tl]
        simp only [List.setSlice!,Nat.sub_zero,List.take_zero,List.nil_append,Nat.zero_add]
        have : min r.slice.val.length rest.val.length = min len.val rest.val.length := by omega
        rw [List.getElem?_append_right (by simp; omega),List.getElem?_drop,this]
        simp only [List.length_take]
        by_cases past : file.val.length ≤ p
        · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none past]
        · rw [rv,List.getElem?_drop]
          congr 1
          rw [rv,List.length_drop] at *
          omega

/-- The bytes of the table. -/
def used (t : exceptions.Table) : Nat := if t.reserve.2.val ≠ 0 then t.reserve.1.val else t.size.val

def width (t : exceptions.Table) : Nat := if t.arm64 then 8 else 12

/-- An image without rows has no directory. -/
def Empty (t : exceptions.Table) : Prop := t.rva.val = 0 ∨ used t < width t

/-- **What the function does to a file.** -/
structure Written (file : List Std.U8) (t : exceptions.Table) (mingw : Bool) (directory : Array Std.U64 2#usize) (file' : List Std.U8) : Prop where
  length : file'.length = file.length
  whole : width t ∣ used t
  none_ : Empty t → directory.val.map (·.val) = [0,0] ∧ file' = file
  some_ : ¬ Empty t → directory.val.map (·.val) = [t.rva.val,used t] ∧ t.file_off.val+used t ≤ file.length ∧
    Sorts (width t) (part file t.file_off.val (used t)) (part file' t.file_off.val (used t))
  /-- Bytes outside the table stay, except in the room that an incremental link leaves after it. -/
  others : ∀ p, p < t.file_off.val ∨ t.file_off.val+used t ≤ p ∧ (mingw = false ∨ t.file_off.val+used t+t.reserve.2.val ≤ p) → file'[p]? = file[p]?

private theorem refused1 (e : core.num.error.TryFromIntError) : ∃ f : exceptions.Fault, core.result.Result.map_err (T := Std.Usize)
    exceptions.write.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFault (.Err e) () = ok (.Err f) :=
  ⟨_,by simp only [core.result.Result.map_err]; exact bind_ok _ _⟩

private theorem refused2 (e : core.num.error.TryFromIntError) : ∃ f : exceptions.Fault, core.result.Result.map_err (T := Std.Usize)
    exceptions.write.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorFault (.Err e) () = ok (.Err f) :=
  ⟨_,by simp only [core.result.Result.map_err]; exact bind_ok _ _⟩

private theorem kept {E F O : Type} (inst : core.ops.function.FnOnce O E F) (m : Std.Usize) (o : O) :
    core.result.Result.map_err inst (.Ok m) o = ok (.Ok m) := by simp [core.result.Result.map_err]

private theorem converted (v : Std.U64) : (∃ e, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok (.Err e)) ∨
    ∃ n : Std.Usize, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok (.Ok n) ∧ n.val = v.val := by
  obtain ⟨r,go,fits,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec v)
  cases r with
  | Err e => exact .inl ⟨e,go⟩
  | Ok n =>
    refine .inr ⟨n,go,?_⟩
    obtain ⟨_,same,is⟩ := fits (by by_contra far; exact absurd (wide (by omega)) nofun)
    cases same; exact is

private theorem replaced {l r : List Std.U8} {a n : Nat} (len : r.length = n) (room : a+n ≤ l.length) :
    (l.setSlice! a r).length = l.length ∧ part (l.setSlice! a r) a n = r ∧ ∀ p, p < a ∨ a+n ≤ p → (l.setSlice! a r)[p]? = l[p]? := by
  have is : l.setSlice! a r = l.take a ++ (r ++ l.drop (a+n)) := by
    simp only [List.setSlice!]
    rw [show min r.length (l.length-a) = n by omega,List.take_of_length_le (l := r) (by omega),List.append_assoc]
  have first : (l.take a).length = a := by rw [List.length_take]; omega
  refine ⟨by simp,?_,fun p out => ?_⟩
  · rw [is,part,List.drop_append_of_le_length (by omega),List.drop_eq_nil_of_le (by omega),List.nil_append,← len,List.take_left']
    rfl
  · rw [is]
    rcases out with low | high
    · rw [List.getElem?_append_left (by omega),List.getElem?_take_of_lt low]
    · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_drop]
      congr 1; omega

/-- **`exceptions::write` sorts the rows and changes nothing else,** whatever the schedule of the sort. It always returns. -/
theorem write_sorts (par : bald_par.Par) (file : Slice Std.U8) (t : exceptions.Table) (mingw : Bool) (wide : t.i386 = false) :
    ∃ r out, exceptions.write par file t mingw none = ok (r,out) ∧ ∀ directory, r = .Ok directory → Written file.val t mingw directory out.val := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨w,hw,ws⟩ : ∃ w : Std.Usize, (if t.arm64 = true then ok 8#usize else ok 12#usize) = ok w ∧ w.val = width t := by
    unfold width; cases t.arm64 <;> exact ⟨_,rfl,rfl⟩
  have positive : 0 < w.val := by rw [ws]; unfold width; split <;> omega
  unfold exceptions.write
  rcases hr : t.reserve with ⟨at_,len⟩
  obtain ⟨n,hn,ns⟩ : ∃ n : Std.U64, (if (len != 0#u64) = true then ok at_ else ok t.size) = ok n ∧ n.val = used t := by
    unfold used
    rw [hr]
    by_cases h : len = 0#u64
    · exact ⟨t.size,by simp [h],by simp [h]⟩
    · exact ⟨at_,by simp [h],by simp [show ¬ len.val = 0 from fun z => h (UScalar.eq_of_val_eq z)]⟩
  simp only [uncurry_apply_pair,hw,hn,bind_ok,wide]
  rcases converted n with ⟨e,go⟩ | ⟨m,go,ms⟩
  · obtain ⟨f,no⟩ := refused1 e
    exact ⟨.Err f,file,by simp only [go,no,core.result.Result.Insts.CoreOpsTry.branch,fails,bind_ok],fun _ h => by cases h⟩
  simp only [go,kept,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,Bool.false_eq_true,ite_false,
    core.num.Usize.is_multiple_of,UScalar.is_multiple_of,beq_iff_eq]
  by_cases whole : m.val % w.val = 0
  swap
  · simp only [whole,ite_false,lift,bind_ok]; exact ⟨_,_,rfl,fun _ h => by cases h⟩
  have divides : width t ∣ used t := by rw [← ws,← ns,← ms]; exact Nat.dvd_of_mod_eq_zero whole
  have zero : (Array.repeat 2#usize 0#u64).val.map (·.val) = [0,0] := by simp [Array.repeat]
  have nothing : Empty t → ∀ d, core.result.Result.Ok (E := exceptions.Fault) (Array.repeat 2#usize 0#u64) = .Ok d → Written file.val t mingw d file.val :=
    fun empty d e => by cases e; exact ⟨rfl,divides,fun _ => ⟨zero,rfl⟩,fun no => absurd empty no,fun _ _ => rfl⟩
  simp only [whole,ite_true]
  by_cases rva : t.rva = 0#u64
  · simp only [rva,ite_true]; exact ⟨_,_,rfl,nothing (.inl (by rw [rva]; rfl))⟩
  simp only [rva,ite_false]
  by_cases few : m < w
  · simp only [few,ite_true]; exact ⟨_,_,rfl,nothing (.inr (by rw [← ns,← ms,← ws]; exact few))⟩
  simp only [few,ite_false]
  have full : ¬ Empty t := by
    rintro (h | h)
    · exact rva (UScalar.eq_of_val_eq h)
    · rw [← ns,← ms,← ws] at h; exact few h
  rcases converted t.file_off with ⟨e,go⟩ | ⟨b,go,bs⟩
  · obtain ⟨f,no⟩ := refused2 e
    exact ⟨.Err f,file,by simp only [go,no,fails,bind_ok],fun _ h => by cases h⟩
  simp only [go,kept,bind_ok,lift]
  have added := Usize.checked_add_bv_spec b m
  cases sum : Usize.checked_add b m with
  | none =>
    simp only [bind_ok]
    obtain ⟨q,div,_⟩ := UScalar.div_spec m (y := w) (by omega)
    exact ⟨_,_,by simp only [div,bind_ok]; rfl,fun _ h => by cases h⟩
  | some stop =>
  rw [sum] at added
  dsimp only at added ⊢
  have ends : stop.val = b.val+m.val := added.2.1
  by_cases inside : stop.val ≤ file.val.length
  swap
  · have no : ¬ (b ≤ stop ∧ stop ≤ file.length) := fun h => inside h.2
    simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,no,ite_false,bind_ok]
    obtain ⟨q,div,_⟩ := UScalar.div_spec m (y := w) (by omega)
    exact ⟨_,_,by simp only [div,bind_ok]; rfl,fun _ h => by cases h⟩
  have yes : b ≤ stop ∧ stop ≤ file.length := ⟨by rw [UScalar.le_equiv]; omega,inside⟩
  simp only [core.slice.Slice.get_mut,core.slice.index.SliceIndexRangeUsizeSlice.get_mut,yes,and_self,ite_true,bind_ok,uncurry_apply_pair]
  have uses : b.val = t.file_off.val ∧ m.val = used t := ⟨bs,ms.trans ns⟩
  obtain ⟨records,hrec⟩ : ∃ r : Slice Std.U8, r = .from (file.val.slice b stop) (by scalar_tac) := ⟨_,rfl⟩
  have rv : records.val = part file.val b.val m.val := by rw [hrec]; simp [List.slice,part,ends]
  have rl : records.val.length = m.val := by rw [rv,part,List.length_take,List.length_drop]; omega
  obtain ⟨out,sort,ol,sorts⟩ := table_sorted par t.arm64 records (by rw [rl,uses.2]; exact divides)
  rw [← hrec]
  have fits : out.length = stop.val-b.val := by simp only [Slice.length]; omega
  simp only [sort,bind_ok,fits,↓reduceDIte]
  obtain ⟨len1,part1,same1⟩ := replaced (l := file.val) (r := out.val) (a := b.val) (n := m.val) (by omega) (by omega)
  obtain ⟨file1,hf⟩ : ∃ f : Slice Std.U8, f = .from (file.val.setSlice! b.val out.val) (by simp) := ⟨_,rfl⟩
  have fv : file1.val = file.val.setSlice! b.val out.val := by rw [hf]; simp
  rw [← hf]
  have directory : (Array.make 2#usize [t.rva,n]).val.map (·.val) = [t.rva.val,used t] := by simp [ns]
  have done : ∀ d, core.result.Result.Ok (E := exceptions.Fault) (Array.make 2#usize [t.rva,n]) = .Ok d → ∀ file2 : Slice Std.U8, file2.val.length = file1.val.length →
      (∀ p, p < b.val+m.val ∨ b.val+m.val ≤ p ∧ (mingw = false ∨ b.val+m.val+len.val ≤ p) → file2.val[p]? = file1.val[p]?) → Written file.val t mingw d file2.val := by
    intro d e file2 l2 same2
    cases e
    refine ⟨by rw [l2,fv,len1],divides,fun no => absurd no full,fun _ => ⟨directory,by omega,?_⟩,fun p out_ => ?_⟩
    · have : part file2.val b.val m.val = out.val := by
        rw [← part1,← fv]
        apply List.ext_getElem?
        intro i
        simp only [part,List.getElem?_take,List.getElem?_drop]
        split
        · exact same2 _ (.inl (by omega))
        · rfl
      rw [← uses.1,← uses.2,this,← rv]
      exact sorts
    · rw [← uses.1,← uses.2,hr] at out_
      dsimp only at out_
      rw [same2 p (out_.imp_left fun h => by omega),fv,same1 p (out_.imp_right And.left)]
  cases mingw with
  | false => simp only [Bool.false_eq_true,ite_false]; exact ⟨_,_,rfl,fun d e => done d e file1 rfl fun _ _ => rfl⟩
  | true =>
    by_cases none_ : len = 0#u64
    · simp only [none_,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
      exact ⟨_,_,rfl,fun d e => done d e file1 rfl fun _ _ => rfl⟩
    · have some_ : (len != 0#u64) = true := by simpa using none_
      obtain ⟨r,file2,run,l2,same2⟩ := repeats file1 b m len w positive (by rw [UScalar.lt_equiv] at few; omega) (by rw [fv,len1]; omega)
      simp only [some_,ite_true,run,bind_ok,uncurry_apply_pair]
      cases r with
      | Ok =>
        simp only [bind_ok]
        exact ⟨_,_,rfl,fun d e => done d e file2 l2 fun p h => same2 p (h.imp_right fun h => h.2.resolve_left nofun)⟩
      | Err f => exact ⟨_,_,by simp only [fails,bind_ok]; rfl,fun _ h => by cases h⟩
#print axioms write_sorts
end ExceptionSort
