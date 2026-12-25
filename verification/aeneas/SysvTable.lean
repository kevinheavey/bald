import GnuTable
import DynSysvTable

/-! The `.hash` table of a full link. `write_sysv_table` fills the bytes of the section, which has to hold zeros before. A loader that starts at
the bucket of a hash finds the symbols with it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_meta
open PartialLoop (Gives)
open LeFields (word)
open GnuTable (put32 put32_set)
namespace SysvTable
set_option linter.unusedSimpArgs false

variable {T : Type} (inst : core.ops.function.Fn T Std.Usize (core.result.Result Std.U32 anyhow.Error)) (f : T)

private theorem next (a b : Std.U32) (h : a.val < b.val) :
    ∃ n : Std.U32, n.val = a.val + 1 ∧ core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨a,b⟩ = ok (some a,⟨n,b⟩) := by
  have max := UScalar.hmax b
  have small : a.val < Std.U32.max := by scalar_tac
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,core.iter.range.UScalarStep.forward_checked,h,small]

private theorem noNext (a b : Std.U32) (h : ¬ a.val < b.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepU32 ⟨a,b⟩ = ok (none,⟨a,b⟩) := by
  simp [core.iter.range.IteratorRange.next,core.iter.range.UScalarStep,core.cmp.impls.PartialOrdU32.lt,h]

private theorem to_size (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds ?_)
  scalar_tac

private theorem left_over (x y : Std.U32) (nz : y.val ≠ 0) : ∃ z, x % y = ok z ∧ z.val = x.val % y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (U32.rem_spec x (y := y) nz)
  exact ⟨z,run,by simpa using is⟩

abbrev get32 := bald_binary_read.endian.ByteOrder.get_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
  U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError

private theorem little : bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN false = .Little := by
  unfold bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN; rfl

/-- What the code reads is the number in the four bytes. -/
theorem get32_word (t : Slice Std.U8) (k : Std.Usize) (room : k.val+4 ≤ t.val.length) : ∃ v : Std.U32, get32 t k = ok v ∧ v.val = word t.val k.val := by
  have wide := t.property
  obtain ⟨e,add,wrap,ee⟩ := Straight.plusSize k 4#usize (by simp; omega)
  have ee : e.val = k.val+4 := by simpa using ee
  obtain ⟨r,cut,val⟩ := Stub.middle t k e (by omega) (by omega)
  obtain ⟨a,copy,same⟩ := Stub.array (n := 4#usize) r (by rw [val,ee]; simp; omega)
  refine ⟨core.num.U32.from_le_bytes a,?_,?_⟩
  · simp only [get32,bald_binary_read.endian.ByteOrder.get_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
      core.slice.index.Slice.index,core.convert.TryInto.Blanket.try_into,Array.Insts.CoreConvertTryFromShared0SliceTryFromSliceError,add,wrap,lift,cut,copy,
      bind_ok,bind_tc_ok]
    rw [little]; rfl
  · rw [Stub.word32,same,val,ee,show k.val+4-k.val = 4 by omega]; rfl

/-- The table after the symbols before `k`. -/
structure Done (buckets count : Std.U32) (hashes : List Std.U32) (k : Nat) (table : Slice Std.U8) : Prop where
  place : k = hashes.length+1
  known : ∀ (i : Std.Usize) h, 0 < i.val → hashes[i.val-1]? = some h → inst.call f i = ok (.Ok h)
  size : table.val.length = 8+4*buckets.val+4*count.val
  buckets_ : word table.val 0 = buckets.val
  count_ : word table.val 4 = count.val
  starts : ∀ b < buckets.val, word table.val (8+4*b) = latest buckets.val (hashes.map UScalar.val) b hashes.length
  rest : ∀ n < count.val, n = 0 ∨ k ≤ n → word table.val (8+4*buckets.val+4*n) = 0
  chained : ∀ n h, (hashes.map UScalar.val)[n]? = some h → word table.val (8+4*buckets.val+4*(n+1)) = latest buckets.val (hashes.map UScalar.val) (h % buckets.val) n

/-- A step of the loop fails, or it takes one more symbol. -/
theorem stepped {buckets count : Std.U32} {chains : Std.Usize} {hashes : List Std.U32} {k : Std.U32} {table : Slice Std.U8}
    (some_ : buckets.val ≠ 0) (chains_ : chains.val = 8+4*buckets.val) (was : Done inst f buckets count hashes k.val table) (more : k.val < count.val) :
    Gives (write_sysv_table_loop.body inst buckets f chains ⟨k,count⟩ table) fun r =>
      (∃ e t, r = done (core.result.Result.Err e,t)) ∨ ∃ (h : Std.U32) (k' : Std.U32) (t : Slice Std.U8),
        r = cont (⟨k',count⟩,t) ∧ Done inst f buckets count (hashes ++ [h]) k'.val t := by
  obtain ⟨k',k_,next⟩ := next k count more
  have wide := table.property
  have sized := was.size
  unfold write_sysv_table_loop.body
  simp only [next,bind_ok,uncurry,lift]
  refine Gives.step fun res called => ?_
  cases res with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
    refine Gives.step fun r back => Gives.ret (.inl ?_)
    obtain ⟨v,_,back⟩ := PartialLoop.bound back
    obtain rfl : core.result.Result.Err v = r := by simpa using back
    exact ⟨_,_,rfl⟩
  | Ok h =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  obtain ⟨b,a0,b_⟩ := left_over h buckets some_
  have inside_ : h.val % buckets.val < buckets.val := Nat.mod_lt _ (Nat.pos_of_ne_zero some_)
  obtain ⟨i4,a1,b1,v1⟩ := Straight.timesSize (UScalar.cast .Usize b) 4#usize (by rw [to_size,b_]; simp; omega)
  obtain ⟨at1,a2,b2,v2⟩ := Straight.plusSize 8#usize i4 (by rw [v1,to_size,b_]; simp; omega)
  have at1_ : at1.val = 8+4*(h.val % buckets.val) := by rw [v2,v1,to_size,b_]; simp; omega
  obtain ⟨i6,a3,b3,v3⟩ := Straight.timesSize (UScalar.cast .Usize k) 4#usize (by rw [to_size]; simp; omega)
  obtain ⟨at2,a4,b4,v4⟩ := Straight.plusSize chains i6 (by rw [v3,to_size]; simp; omega)
  have at2_ : at2.val = 8+4*buckets.val+4*k.val := by rw [v4,v3,to_size,chains_]; simp; omega
  obtain ⟨head,got,head_⟩ := get32_word table at1 (by omega)
  obtain ⟨t1,put1,are1⟩ := put32_set table at1 k (by omega)
  have l1 : t1.val.length = table.val.length := by rw [are1,LeFields.set_length]
  obtain ⟨t2,put2,are2⟩ := put32_set t1 at2 head (by omega)
  have l2 : t2.val.length = table.val.length := by rw [are2,LeFields.set_length,l1]
  simp only [a0,a1,b1,a2,b2,a3,b3,a4,b4,bind_ok]
  rw [show bald_binary_read.endian.ByteOrder.get_at.default _ _ table at1 = ok head from got]
  simp only [bind_ok]
  rw [show bald_binary_read.endian.ByteOrder.put_at.default _ _ _ table at1 k = ok t1 from put1]
  simp only [bind_ok]
  rw [show bald_binary_read.endian.ByteOrder.put_at.default _ _ _ t1 at2 head = ok t2 from put2]
  simp only [bind_ok]
  refine Gives.ret (Or.inr ⟨h,k',t2,rfl,?_⟩)
  have r1 : at1.val+4 ≤ table.val.length := by omega
  have r2 : at2.val+4 ≤ t1.val.length := by omega
  have other (n : Nat) (one : n+4 ≤ at1.val ∨ at1.val+4 ≤ n) (two : n+4 ≤ at2.val ∨ at2.val+4 ≤ n) : word t2.val n = word table.val n := by
    rw [are2,LeFields.word_other _ _ _ _ r2 two,are1,LeFields.word_other _ _ _ _ r1 one]
  have place := was.place
  have n_ : (hashes.map UScalar.val).length = hashes.length := List.length_map ..
  have more_ : (hashes ++ [h]).map UScalar.val = hashes.map UScalar.val ++ [h.val] := by simp
  have before (b n : Nat) (le : n ≤ hashes.length) := latest_more (buckets := buckets.val) (hashes := hashes.map UScalar.val) h.val (b := b) (n := n) (by omega)
  have own : (hashes.map UScalar.val ++ [h.val])[hashes.length]? = some h.val := by rw [← n_]; simp
  constructor
  · rw [k_,place]; simp
  · intro i g pos is
    by_cases old_ : i.val-1 < hashes.length
    · rw [List.getElem?_append_left old_] at is; exact was.known i g pos is
    · have lt := (List.getElem?_eq_some_iff.mp is).1
      simp only [List.length_append,List.length_singleton] at lt
      have e : i = UScalar.cast .Usize k := UScalar.eq_of_val_eq (by rw [to_size]; omega)
      have at_ : i.val-1 = hashes.length := by omega
      obtain rfl : h = g := by rw [at_] at is; simpa using is
      rw [e]; exact called
  · omega
  · rw [other 0 (by omega) (by omega)]; exact was.buckets_
  · rw [other 4 (by omega) (by omega)]; exact was.count_
  · intro b lt
    rw [more_,show (hashes ++ [h]).length = hashes.length+1 by simp]
    unfold latest inside
    rw [own,before b _ (Nat.le_refl _)]
    by_cases e : h.val % buckets.val = b
    · subst e
      rw [← at1_,are2,LeFields.word_other _ _ _ _ r2 (by omega),are1,LeFields.word_self _ _ _ r1,place]
      simp
    · rw [other _ (by omega) (by omega),was.starts b lt]
      simp [e]
  · intro n lt out
    rw [other _ (by omega) (by omega)]
    exact was.rest n lt (by omega)
  · rw [more_]
    intro n g is
    by_cases old_ : n < hashes.length
    · rw [List.getElem?_append_left (by omega)] at is
      rw [before _ _ (by omega),other _ (by omega) (by omega)]
      exact was.chained n g is
    · have lt := (List.getElem?_eq_some_iff.mp is).1
      simp only [List.length_append,List.length_singleton] at lt
      obtain rfl : n = hashes.length := by omega
      rw [own] at is
      obtain rfl : h.val = g := by simpa using is
      rw [before _ _ (Nat.le_refl _),show 8+4*buckets.val+4*(hashes.length+1) = at2.val by omega,are2,LeFields.word_self _ _ _ r2,head_,at1_]
      exact was.starts _ inside_

/-- If the function succeeds, the section holds a table for the hashes that it asked for. `Written` is what the loader needs. -/
theorem written (table : Slice Std.U8) (buckets count : Std.U32) (some_ : buckets.val ≠ 0) (one : 0 < count.val)
    (size : table.val.length = 8+4*buckets.val+4*count.val) (zero : ∀ x ∈ table.val, x = 0#u8) :
    Gives (write_sysv_table inst table buckets count f) fun r => ∀ u, r.1 = core.result.Result.Ok u →
      ∃ hashes : List Std.U32, hashes.length+1 = count.val ∧ (∀ (i : Std.Usize) h, 0 < i.val → hashes[i.val-1]? = some h → inst.call f i = ok (.Ok h)) ∧
        Written (word r.2.val) buckets.val (hashes.map UScalar.val) ∧ r.2.val.length = table.val.length := by
  have wide := table.property
  have none_ (l : List Std.U8) (z : ∀ x ∈ l, x = 0#u8) : Stub.unsigned l = 0 := by
    induction l with
    | nil => rfl
    | cons x xs ih =>
      rw [Stub.unsigned,ih fun y m => z y (List.mem_cons_of_mem _ m),z x (by simp)]; rfl
  have empty (n : Nat) : word table.val n = 0 := none_ _ fun x m => zero x (List.mem_of_mem_drop (List.mem_of_mem_take m))
  obtain ⟨t1,put1,are1⟩ := put32_set table 0#usize buckets (by simp; omega)
  have l1 : t1.val.length = table.val.length := by rw [are1,LeFields.set_length]
  obtain ⟨t2,put2,are2⟩ := put32_set t1 4#usize count (by simp; omega)
  have l2 : t2.val.length = table.val.length := by rw [are2,LeFields.set_length,l1]
  obtain ⟨i1,a1,b1,v1⟩ := Straight.timesSize (UScalar.cast .Usize buckets) 4#usize (by rw [to_size]; simp; omega)
  obtain ⟨chains,a2,b2,v2⟩ := Straight.plusSize 8#usize i1 (by rw [v1,to_size]; simp; omega)
  have chains_ : chains.val = 8+4*buckets.val := by rw [v2,v1,to_size]; simp; omega
  unfold write_sysv_table
  rw [show bald_binary_read.endian.ByteOrder.put_at.default _ _ _ table 0#usize buckets = ok t1 from put1]
  simp only [bind_ok]
  rw [show bald_binary_read.endian.ByteOrder.put_at.default _ _ _ t1 4#usize count = ok t2 from put2]
  simp only [bind_ok,lift,a1,b1,a2,b2]
  have r1 : (0#usize : Std.Usize).val+4 ≤ table.val.length := by simp; omega
  have r2 : (4#usize : Std.Usize).val+4 ≤ t1.val.length := by simp; omega
  have later (n : Nat) (le : 8 ≤ n) : word t2.val n = 0 := by
    rw [are2,LeFields.word_other _ _ _ _ r2 (by simp; omega),are1,LeFields.word_other _ _ _ _ r1 (by simp; omega)]; exact empty n
  have first : Done inst f buckets count [] 1 t2 := by
    refine ⟨rfl,by simp,by omega,?_,?_,fun b _ => later _ (by omega),fun n _ _ => later _ (by omega),by simp⟩
    · rw [are2,LeFields.word_other _ _ _ _ r2 (by simp),are1]; exact LeFields.word_self _ _ _ r1
    · rw [are2]; exact LeFields.word_self _ _ _ r2
  unfold write_sysv_table_loop
  refine Gives.loops (fun q => q.1.end = count ∧ q.1.start.val ≤ count.val ∧ ∃ hashes, Done inst f buckets count hashes q.1.start.val q.2) ?_
    ⟨rfl,by change 1 ≤ count.val; omega,[],first⟩
  rintro ⟨⟨k,e⟩,t⟩ ⟨rfl,le,hashes,was⟩
  dsimp only at le was ⊢
  by_cases more : k.val < e.val
  · refine Gives.imp (stepped inst f some_ chains_ was more) fun r step => ?_
    rcases step with ⟨e',t',rfl⟩ | ⟨h,k',t',rfl,now⟩
    · intro u bad; cases bad
    · refine ⟨rfl,?_,_,now⟩
      have a := now.place; have b := was.place
      simp only [List.length_append,List.length_singleton] at a
      dsimp only; omega
  · unfold write_sysv_table_loop.body
    simp only [noNext k e more,bind_ok,uncurry]
    refine Gives.ret fun u _ => ⟨hashes,by have := was.place; omega,was.known,?_,by rw [was.size,size]⟩
    have := was.place
    refine ⟨was.buckets_,by rw [was.count_]; simp; omega,fun b lt => by rw [List.length_map]; exact was.starts b lt,was.rest 0 one (.inl rfl),was.chained⟩

#print axioms written
end SysvTable
