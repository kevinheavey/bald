import PdbMsf
import Straight
import MsfImage

/-! Reading a PDB file: its directory gives the streams' sizes and pages, and from those the serial path gathers a stream's bytes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pdb_msf MsfImage
namespace MsfRead
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev Range := alloc.borrow.Cow (Slice Std.U8) (alloc.vec.Vec Std.U8)

/-- The bytes that a borrowed or owned range has. -/
def content : Range → List Std.U8
  | .Borrowed s => s.val
  | .Owned v => v.val

/-- A source of byte ranges, such as an open file, that gives those of `file`. -/
structure Backed {T : Type} (inst : bald_file_ranges.Ranges T) (f : T) (file : List Std.U8) : Prop where
  size : ∃ n, inst.size f = ok n ∧ n.val = file.length
  range : ∀ k n : Std.Usize, ∃ o, inst.range f k n = ok o ∧
    if k.val + n.val ≤ file.length then ∃ c, o = some c ∧ content c = (file.drop k.val).take n.val else o = none

/-- What the reader returns for a stream. -/
abbrev Found := Option (Std.Usize × alloc.vec.Vec Std.U32)
def seen (f : Found) : Option (Nat × List Std.U32) := f.map fun (n,v) => (n.val,v.val)

private theorem bytes_equal (l m : List Std.U8) : (l.map UScalar.val == m.map UScalar.val) = decide (l = m) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff

private theorem has_run (l : List Std.Usize) (x : Std.Usize) : List.anyM (core.cmp.PartialEqUsize.eq x) l = ok (decide (x ∈ l)) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    simp [List.anyM,ih]
    split <;> simp_all
    rfl

private theorem read_run (record : Slice Std.U8) (k : Std.Usize) :
    ∃ o, bald_binary_read.read_u32_le record k = ok o ∧
      if k.val + 4 ≤ record.val.length then ∃ v : Std.U32, o = some v ∧ v.val = word record.val k.val else o = none := by
  have spec := Std.Usize.checked_add_bv_spec k 4#usize
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have cap : record.val.length ≤ Std.Usize.max := record.property
  unfold bald_binary_read.read_u32_le bald_binary_read.slice bald_binary_read.range_end
  cases h : Std.Usize.checked_add k 4#usize with
  | none =>
    rw [h] at spec
    refine ⟨none,?_,by rw [ite_eq_right (by dsimp only at spec; omega)]⟩
    simp only [lift,bind_ok,bind_tc_ok,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some e =>
    rw [h] at spec
    have is : e.val = k.val + 4 := spec.2.1
    by_cases room : k.val + 4 ≤ record.val.length
    · have keep : e.val ≤ record.val.length := by omega
      obtain ⟨part,cut0,pv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨k,e⟩ record (by change k.val ≤ e.val; omega) (by change e.val ≤ record.val.length; omega))
      have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record {start := k, «end» := e} = ok part := cut0
      have len : part.val.length = 4 := by rw [pv]; simp [List.slice,is]; omega
      have value : (core.num.U32.from_le_bytes (.from part.val (by rw [len]; rfl))).val = word record.val k.val := by
        rw [Stub.word32]; simp [word,pv,List.slice,is]
      refine ⟨some (core.num.U32.from_le_bytes (.from part.val (by rw [len]; rfl))),?_,by rw [ite_eq_left room]; exact ⟨_,rfl,value⟩⟩
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
          bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,cut0,
          core.array.TryFromArrayCopySlice.try_from,Slice.length,len,core.result.Result.ok]
    · refine ⟨none,?_,by rw [ite_eq_right room]⟩
      have drop : ¬ e.val ≤ record.val.length := by omega
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,drop,core.option.FromResidual.from_residual]

private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

private theorem content_run (c : Range) : ∃ s, alloc.borrow.Cow.deref (Slice.Insts.AllocBorrowToOwnedVec core.clone.CloneU8) c = ok s ∧ s.val = content c := by
  cases c with
  | Borrowed s => exact ⟨s,rfl,rfl⟩
  | Owned v => exact ⟨v.deref,rfl,deref_val v⟩

private theorem word_run (s : Slice Std.U8) (k : Std.Usize) (room : k.val + 4 ≤ s.val.length) :
    ∃ v : Std.U32, bald_codeview_types.u32_at s k = ok (.Ok v) ∧ v.val = word s.val k.val := by
  obtain ⟨o,run,is⟩ := read_run s k
  rw [ite_eq_left room] at is
  obtain ⟨v,rfl,vv⟩ := is
  exact ⟨v,by simp only [bald_codeview_types.u32_at,run,bind_ok,core.option.Option.Insts.AnyhowContextTNever.with_context],vv⟩

private theorem cast_val (v : Std.U32) : (UScalar.cast .Usize v : Std.Usize).val = v.val := by
  have := v.bv.isLt
  change (v.bv.setWidth System.Platform.numBits).toNat = v.bv.toNat
  rw [BitVec.toNat_setWidth,Nat.mod_eq_of_lt]
  have : v.bv.toNat < 2^32 := this
  rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> omega

/-- Word `i` of the directory. -/
private theorem entry (d : alloc.vec.Vec Std.U8) (W : List Nat) (is : d.val = W.flatMap num) (i n : Nat) (h : W[i]? = some n) (small : n < 2^32)
    (k : Std.Usize) (kv : k.val = 4 * i) : ∃ v : Std.U32, bald_codeview_types.u32_at (alloc.vec.Vec.deref d) k = ok (.Ok v) ∧ v.val = n := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  obtain ⟨v,run,vv⟩ := word_run d.deref k (by rw [deref_val,is,flat_length]; omega)
  exact ⟨v,run,by rw [vv,deref_val,is,kv]; exact flat_word W i n h small⟩

private theorem word_inside (l : List Std.U8) (a n k : Nat) (room : k + 4 ≤ n) : word ((l.drop a).take n) k = word l (a + k) := by
  unfold LeFields.word
  rw [List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left (by omega)]

private theorem size_max : (2:Nat)^32 - 1 ≤ Std.Usize.max := by scalar_tac

private theorem saturating_val (x y : Std.Usize) : (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  have wide : x.val < 2^System.Platform.numBits := x.bv.isLt
  change (BitVec.ofNat System.Platform.numBits (max 0 (x.val - y.val))).toNat = _
  rw [BitVec.toNat_ofNat,Nat.max_eq_right (Nat.zero_le _),Nat.mod_eq_of_lt (by omega)]

/-- The pages of one stream. -/
private theorem pages_run (d : alloc.vec.Vec Std.U8) (W : List Nat) (is : d.val = W.flatMap num) (blocks : Std.Usize) (ps : List Std.U32) :
    ∀ (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (j : Nat) (rest : List Nat) (acc : alloc.vec.Vec Std.U32),
      iter.end.val - iter.start.val = ps.length → k.val = 4 * j → W.drop j = ps.map (·.val) ++ rest → (∀ p ∈ ps, p.val < blocks.val) →
      acc.val.length + ps.length ≤ Std.Usize.max →
      ∃ k' acc', msf.streams_loop0_loop0_loop0 iter blocks d k acc = ok (k',acc',none,true) ∧ k'.val = 4 * (j + ps.length) ∧ acc'.val = acc.val ++ ps := by
  induction ps with
  | nil =>
    intro iter k j rest acc size kv _ _ _
    obtain ⟨⟨_,_⟩,nx,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec iter (by simp at size; omega))
    refine ⟨k,acc,?_,by simpa using kv,by simp⟩
    unfold msf.streams_loop0_loop0_loop0
    rw [loop.eq_def]
    simp only [msf.streams_loop0_loop0_loop0.body,nx,lift,uncurry,bind_ok,bind_tc_ok]
  | cons p ps ih =>
    intro iter k j rest acc size kv here inside fits
    simp only [List.length_cons] at size fits
    obtain ⟨⟨_,i,last⟩,nx,rfl,iv,lastv⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec iter (by omega))
    simp only at iv lastv
    have at_ : W[j]? = some p.val := by
      have := congrArg List.head? here
      rwa [List.head?_drop] at this
    obtain ⟨v,read,vv⟩ := entry d W is j p.val at_ p.bv.isLt k kv
    obtain rfl := UScalar.eq_of_val_eq vv
    obtain ⟨acc1,push,pv⟩ := Straight.result (alloc.vec.Vec.push_spec acc v (by omega))
    have low : (UScalar.cast .Usize v : Std.Usize) < blocks := by
      change (UScalar.cast .Usize v : Std.Usize).val < blocks.val
      rw [cast_val]; exact inside v List.mem_cons_self
    have bound := d.property
    have dl : d.val.length = 4 * W.length := by rw [is,flat_length]
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨k1,add,wrap,k1v⟩ := Straight.plusSize k 4#usize (by change k.val + 4 ≤ _; have : d.val.length ≤ Std.Usize.max := bound; omega)
    have k1v : k1.val = k.val + 4 := k1v
    have next : W.drop (j+1) = ps.map (·.val) ++ rest := by
      have := congrArg List.tail here
      rwa [List.tail_drop] at this
    obtain ⟨k',acc',go,kv',av⟩ := ih ⟨i,last⟩ k1 (j+1) rest acc1 (by simp only; rw [lastv,iv]; omega) (by omega) next (fun q m => inside q (List.mem_cons_of_mem _ m))
      (by rw [pv]; simp only [List.length_append,List.length_singleton]; omega)
    refine ⟨k',acc',?_,by rw [kv',List.length_cons]; omega,by rw [av,pv,List.append_assoc]; rfl⟩
    have step : msf.streams_loop0_loop0_loop0.body blocks d iter k acc = ok (cont (⟨i,last⟩,k1,acc1)) := by
      simp only [msf.streams_loop0_loop0_loop0.body,nx,read,lift,uncurry,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,
        anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,low,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,push,add,wrap]
    unfold msf.streams_loop0_loop0_loop0 at go ⊢
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact go

private theorem ceil (x y : Std.Usize) (h : y.val ≠ 0) : ∃ z, core.num.Usize.div_ceil x y = ok z ∧ z.val = up x.val y.val := by
  obtain ⟨z,run,is⟩ := Straight.result (UScalar.div_ceil.spec x y h)
  exact ⟨z,run,by rw [is,Nat.ceilDiv_eq_add_pred_div]; rfl⟩

/-- The streams one after another, whose page lists follow each other in the directory. -/
private theorem streams_run (d : alloc.vec.Vec Std.U8) (W : List Nat) (is : d.val = W.flatMap num) (size blocks : Std.Usize) (pos : size.val ≠ 0)
    (ss : List (List Std.U8)) : ∀ (pp : List (List Std.U32)) (iter : core.ops.range.Range Std.Usize) (k : Std.Usize) (j : Nat) (acc : alloc.vec.Vec Found) (free : Std.Usize),
      List.Forall₂ (fun data ps => ps.length = up data.length size.val ∧ ∀ p ∈ ps, p.val < blocks.val) ss pp →
      iter.end.val - iter.start.val = ss.length → (∀ s ∈ ss, s.length < 2^32 - 1) →
      (∀ i s, ss[i]? = some s → W[1 + iter.start.val + i]? = some s.length) → k.val = 4 * j → j ≤ W.length → W.drop j = pp.flatten.map (·.val) →
      acc.val.length + ss.length ≤ Std.Usize.max → pp.flatten.length ≤ free.val →
      ∃ acc', msf.streams_loop0_loop0 iter size blocks d k acc free = ok (acc',none,0#u32) ∧
        acc'.val.map seen = acc.val.map seen ++ (ss.zip pp).map fun (s,ps) => some (s.length,ps) := by
  have dl : d.val.length = 4 * W.length := by rw [is,flat_length]
  have bound : d.val.length ≤ Std.Usize.max := d.property
  have dlen : (alloc.vec.Vec.len d).val = d.val.length := by simp
  induction ss with
  | nil =>
    intro pp iter k j acc free each size _ _ kv le here _ _
    obtain rfl := List.forall₂_nil_left_iff.mp each
    obtain ⟨⟨_,_⟩,nx,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec iter (by simp at size; omega))
    have over : W.length ≤ j := List.drop_eq_nil_iff.mp here
    have stop : k = alloc.vec.Vec.len d := UScalar.eq_of_val_eq (by omega)
    refine ⟨acc,?_,by simp⟩
    unfold msf.streams_loop0_loop0
    rw [loop.eq_def]
    simp only [msf.streams_loop0_loop0.body,nx,lift,uncurry,bind_ok,bind_tc_ok,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,
      Bool.Insts.Anyhow__privateNotBool.not,stop,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]
  | cons s ss ih =>
    intro pp iter k j acc free each total small sizes kv le here fits claimed
    obtain ⟨ps,pp',⟨count,inside⟩,each',rfl⟩ := List.forall₂_cons_left_iff.mp each
    simp only [List.length_cons] at total fits
    have sl : s.length < 2^32 - 1 := small s List.mem_cons_self
    obtain ⟨⟨_,i,last⟩,nx,rfl,iv,lastv⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec iter (by omega))
    simp only at iv lastv
    have first := sizes 0 s rfl
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp first
    obtain ⟨m,mul,wmul,mv⟩ := Straight.timesSize iter.start 4#usize (by change iter.start.val * 4 ≤ _; omega)
    have mv : m.val = iter.start.val * 4 := mv
    obtain ⟨k0,add,wadd,k0v⟩ := Straight.plusSize 4#usize m (by change 4 + m.val ≤ _; omega)
    have k0v : k0.val = 4 + m.val := k0v
    obtain ⟨v,read,vv⟩ := entry d W is _ s.length first (by omega) k0 (by omega)
    have most : v ≠ core.num.U32.MAX := by
      intro e
      have : v.val = 2^32 - 1 := by rw [e]; simp [core.num.U32.MAX,U32.rMax]
      omega
    have cv := cast_val v
    obtain ⟨n,div,nv⟩ := ceil (UScalar.cast .Usize v) size pos
    have nps : n.val = ps.length := by rw [nv,cv,vv,count]
    rw [List.flatten_cons,List.length_append] at claimed
    have wl : W.length - j = ps.length + pp'.flatten.length := by
      have := congrArg List.length here
      rwa [List.length_drop,List.length_map,List.flatten_cons,List.length_append] at this
    have satv : (core.num.Usize.saturating_sub (alloc.vec.Vec.len d) k).val = 4 * (W.length - j) := by
      rw [saturating_val,dlen,dl,kv]; omega
    obtain ⟨q,quot,qv⟩ := UScalar.div_spec (core.num.Usize.saturating_sub (alloc.vec.Vec.len d) k) (y := 4#usize) (by decide)
    have qv : q.val = (core.num.Usize.saturating_sub (alloc.vec.Vec.len d) k).val / 4 := qv
    have enough : n ≤ q := by change n.val ≤ q.val; rw [qv,satv,nps]; omega
    obtain ⟨free',claim,left⟩ : ∃ z : Std.Usize, Std.Usize.checked_sub free n = some z ∧ z.val = free.val - n.val := by
      have spec := Std.Usize.checked_sub_bv_spec free n
      cases h : Std.Usize.checked_sub free n with
      | none => rw [h] at spec; dsimp only at spec; omega
      | some z => rw [h] at spec; exact ⟨z,rfl,by have := spec.2.1; omega⟩
    obtain ⟨k',pages,go,kv',pv⟩ := pages_run d W is blocks ps ⟨0#usize,n⟩ k j (pp'.flatten.map (·.val)) (alloc.vec.Vec.with_capacity Std.U32 n)
      (by simp [nps]) kv (by rw [here]; simp) inside (by change 0 + _ ≤ _; omega)
    have pv : pages.val = ps := pv
    obtain ⟨acc1,push,av⟩ := Straight.result (alloc.vec.Vec.push_spec acc (some (UScalar.cast .Usize v,pages)) (by omega))
    have step : msf.streams_loop0_loop0.body size blocks d iter k acc free = ok (cont (⟨i,last⟩,k',acc1,free')) := by
      simp only [msf.streams_loop0_loop0.body,nx,mul,wmul,add,wadd,read,lift,uncurry,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,most,ite_false,div,quot,
        anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,enough,decide_true,Bool.not_true,Bool.false_eq_true,claim,
        core.option.Option.Insts.AnyhowContextTNever.context,go,ite_true,push]
    obtain ⟨acc',go',are⟩ := ih pp' ⟨i,last⟩ k' (j + ps.length) acc1 free' each' (by simp only; rw [lastv,iv]; omega) (fun t m => small t (List.mem_cons_of_mem _ m))
      (fun x t h => by simp only; rw [iv,show 1 + (iter.start.val + 1) + x = 1 + iter.start.val + (x+1) by omega]; exact sizes (x+1) t h) kv' (by omega)
      (by rw [← List.drop_drop,here,List.flatten_cons,List.map_append,List.drop_append_of_le_length (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append])
      (by rw [av]; simp only [List.length_append,List.length_singleton]; omega) (by omega)
    refine ⟨acc',?_,?_⟩
    · unfold msf.streams_loop0_loop0 at go' ⊢
      rw [loop.eq_def]
      simp only [step,bind_ok]
      exact go'
    · rw [are,av]
      simp [seen,cv,vv,pv]

/-- What the reader returns when it accepts the file. -/
abbrev Answer := core.result.Result (Std.Usize × alloc.vec.Vec Found) Unit

private theorem finish_run {T : Type} (inst : bald_file_ranges.Ranges T) (f : T) (file : List Std.U8) (size blocks total : Std.Usize) (map : Range)
    {streams : List (List Std.U8)} {pages : List (List Std.U32)} {listed : List Std.U32} (im : Image file size.val blocks.val streams pages listed)
    (iter : core.ops.range.Range Std.Usize) (over : iter.end.val ≤ iter.start.val) (d : alloc.vec.Vec Std.U8) (is : d.val = (words streams pages).flatMap num) :
    ∃ l : alloc.vec.Vec Found, msf.streams_loop0.body inst f size blocks total map iter d = ok (done (.Ok (size,l))) ∧
      l.val.map seen = (streams.zip pages).map fun (s,ps) => some (s.length,ps) := by
  obtain ⟨⟨_,_⟩,nx,rfl,rfl⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_none_spec iter over)
  have wl : (words streams pages).length = 1 + streams.length + pages.flatten.length := by
    simp only [words,List.length_cons,List.length_append,List.length_map]; omega
  have small := im.small
  have dl : d.val.length = 4 * (words streams pages).length := by rw [is,flat_length]
  have bound : d.val.length ≤ Std.Usize.max := d.property
  have dlen : (alloc.vec.Vec.len d).val = d.val.length := by simp
  obtain ⟨v,read,vv⟩ := entry d _ is 0 streams.length rfl (by omega) 0#usize rfl
  have cv := cast_val v
  have satv : (core.num.Usize.saturating_sub (alloc.vec.Vec.len d) 4#usize).val = d.val.length - 4 := by rw [saturating_val,dlen]; rfl
  obtain ⟨q,quot,qv⟩ := UScalar.div_spec (core.num.Usize.saturating_sub (alloc.vec.Vec.len d) 4#usize) (y := 4#usize) (by decide)
  have qv : q.val = (core.num.Usize.saturating_sub (alloc.vec.Vec.len d) 4#usize).val / 4 := qv
  have enough : (UScalar.cast .Usize v : Std.Usize) ≤ q := by change (UScalar.cast .Usize v : Std.Usize).val ≤ q.val; rw [qv,satv,cv,vv]; omega
  obtain ⟨m,mul,wmul,mv⟩ := Straight.timesSize (UScalar.cast .Usize v) 4#usize (by change (UScalar.cast .Usize v : Std.Usize).val * 4 ≤ _; omega)
  have mv : m.val = (UScalar.cast .Usize v : Std.Usize).val * 4 := mv
  obtain ⟨k,add,wadd,kv⟩ := Straight.plusSize 4#usize m (by change 4 + m.val ≤ _; omega)
  have kv : k.val = 4 + m.val := kv
  have pos : size.val ≠ 0 := by have := im.sized; intro e; rw [e] at this; simp at this
  obtain ⟨l,go,are⟩ := streams_run d _ is size blocks pos streams pages ⟨0#usize,UScalar.cast .Usize v⟩ k (1 + streams.length) (alloc.vec.Vec.with_capacity Found (UScalar.cast .Usize v)) blocks
    (im.each.imp fun _ _ h => ⟨h.1.count,h.2⟩) (by simp only; rw [cv,vv]; rfl) im.lengths
    (fun i s h => by
      change (words streams pages)[1 + 0 + i]? = _
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
      rw [show 1 + 0 + i = i + 1 by omega,words,List.getElem?_cons_succ,List.getElem?_append_left (by simpa using lt),List.getElem?_map,h]; rfl)
    (by omega) (by omega)
    (by rw [show 1 + streams.length = streams.length + 1 by omega,words,List.drop_succ_cons,List.drop_append_of_le_length (by simp),List.drop_eq_nil_of_le (by simp),List.nil_append])
    (by change 0 + _ ≤ _; omega) im.claimed
  refine ⟨l,?_,by rw [are]; rfl⟩
  simp only [msf.streams_loop0.body,nx,read,lift,uncurry,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,quot,
    anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,enough,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,mul,wmul,add,wadd,go]
  rfl

/-- The pages of the directory, and then what it says. -/
private theorem directory_run {T : Type} (inst : bald_file_ranges.Ranges T) (f : T) (file : List Std.U8) (backed : Backed inst f file) (size blocks total : Std.Usize) (map : Range)
    {streams : List (List Std.U8)} {pages : List (List Std.U32)} {listed : List Std.U32} (im : Image file size.val blocks.val streams pages listed)
    (fits : file.length ≤ Std.Usize.max) (tv : total.val = 4 * (words streams pages).length) (mapped : content map = (file.drop (3 * size.val)).take (4 * listed.length)) (n : Nat) :
    ∀ (iter : core.ops.range.Range Std.Usize) (d : alloc.vec.Vec Std.U8), iter.end.val = listed.length → iter.start.val + n = listed.length →
      d.val = ((words streams pages).flatMap num).take (iter.start.val * size.val) →
      ∃ l : alloc.vec.Vec Found, msf.streams_loop0 inst iter f size blocks total map d = ok (.Ok (size,l)) ∧
        l.val.map seen = (streams.zip pages).map fun (s,ps) => some (s.length,ps) := by
  have pos : 0 < size.val := by have := im.sized; rcases Nat.eq_zero_or_pos size.val with e | e; (rw [e] at this; simp at this); exact e
  have whole := im.whole
  have few := im.few
  have small := im.small
  have big : size.val ≤ 32768 := by have := im.sized; simp at this; omega
  have count := im.directory.count
  rw [flat_length] at count
  have enough : 4 * (words streams pages).length ≤ listed.length * size.val := by
    rw [count]; have := Nat.lt_div_mul_add (a := 4 * (words streams pages).length + size.val - 1) pos; unfold up; omega
  induction n with
  | zero =>
    intro iter d e1 e2 dv
    obtain ⟨l,run,are⟩ := finish_run inst f file size blocks total map im iter (by omega) d (by rw [dv,List.take_of_length_le]; rw [flat_length,show iter.start.val = listed.length by omega]; exact enough)
    refine ⟨l,?_,are⟩
    unfold msf.streams_loop0
    rw [loop.eq_def]
    simp only [run,bind_ok]
  | succ n ih =>
    intro iter d e1 e2 dv
    obtain ⟨⟨_,i,last⟩,nx,rfl,iv,lastv⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_some_spec iter (by omega))
    simp only at iv lastv
    have lt : iter.start.val < listed.length := by omega
    obtain ⟨ms,deref,msv⟩ := content_run map
    have tail3 : 3 * size.val + size.val ≤ file.length := by
      rw [whole,show 3 * size.val + size.val = 4 * size.val by omega]; exact Nat.mul_le_mul_right _ (by omega)
    have room := im.room
    have msl : ms.val.length = 4 * listed.length := by rw [msv,mapped,List.length_take,List.length_drop]; omega
    have msb : ms.val.length ≤ Std.Usize.max := ms.property
    obtain ⟨m,mul,wmul,mv⟩ := Straight.timesSize iter.start 4#usize (by change iter.start.val * 4 ≤ _; omega)
    have mv : m.val = iter.start.val * 4 := mv
    obtain ⟨p,read,pv⟩ := word_run ms m (by omega)
    have at_ : listed[iter.start.val]? = some listed[iter.start.val] := List.getElem?_eq_getElem lt
    have same : p = listed[iter.start.val] := UScalar.eq_of_val_eq (by
      rw [pv,msv,mapped,word_inside _ _ _ _ (by omega),mv,Nat.mul_comm iter.start.val]; exact im.map _ _ at_)
    rw [← same] at at_
    have inside : p.val < blocks.val := im.listedIn p (by rw [same]; exact List.getElem_mem lt)
    have cv := cast_val p
    have low : (UScalar.cast .Usize p : Std.Usize) < blocks := by change (UScalar.cast .Usize p : Std.Usize).val < _; omega
    have before : iter.start.val * size.val < 4 * (words streams pages).length := by
      have a : iter.start.val + 1 ≤ up (4 * (words streams pages).length) size.val := by omega
      have b := Nat.mul_le_mul_right size.val a
      have c : up (4 * (words streams pages).length) size.val * size.val ≤ 4 * (words streams pages).length + size.val - 1 := Nat.div_mul_le_self _ _
      rw [Nat.add_mul] at b; omega
    have dlen : (alloc.vec.Vec.len d).val = iter.start.val * size.val := by
      have : (alloc.vec.Vec.len d).val = d.val.length := by simp
      rw [this,dv,List.length_take,flat_length]; omega
    obtain ⟨rest,sub,wsub,rv⟩ := Straight.minusSize total (alloc.vec.Vec.len d) (by omega)
    have minv : (core.cmp.impls.OrdUsize.min rest size).val = min rest.val size.val := by simp
    have pageRoom : p.val * size.val + size.val ≤ file.length := by rw [whole,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ inside
    obtain ⟨k,mul2,wmul2,kv⟩ := Straight.timesSize (UScalar.cast .Usize p) size (by rw [cv]; omega)
    rw [cv] at kv
    obtain ⟨o,range,isr⟩ := backed.range k (core.cmp.impls.OrdUsize.min rest size)
    rw [ite_eq_left (by rw [kv,minv]; omega)] at isr
    obtain ⟨c,rfl,cs⟩ := isr
    obtain ⟨s,deref2,sv⟩ := content_run c
    have chunk := im.directory.page pos whole iter.start.val p at_ inside
    rw [flat_length] at chunk
    have sv : s.val = (((words streams pages).flatMap num).drop (iter.start.val * size.val)).take size.val := by
      rw [sv,cs,kv,minv,rv,tv,dlen]; exact chunk
    have joined : d.val ++ s.val = ((words streams pages).flatMap num).take ((iter.start.val + 1) * size.val) := by
      rw [dv,sv,Nat.add_mul,Nat.one_mul,List.take_add]
    obtain ⟨d',ext,dv'⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 d s (fun _ _ => rfl) (by
      have := congrArg List.length joined
      rw [List.length_append,List.length_take,flat_length] at this
      change d.val.length + s.val.length ≤ _
      have := size_max
      omega))
    have step : msf.streams_loop0.body inst f size blocks total map iter d = ok (cont (⟨i,last⟩,d')) := by
      simp only [msf.streams_loop0.body,nx,deref,mul,wmul,read,lift,uncurry,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,
        anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,low,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,
        sub,wsub,mul2,wmul2,range,core.option.Option.Insts.AnyhowContextTNever.context,deref2,ext]
    obtain ⟨l,go,are⟩ := ih ⟨i,last⟩ d' (by simp only; rw [lastv]; exact e1) (by simp only; omega) (by simp only; rw [iv,← joined]; exact dv')
    refine ⟨l,?_,are⟩
    unfold msf.streams_loop0 at go ⊢
    rw [loop.eq_def]
    simp only [step,bind_ok]
    exact go

private theorem marked_run (s : Slice Std.U8) (h : (s.val.take 32) = (Array.to_slice bald_pdb_msf_write.write.SIGNATURE).val) (long : 32 ≤ s.val.length) :
    ∃ o, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s {«end» := 32#usize} = ok o ∧
      core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) o
        (some (Array.to_slice bald_pdb_msf_write.write.SIGNATURE)) = ok true := by
  have le : (32#usize : Std.Usize) ≤ s.length := long
  refine ⟨_,by simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,le,ite_true]; rfl,?_⟩
  simp only [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqShared.eq,core.slice.cmp.PartialEqSlice.eq_u8,bytes_equal]
  congr 1
  apply decide_eq_true
  rw [← h]
  simp [List.slice]

/-- The reader of the directory accepts every file with the writer's layout and gets the size and the pages of each stream. This is so for any
source of the file's bytes. -/
theorem streams_exact {T : Type} (inst : bald_file_ranges.Ranges T) (f : T) (file : List Std.U8) (backed : Backed inst f file) (size blocks : Nat)
    {streams : List (List Std.U8)} {pages : List (List Std.U32)} {listed : List Std.U32} (im : Image file size blocks streams pages listed) :
    ∃ (n : Std.Usize) (l : alloc.vec.Vec Found), msf.streams inst f = ok (.Ok (n,l)) ∧ n.val = size ∧
      l.val.map seen = (streams.zip pages).map fun (s,ps) => some (s.length,ps) := by
  obtain ⟨total,sizeRun,tv⟩ := backed.size
  have fits : file.length ≤ Std.Usize.max := by rw [← tv]; scalar_tac
  have pos : 512 ≤ size ∧ size ≤ 32768 := by have := im.sized; simp at this; omega
  have whole := im.whole
  have few := im.few
  have small := im.small
  have long : 4 * size ≤ file.length := by rw [whole]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨o,range,is⟩ := backed.range 0#usize 56#usize
  rw [ite_eq_left (by change 0 + 56 ≤ _; omega)] at is
  obtain ⟨c,rfl,cv⟩ := is
  have cv : content c = file.take 56 := cv
  obtain ⟨s,deref,sv⟩ := content_run c
  have sv := sv.trans cv
  have sl : s.val.length = 56 := by rw [sv,List.length_take]; omega
  have read : ∀ (k : Std.Usize) (n : Nat), k.val + 4 ≤ 56 → word file k.val = n → ∃ v : Std.U32, bald_codeview_types.u32_at s k = ok (.Ok v) ∧ v.val = n := by
    intro k n room e
    obtain ⟨v,run,vv⟩ := word_run s k (by omega)
    refine ⟨v,run,?_⟩
    have := word_inside file 0 56 k.val room
    rw [List.drop_zero,Nat.zero_add] at this
    rw [vv,sv,this,e]
  obtain ⟨o32,get,eq⟩ := marked_run s (by
    rw [sv,List.take_take,show min 32 56 = 32 from rfl,im.mark]; simp [bald_pdb_msf_write.write.SIGNATURE,Array.to_slice,Array.make]) (by omega)
  obtain ⟨v1,r1,e1⟩ := read 32#usize size (by decide) im.sizeWord
  obtain ⟨v2,r2,e2⟩ := read 40#usize blocks (by decide) im.blocksWord
  obtain ⟨v3,r3,e3⟩ := read 44#usize _ (by decide) im.directoryWord
  obtain ⟨v4,r4,e4⟩ := read 52#usize 3 (by decide) im.mapWord
  have c1 := (cast_val v1).trans e1
  have c2 := (cast_val v2).trans e2
  have c3 := (cast_val v3).trans e3
  have c4 := (cast_val v4).trans e4
  have known : core.slice.Slice.contains core.cmp.PartialEqUsize (Array.to_slice bald_pdb_msf_write.write.BLOCK_SIZES) (UScalar.cast .Usize v1) = ok true := by
    unfold core.slice.Slice.contains
    refine (has_run _ _).trans (congrArg ok (decide_eq_true ?_))
    have all := im.sized
    rw [← c1] at all
    have e : (Array.to_slice bald_pdb_msf_write.write.BLOCK_SIZES).val.map (·.val) = [512,1024,2048,4096,8192,16384,32768] := by
      simp [bald_pdb_msf_write.write.BLOCK_SIZES,Array.to_slice,Array.make]
    rw [← e] at all
    obtain ⟨x,m,xv⟩ := List.mem_map.mp all
    rwa [UScalar.eq_of_val_eq xv] at m
  have product : Std.Usize.checked_mul (UScalar.cast .Usize v2) (UScalar.cast .Usize v1) = some total := by
    have spec := Std.Usize.checked_mul_bv_spec (UScalar.cast .Usize v2) (UScalar.cast .Usize v1)
    cases h : Std.Usize.checked_mul (UScalar.cast .Usize v2) (UScalar.cast .Usize v1) with
    | none => rw [h] at spec; dsimp only at spec; rw [c1,c2,← whole] at spec; omega
    | some z => rw [h] at spec; exact congrArg some (UScalar.eq_of_val_eq (by rw [spec.2.1,c1,c2,tv,whole]))
  have same : core.option.PartialEqOption.eq core.cmp.PartialEqUsize (some total) (some total) = ok true := by simp [core.option.PartialEqOption.eq]
  obtain ⟨n,div,nv⟩ := ceil (UScalar.cast .Usize v3) (UScalar.cast .Usize v1) (by rw [c1]; omega)
  have count := im.directory.count
  rw [flat_length] at count
  have nv : n.val = listed.length := by rw [nv,c1,c3,count]
  obtain ⟨q,quot,qv⟩ := UScalar.div_spec (UScalar.cast .Usize v1 : Std.Usize) (y := 4#usize) (by decide)
  have qv : q.val = (UScalar.cast .Usize v1 : Std.Usize).val / 4 := qv
  have room := im.room
  have t1 : n ≤ q := by change n.val ≤ q.val; rw [qv,c1,nv]; exact room
  have t2 : (UScalar.cast .Usize v4 : Std.Usize) < UScalar.cast .Usize v2 := by change (UScalar.cast .Usize v4 : Std.Usize).val < (UScalar.cast .Usize v2 : Std.Usize).val; omega
  obtain ⟨k,mul,wmul,kv⟩ := Straight.timesSize (UScalar.cast .Usize v4) (UScalar.cast .Usize v1) (by rw [c4,c1]; omega)
  obtain ⟨m,mul2,wmul2,mv⟩ := Straight.timesSize n 4#usize (by change n.val * 4 ≤ _; omega)
  have mv : m.val = n.val * 4 := mv
  rw [c4,c1] at kv
  obtain ⟨o3,range3,is3⟩ := backed.range k m
  rw [ite_eq_left (by omega)] at is3
  obtain ⟨map,rfl,mapv⟩ := is3
  have im' : Image file (UScalar.cast .Usize v1 : Std.Usize).val (UScalar.cast .Usize v2 : Std.Usize).val streams pages listed := by rw [c1,c2]; exact im
  obtain ⟨l,go,are⟩ := directory_run inst f file backed _ _ (UScalar.cast .Usize v3) map im' fits c3 (by rw [mapv,kv,mv,c1,nv,Nat.mul_comm listed.length]) listed.length
    ⟨0#usize,n⟩ (alloc.vec.Vec.with_capacity Std.U8 (UScalar.cast .Usize v3)) nv (Nat.zero_add _) (by change [] = _; simp)
  refine ⟨_,l,?_,c1,are⟩
  simp only [msf.streams,range,deref,get,eq,r1,r2,r3,r4,known,product,sizeRun,same,div,quot,t1,t2,mul,wmul,mul2,wmul2,range3,go,lift,uncurry,bind_ok,bind_tc_ok,
    core.result.Result.Insts.CoreOpsTry.branch,core.option.Option.Insts.AnyhowContextTNever.context,anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool,
    Bool.Insts.Anyhow__privateNotBool.not,decide_true,Bool.not_true,Bool.false_eq_true,ite_false]

/-- The pages of a stream give its bytes. -/
theorem gather_exact (out : alloc.vec.Vec Std.U8) (file : Slice Std.U8) (n size : Std.Usize) (pages : Slice Std.U32) (data : List Std.U8) (blocks : Nat)
    (whole : file.val.length = blocks * size.val) (pos : 0 < size.val) (h : Holds file.val size.val pages.val data) (inside : ∀ p ∈ pages.val, p.val < blocks)
    (len : n.val = data.length) (space : out.val.length + data.length ≤ Std.Usize.max) :
    ∃ r, msf.gather out file n pages size = ok r ∧ r.val = out.val ++ data := by
  have count := h.count
  have bound : file.val.length ≤ Std.Usize.max := file.property
  have main : ∀ m i (acc : alloc.vec.Vec Std.U8) (left : Std.Usize), pages.val.length - i = m → i ≤ pages.val.length → acc.val.length + (data.length - i * size.val) ≤ Std.Usize.max →
      left.val = data.length - i * size.val → ∃ r, msf.gather_loop ⟨pages,i⟩ acc file size left = ok r ∧ r.val = acc.val ++ data.drop (i * size.val) := by
    intro m
    induction m with
    | zero =>
      intro i acc left e le _ _
      have over : ¬ i < pages.val.length := by omega
      have enough : data.length ≤ i * size.val := by
        rw [show i = up data.length size.val by omega]
        have := Nat.lt_div_mul_add (a := data.length + size.val - 1) pos
        unfold up; omega
      refine ⟨acc,?_,by rw [List.drop_eq_nil_of_le enough,List.append_nil]⟩
      unfold msf.gather_loop
      rw [loop.eq_def]
      simp [msf.gather_loop.body,core.slice.iter.IteratorSliceIter.next,over]
    | succ m ih =>
      intro i acc left e le fits lv
      have lt : i < pages.val.length := by omega
      have next : core.slice.iter.IteratorSliceIter.next ⟨pages,i⟩ = ok (some pages.val[i],⟨pages,i+1⟩) := by
        simp [core.slice.iter.IteratorSliceIter.next,lt]; rfl
      have at_ : pages.val[i]? = some pages.val[i] := List.getElem?_eq_getElem lt
      generalize pages.val[i] = p at next at_
      have low := inside p (List.mem_of_getElem? at_)
      have cv := cast_val p
      have pageRoom : p.val * size.val + size.val ≤ file.val.length := by rw [whole,← Nat.succ_mul]; exact Nat.mul_le_mul_right _ low
      obtain ⟨k,mul,wmul,kv⟩ := Straight.timesSize (UScalar.cast .Usize p) size (by rw [cv]; omega)
      rw [cv] at kv
      have minv : (core.cmp.impls.OrdUsize.min left size).val = min left.val size.val := by simp
      obtain ⟨z,add,wadd,zv⟩ := Straight.plusSize k (core.cmp.impls.OrdUsize.min left size) (by omega)
      obtain ⟨s,cut,sv⟩ := Stub.middle file k z (by omega) (by omega)
      have chunk := h.page pos whole i p at_ low
      have sv : s.val = (data.drop (i * size.val)).take size.val := by rw [sv,zv,Nat.add_sub_cancel_left,kv,minv,lv]; exact chunk
      have sl : s.val.length = min size.val (data.length - i * size.val) := by rw [sv,List.length_take,List.length_drop]
      have more : (i+1) * size.val = i * size.val + size.val := Nat.succ_mul ..
      obtain ⟨acc',ext,av⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 acc s (fun _ _ => rfl) (by
        omega))
      have av : acc'.val = acc.val ++ s.val := av
      obtain ⟨left',sub,wsub,lv'⟩ := Straight.minusSize left (core.cmp.impls.OrdUsize.min left size) (by omega)
      have step : msf.gather_loop.body file size ⟨pages,i⟩ acc left = ok (cont (⟨pages,i+1⟩,acc',left')) := by
        have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) file {start := k, «end» := z} = ok s := cut
        simp only [msf.gather_loop.body,next,mul,wmul,add,wadd,cut,ext,sub,wsub,lift,uncurry,bind_ok,bind_tc_ok]
      obtain ⟨r,go,rv⟩ := ih (i+1) acc' left' (by omega) (by omega) (by rw [av,List.length_append,sl]; omega) (by omega)
      refine ⟨r,?_,?_⟩
      · unfold msf.gather_loop at go ⊢
        rw [loop.eq_def]
        simp only [step,bind_ok]
        exact go
      · rw [rv,av,sv,more,List.append_assoc,← List.drop_drop,List.take_append_drop]
  obtain ⟨r,go,rv⟩ := main _ 0 out n rfl (Nat.zero_le _) (by omega) (by omega)
  refine ⟨r,?_,by simpa using rv⟩
  simp only [msf.gather,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  exact go

/-- From a file with the writer's layout, the reader gets every stream back: as many as there were, each with its own bytes. -/
theorem read_back {T : Type} (inst : bald_file_ranges.Ranges T) (f : T) (file : Slice Std.U8) (backed : Backed inst f file.val) (size blocks : Nat)
    {streams : List (List Std.U8)} {pages : List (List Std.U32)} {listed : List Std.U32} (im : Image file.val size blocks streams pages listed) :
    ∃ (n : Std.Usize) (l : alloc.vec.Vec Found), msf.streams inst f = ok (.Ok (n,l)) ∧ l.val.length = streams.length ∧
      ∀ (i : Nat) (s : List Std.U8), streams[i]? = some s → ∃ (len : Std.Usize) (own : alloc.vec.Vec Std.U32) (r : alloc.vec.Vec Std.U8), l.val[i]? = some (some (len,own)) ∧ msf.gather (alloc.vec.Vec.new _) file len own.deref n = ok r ∧ r.val = s := by
  obtain ⟨n,l,run,nv,are⟩ := streams_exact inst f file.val backed size blocks im
  have same := im.each.length_eq
  refine ⟨n,l,run,by simpa [same] using congrArg List.length are,fun i s h => ?_⟩
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  have lt' : i < pages.length := by omega
  have ps : pages[i]? = some pages[i] := List.getElem?_eq_getElem lt'
  have own := (List.forall₂_iff_get.mp im.each).2 i lt lt'
  have found := congrArg (fun x : List (Option (Nat × List Std.U32)) => x[i]?) are
  simp only [List.getElem?_map] at found
  rw [show (streams.zip pages)[i]? = some (s,pages[i]) by rw [List.getElem?_zip_eq_some]; exact ⟨h,ps⟩] at found
  rcases hx : l.val[i]? with _ | _ | ⟨len,v⟩
  · rw [hx] at found; simp at found
  · rw [hx] at found; simp [seen] at found
  · rw [hx] at found
    simp only [Option.map_some,seen,Option.some.injEq,Prod.mk.injEq] at found
    obtain ⟨lv,vv⟩ := found
    have dv : v.deref.val = pages[i] := (deref_val v).trans vv
    have held : Holds file.val n.val v.deref.val s := by rw [dv,nv,← e]; exact own.1
    have small := im.lengths s (List.mem_of_getElem? h)
    have := size_max
    obtain ⟨r,go,rv⟩ := gather_exact (alloc.vec.Vec.new _) file len n v.deref s blocks (by rw [nv]; exact im.whole)
      (by rw [nv]; have := im.sized; simp at this; omega) held (by rw [dv]; exact own.2) lv (by change 0 + _ ≤ _; omega)
    exact ⟨len,v,r,rfl,go,rv⟩

#print axioms streams_exact
#print axioms gather_exact
#print axioms read_back
end MsfRead
