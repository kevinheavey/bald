import EhFrameWalk
import EhFrameLive
import FrameFile

/-! Which unwind records of a section only belong to code that the link drops (`bald-eh-frame-live`): the FDEs of that code, and the CIEs that no other FDE
uses. The scan of relocations skips them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_live
namespace FrameDead
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What a table of relocations holds, in either of its forms. -/
structure Table (t : bald_reloc_records.Relocations) (rs : List bald_elf_abi.Rela) : Prop where
  rows : match t with
    | .Full rows => rows.val = rs
    | .Compact rows => List.Forall₂ (fun x y => x.decode = ok y) rows.val rs

theorem decoded {x : bald_reloc_records.CompactRela} {y : bald_elf_abi.Rela} (h : x.decode = ok y) : y.r_offset.val = x.offset.val := by
  unfold bald_reloc_records.CompactRela.decode at h
  have bits : (bald_reloc_records.KIND_BITS).val = 12 := by simp [bald_reloc_records.KIND_BITS]
  have k : (bald_reloc_records.KIND_BITS).val < 32 := by rw [bits]; decide
  obtain ⟨w,sub,sub',_⟩ := Straight.minus32 ⟨(1#u32 : Std.U32).bv <<< (bald_reloc_records.KIND_BITS).val⟩ 1#u32 (by
    simp [bald_reloc_records.KIND_BITS]; decide)
  have wrap : Std.U32.wrapping_shl 1#u32 bald_reloc_records.KIND_BITS =
      ⟨(1#u32 : Std.U32).bv <<< (bald_reloc_records.KIND_BITS).val⟩ :=
    (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u32 : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt k))
  have one : (1#u32 : Std.U32) <<< bald_reloc_records.KIND_BITS =
      ok ⟨(1#u32 : Std.U32).bv <<< (bald_reloc_records.KIND_BITS).val⟩ := Straight.shlBy _ _ k
  have down : x.info >>> bald_reloc_records.KIND_BITS = ok ⟨x.info.bv >>> (bald_reloc_records.KIND_BITS).val⟩ :=
    Straight.shrBy _ _ k
  have up (x : Std.U64) : x <<< 32#i32 = ok ⟨x.bv <<< 32⟩ := Straight.shl x 32#i32 (by decide)
  have all := And.intro (And.intro one wrap) (And.intro down (And.intro up (And.intro sub sub')))
  simp only [lift,all,bind_ok,ok.injEq] at h
  subst h
  simp

theorem forall_at {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) (i : Nat) (a : i < xs.length) (b : i < ys.length) :
    R xs[i] ys[i] := by
  induction h generalizing i with
  | nil => simp at a
  | cons one _ ih => cases i with
    | zero => exact one
    | succ i => exact ih i (by simpa using a) (by simpa using b)

/-- The number of rows before an offset. -/
def cut (rs : List bald_elf_abi.Rela) (o : Nat) : Nat := rs.findIdx fun r => decide (¬ r.r_offset.val < o)

theorem find_sorted (o : Nat) : ∀ {rs : List bald_elf_abi.Rela}, rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val) →
    rs.find? (fun r => decide (r.r_offset.val = o)) = (rs[cut rs o]?).filter (fun r => decide (r.r_offset.val = o))
  | [], _ => rfl
  | r :: rs, h => by
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp h
    by_cases lt : r.r_offset.val < o
    · have : cut (r :: rs) o = cut rs o+1 := by simp [cut,List.findIdx_cons,lt]
      rw [this,List.getElem?_cons_succ,← find_sorted o rest,List.find?_cons_of_neg (by simp; omega)]
    · have : cut (r :: rs) o = 0 := by simp [cut,List.findIdx_cons,lt]
      rw [this,List.getElem?_cons_zero]
      by_cases e : r.r_offset.val = o
      · rw [List.find?_cons_of_pos (by simpa using e)]; simp [Option.filter,e]
      · rw [List.find?_cons_of_neg (by simpa using e)]
        simp only [Option.filter,e,decide_false,Bool.false_eq_true,ite_false]
        refine List.find?_eq_none.mpr fun x m => ?_
        have := low x m
        simp; omega

theorem before (o : Nat) : ∀ {rs : List bald_elf_abi.Rela}, rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val) →
    cut rs o ≤ rs.length ∧ ∀ i (h : i < rs.length), (rs[i].r_offset.val < o ↔ i < cut rs o)
  | [], _ => ⟨Nat.le_refl _,fun i h => by simp at h⟩
  | r :: rs, h => by
    obtain ⟨low,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨le,ih⟩ := before o rest
    by_cases lt : r.r_offset.val < o
    · have : cut (r :: rs) o = cut rs o+1 := by simp [cut,List.findIdx_cons,lt]
      rw [this]
      refine ⟨by simpa using le,fun i h => ?_⟩
      cases i with
      | zero => simp [lt]
      | succ i => simpa using ih i (by simpa using h)
    · have : cut (r :: rs) o = 0 := by simp [cut,List.findIdx_cons,lt]
      rw [this]
      refine ⟨Nat.zero_le _,fun i h => ?_⟩
      cases i with
      | zero => simp [lt]
      | succ i =>
        have := low _ (List.getElem_mem (by simpa using h : i < rs.length))
        simp only [List.getElem_cons_succ]; omega

/-- **`at` finds the first relocation at an offset**, by a binary search. -/
theorem at_exact {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela} (table : Table t rs)
    (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) (offset : Std.U64) :
    «at» t offset = ok (rs.find? fun r => decide (r.r_offset.val = offset.val)) := by
  obtain ⟨within,parts⟩ := before offset.val sorted
  rw [find_sorted _ sorted]
  obtain ⟨rows⟩ := table
  have last (o : Option bald_elf_abi.Rela) : core.option.Option.filter at.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2RelaBool o offset =
      ok (o.filter fun r => decide (r.r_offset.val = offset.val)) := by
    cases o with
    | none => rfl
    | some r =>
      by_cases e : r.r_offset = offset
      · simp [core.option.Option.filter,at.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2RelaBool.call_once,Option.filter,e]
      · have : ¬ r.r_offset.val = offset.val := fun h => e (UScalar.eq_of_val_eq h)
        simp [core.option.Option.filter,at.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2RelaBool.call_once,Option.filter,e,this]
  cases t with
  | Full xs =>
    obtain rfl : xs.val = rs := rows
    obtain ⟨i,run,is⟩ := Straight.result (core.slice.Slice.partition_point.spec at.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool xs offset
      (cut xs.val offset.val) within fun i h => by
        simp only [at.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool.call_mut,UScalar.lt_equiv]
        rw [decide_eq_decide.mpr (parts i h)])
    unfold «at» bald_reloc_records.Relocations.partition_point bald_reloc_records.Relocations.get
    simp [run,core.slice.Slice.get,core.slice.index.Usize.get,core.option.Option.copied,is,last]
  | Compact xs =>
    have rows : List.Forall₂ (fun x y => x.decode = ok y) xs.val rs := rows
    have len := rows.length_eq
    obtain ⟨i,run,is⟩ := Straight.result (core.slice.Slice.partition_point.spec
      (bald_reloc_records.Relocations.partition_point.closure.Insts.CoreOpsFunctionFnMutTupleShared1CompactRelaBool
        at.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool) xs offset
      (cut rs offset.val) (by omega) fun i h => by
        have dec := forall_at rows i h (by omega)
        simp only [core.ops.function.FnMut.dropBack,bald_reloc_records.Relocations.partition_point.closure.Insts.CoreOpsFunctionFnMutTupleShared1CompactRelaBool.call_mut,dec,bind_ok,
          at.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelaBool.call_mut,uncurry_apply_pair,UScalar.lt_equiv]
        rw [decide_eq_decide.mpr (parts i (by omega))]
        exact bind_tc_ok _ _)
    unfold «at» bald_reloc_records.Relocations.partition_point bald_reloc_records.Relocations.get
    simp only [run,bind_ok,uncurry_apply_pair,ite_true,core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,is]
    by_cases lt : cut rs offset.val < rs.length
    · have dec := forall_at rows _ (by omega) lt
      rw [List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem lt]
      simp only [core.option.Option.map,bald_reloc_records.Relocations.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared0CompactRelaRela.call_once,dec,bind_ok,bind_tc_ok,last]
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      simp only [core.option.Option.map,bind_ok,last]

open SystemLink.Frames (Record Split)

/-- `bald-eh-frame-read` is translated on its own and for its caller. -/
structure Reader (σ : Type) [Foreign σ] [Calls σ] where
  up : _root_.bald_eh_frame_read.Record → bald_eh_frame_live.bald_eh_frame_read.Record (σ := σ)
  err : _root_.bald_eh_frame_read.Error → bald_eh_frame_live.bald_eh_frame_read.Error (σ := σ)
  ups : _root_.bald_eh_frame_read.Records → bald_eh_frame_live.bald_eh_frame_read.Records (σ := σ)
  records : ∀ bs, bald_eh_frame_live.bald_eh_frame_read.records bs .Little = do let r ← _root_.bald_eh_frame_read.records bs .Little; ok (ups r)
  next : ∀ r, bald_eh_frame_live.bald_eh_frame_read.Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next (ups r) = do
    let (o,s) ← EhFrame.next r
    ok (o.map (fun
      | .Ok (.Record x) => .Ok (.Record (up x))
      | .Ok (.Terminator n) => .Ok (.Terminator n)
      | .Err e => .Err (err e)),ups s)
  offset : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.offset (up x) = ok x.offset
  stop : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.end (up x) = _root_.bald_eh_frame_read.Record.end x
  id : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.id (up x) = ok x.id
  is_cie : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.is_cie (up x) = ok (decide (x.id.val = 0))
  is_fde : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.is_fde (up x) = ok (decide (x.id.val ≠ 0))
  format : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.format (up x) = ok (match x.format with | .Dwarf32 => .Dwarf32 | .Dwarf64 => .Dwarf64)
  id_offset : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.id_offset (up x) = ok x.id_offset
  body : ∀ x, bald_eh_frame_live.bald_eh_frame_read.Record.body (up x) = _root_.bald_eh_frame_read.Record.body x

/-- Start and end of a record. -/
def pair (r : Record) : Nat × Nat := (r.start,r.start+r.size)

def isPair (x : core.ops.range.Range Std.U64) (p : Nat × Nat) : Prop := x.start.val = p.1 ∧ x.end.val = p.2

/-- The FDE `r` belongs to dropped code: `bad` says so of the relocation of its code address. -/
def gone (rs : List bald_elf_abi.Rela) (bad : bald_elf_abi.Rela → Bool) (r : Record) : Bool :=
  r.cie.isSome && ((rs.find? fun y => decide (y.r_offset.val = r.start+8)).map bad).getD false

/-- A live FDE names the CIE at `o`. -/
def uses (g : Record → Bool) (all : List Record) (o : Nat) : Bool := all.any fun q => q.cie == some o && !g q

/-- What only belongs to dropped code: its FDEs, and the CIEs that no live FDE names. -/
def dead (g : Record → Bool) (all : List Record) (r : Record) : Bool := if r.cie.isSome then g r else !uses g all r.start

theorem increasing {c : SystemLink.Contribution} {m : SystemLink.Machine} : ∀ {pos next : Nat} {rs : List Record}, Split c m pos next rs →
    rs.Pairwise (·.start < ·.start) := by
  intro pos next rs s
  induction s with
  | done => exact .nil
  | more n id _ _ _ _ _ _ _ rest ih =>
    refine List.pairwise_cons.mpr ⟨fun y m => ?_,ih⟩
    have := FrameFile.starts rest y m
    simp only; omega

/-- The record `x` that Bald read is `r`. -/
structure Same (x : _root_.bald_eh_frame_read.Record) (r : Record) : Prop where
  offset : x.offset.val = r.start
  stop : ∃ n : Std.Usize, _root_.bald_eh_frame_read.Record.end x = ok n ∧ n.val = r.start+r.size ∧ n.val < 2^64
  id : x.id.val = 0 ↔ r.cie = none

theorem usize_eq (x y : Std.Usize) : core.cmp.EqUsize.partialEqInst.eq x y = ok (decide (x = y)) := by
  simp

theorem has (s : std.collections.hash.set.HashSet Std.Usize) (n : Std.Usize) :
    std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s n = ok (decide (n ∈ s.keys)) := by
  have := std.collections.hash.set.HashSet.contains.spec (core.borrow.Borrow.Blanket Std.Usize) core.cmp.EqUsize s n id (fun _ _ => rfl) fun x => usize_eq x n
  simpa using this

theorem add (s : std.collections.hash.set.HashSet Std.Usize) (n : Std.Usize) :
    ∃ b s', std.collections.hash.set.HashSet.insert core.cmp.EqUsize s n = ok (b,s') ∧ ∀ k, k ∈ s'.keys ↔ k ∈ s.keys ∨ k = n := by
  refine ⟨_,_,std.collections.hash.set.HashSet.insert.spec core.cmp.EqUsize s n fun x => usize_eq x n,fun k => ?_⟩
  split
  · exact ⟨.inl,fun h => h.elim id fun e => e ▸ ‹_›⟩
  · simp [or_comm]

/-- The CIEs that no live FDE names join the dead FDEs. -/
theorem unused (reader : Reader σ) {g : Record → Bool} {all : List Record} {used : std.collections.hash.set.HashSet Std.Usize}
    (isUsed : ∀ n : Std.Usize, n ∈ used.keys ↔ uses g all n.val = true) :
    ∀ {xs : List _root_.bald_eh_frame_read.Record} {rs : List Record}, List.Forall₂ Same xs rs → ∀ (it : alloc.vec.into_iter.IntoIter (bald_eh_frame_live.bald_eh_frame_read.Record (σ := σ)))
      (out : alloc.vec.Vec (core.ops.range.Range Std.U64)) (ps : List (Nat × Nat)), it.val = xs.map reader.up → List.Forall₂ isPair out.val ps →
      out.val.length+xs.length < Std.Usize.max →
      ∃ out', with_unused_cies_loop it used out = ok out' ∧
        List.Forall₂ isPair out'.val (ps ++ (rs.filter fun r => r.cie.isNone && !uses g all r.start).map pair) := by
  intro xs rs h
  induction h with
  | nil =>
    intro it out ps is held _
    refine ⟨out,LoopRounds.last ?_,by simpa using held⟩
    have step : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i h; rw [is] at h; cases h
    simp only [with_unused_cies_loop.body,step,bind_ok,uncurry_apply_pair]
  | @cons x r xs rs one more ih =>
    intro it out ps is held room
    have is : it.val = reader.up x :: xs.map reader.up := is
    simp only [List.length_cons] at room
    obtain ⟨it',step,rest⟩ : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some (reader.up x),it') ∧ it'.val = xs.map reader.up := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i h; rw [is] at h; cases h
      · rename_i h
        rw [is] at h
        cases h
        exact ⟨_,rfl,by simp⟩
    obtain ⟨n,stop,isStop,small⟩ := one.stop
    unfold with_unused_cies_loop
    by_cases header : x.id.val = 0
    · have none_ : r.cie = none := one.id.mp header
      by_cases u : uses g all r.start = true
      · have inside : x.offset ∈ used.keys := (isUsed _).mpr (by rw [one.offset]; exact u)
        obtain ⟨out',run,all_⟩ := ih it' out ps rest held (by omega)
        refine ⟨out',(LoopRounds.more (y := (it',out)) ?_).trans run,by simpa [none_,u] using all_⟩
        simp only [with_unused_cies_loop.body,step,bind_ok,uncurry_apply_pair,reader.is_cie,header,decide_true,ite_true,reader.offset,has,inside]
      · have outside : x.offset ∉ used.keys := fun m => u (by have := (isUsed _).mp m; rwa [one.offset] at this)
        obtain ⟨out1,push,isOut⟩ := Straight.result (alloc.vec.Vec.push_spec out ({ start := UScalar.cast .U64 x.offset, «end» := UScalar.cast .U64 n } : core.ops.range.Range Std.U64)
          (by omega))
        have wide (k : Std.Usize) : (UScalar.cast .U64 k : Std.U64).val = k.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by have h := k.hBounds; have : 2 ^ UScalarTy.Usize.numBits ≤ 2^64 := Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with e | e <;> simp [e]); exact Nat.lt_of_lt_of_le h this)
        obtain ⟨out',run,all_⟩ := ih it' out1 (ps ++ [pair r]) rest (by
          rw [isOut]
          exact List.rel_append held (.cons ⟨by rw [wide]; exact one.offset,by rw [wide]; exact isStop⟩ .nil)) (by rw [isOut]; simp; omega)
        refine ⟨out',(LoopRounds.more (y := (it',out1)) ?_).trans run,by simpa [none_,u] using all_⟩
        simp only [with_unused_cies_loop.body,step,bind_ok,uncurry_apply_pair,reader.is_cie,header,decide_true,ite_true,reader.offset,has,outside,decide_false,
          Bool.false_eq_true,ite_false,lift,reader.stop,stop,push]
    · have some_ : r.cie ≠ none := fun h => header (one.id.mpr h)
      obtain ⟨out',run,all_⟩ := ih it' out ps rest held (by omega)
      refine ⟨out',(LoopRounds.more (y := (it',out)) ?_).trans run,by
        cases e : r.cie with
        | none => exact absurd e some_
        | some o => simpa [e] using all_⟩
      simp only [with_unused_cies_loop.body,step,bind_ok,uncurry_apply_pair,reader.is_cie,header,decide_false,Bool.false_eq_true,ite_false]

/-- The ranges that `ranges` returns: nothing if no FDE belongs to dropped code. -/
def answer (g : Record → Bool) (all : List Record) : List (Nat × Nat) := if all.any g then (all.filter (dead g all)).map pair else []

def spans (x : core.ops.range.Range Std.U64) : Nat × Nat := (x.start.val,x.end.val)

theorem as_map {l : List (core.ops.range.Range Std.U64)} {ps : List (Nat × Nat)} : List.Forall₂ isPair l ps ↔ l.map spans = ps := by
  constructor
  · intro h
    induction h with
    | nil => rfl
    | cons one _ ih => rw [List.map_cons,ih]; exact congrArg (· :: _) (Prod.ext one.1 one.2)
  · rintro rfl
    induction l with
    | nil => exact .nil
    | cons x l ih => exact .cons ⟨rfl,rfl⟩ ih

theorem split_filter {α : Type} (p q : α → Bool) (apart : ∀ x, p x = true → q x = false) : ∀ l : List α,
    (l.filter p ++ l.filter q).Perm (l.filter fun x => p x || q x)
  | [] => .nil
  | x :: l => by
    have ih := split_filter p q apart l
    cases a : p x with
    | true => simpa [a,apart x a] using ih
    | false =>
      cases b : q x with
      | true => simpa [a,b] using List.perm_middle.trans (ih.cons x)
      | false => simpa [a,b] using ih

theorem with_exact (reader : Reader σ) {g : Record → Bool} {all : List Record} (fdes : ∀ r, g r = true → r.cie.isSome = true) (order : all.Pairwise (·.start < ·.start))
    {used : std.collections.hash.set.HashSet Std.Usize} (isUsed : ∀ n : Std.Usize, n ∈ used.keys ↔ uses g all n.val = true)
    {xs : List _root_.bald_eh_frame_read.Record} (same : List.Forall₂ Same xs all) (records : alloc.vec.Vec (bald_eh_frame_live.bald_eh_frame_read.Record (σ := σ)))
    (is : records.val = xs.map reader.up) (out : alloc.vec.Vec (core.ops.range.Range Std.U64)) (held : List.Forall₂ isPair out.val ((all.filter g).map pair))
    (room : 2*all.length < Std.Usize.max) :
    ∃ v, with_unused_cies records used out = ok v ∧ List.Forall₂ isPair v.val (answer g all) := by
  have len := held.length_eq
  rw [List.length_map] at len
  have size : (all.filter g).length ≤ all.length := List.length_filter_le _ _
  unfold with_unused_cies answer
  by_cases empty : all.any g = true
  · have some_ : all.filter g ≠ [] := by
      obtain ⟨x,m,h⟩ := List.any_eq_true.mp empty
      exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨m,h⟩)
    have full : alloc.vec.Vec.is_empty out = ok false := by
      have : out.val ≠ [] := fun h => some_ (List.eq_nil_of_length_eq_zero (by rw [← len,h]; rfl))
      simp [alloc.vec.Vec.is_empty,this]
    obtain ⟨out',run,held'⟩ := unused reader isUsed same records out _ is held (by rw [same.length_eq,len]; omega)
    obtain ⟨s,sorts,perm,sorted⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec
      with_unused_cies.closure.Insts.CoreOpsFunctionFnMutTupleShared2RangeU64U64 core.cmp.OrdU64 (alloc.vec.Vec.deref_mut out').1 ()
      (fun a b => decide (a.start.val < b.start.val)) (by
        refine ⟨⟨fun x => x.start,fun x => rfl,fun a b => ?_⟩,fun a b h => ?_,fun a b c h h' => ?_⟩
        · simp [core.cmp.impls.PartialOrdU64.lt]
        · simp at h ⊢; omega
        · simp at h h' ⊢; omega))
    refine ⟨(alloc.vec.Vec.deref_mut out').2 s,?_,?_⟩
    · have back : lift (alloc.vec.Vec.deref_mut out') = ok ((alloc.vec.Vec.deref_mut out').1,(alloc.vec.Vec.deref_mut out').2) := rfl
      simp only [full,bind_ok,Bool.false_eq_true,ite_false]
      refine (bind_tc_ok _ _).trans ?_
      simp only [run,bind_ok,back,uncurry_apply_pair,sorts]
    · rw [ite_eq_left empty]
      have kept : ((alloc.vec.Vec.deref_mut out').2 s).val = s.val := rfl
      have was : (alloc.vec.Vec.deref_mut out').1.val = out'.val := rfl
      rw [kept,as_map]
      have mine := as_map.mp held'
      rw [was] at perm
      have joined : (s.val.map spans).Perm ((all.filter (dead g all)).map pair) := by
        refine (perm.map spans).trans ?_
        rw [mine,← List.map_append]
        refine ((split_filter g (fun r => r.cie.isNone && !uses g all r.start) (fun x h => ?_) all).trans ?_).map pair
        · have := fdes x h
          simp only [Option.isNone_eq_false_iff.mpr this,Bool.false_and]
        · refine List.Perm.of_eq (List.filter_congr fun x _ => ?_)
          unfold dead
          cases c : x.cie with
          | none =>
            have : g x = false := by
              by_contra h
              have := fdes x (by simpa using h)
              simp [c] at this
            simp [this]
          | some o => simp
      refine joined.eq_of_pairwise (le := fun a b => a.1 ≤ b.1) (fun a b ma mb ab ba => ?_) ?_ ?_
      · -- Two records with one start are the same.
        obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (joined.mem_iff.mp ma)
        obtain ⟨y,my,rfl⟩ := List.mem_map.mp mb
        have e : x.start = y.start := Nat.le_antisymm ab ba
        have once : (all.map (·.start)).Nodup := List.pairwise_map.mpr (order.imp fun h => Nat.ne_of_lt h)
        have := List.inj_on_of_nodup_map once (List.mem_of_mem_filter mx) (List.mem_of_mem_filter my) e
        rw [this]
      · rw [List.pairwise_map]
        exact sorted.imp fun h => by simpa [spans] using h
      · rw [List.pairwise_map]
        exact (order.sublist List.filter_sublist).imp fun h => Nat.le_of_lt h
  · have none_ : all.any g = false := by simpa using empty
    have nothing : all.filter g = [] := List.filter_eq_nil_iff.mpr fun x m => by simpa using List.any_eq_false.mp none_ x m
    rw [nothing] at held
    have : out.val = [] := by simpa using held
    refine ⟨out,?_,?_⟩
    · simp [alloc.vec.Vec.is_empty,this]
    · rw [none_,this]; exact .nil

/-- The reader takes one record: `EhFrame.one`, with the place of its second word. -/
theorem one {data : Slice Std.U8} (at_ : Std.Usize) (n id : Nat) (len : Relr.Elf.number (LinkBytes.bytes data.val) at_.val 4 = n)
    (ident : Relr.Elf.number (LinkBytes.bytes data.val) (at_.val+4) 4 = id) (long_ : 4 ≤ n) (small : n < 2^32-16) (fits : at_.val+4+n ≤ data.val.length) :
    ∃ x to_, EhFrame.next ⟨data,at_,false,false⟩ = ok (some (.Ok (.Record x)),⟨data,to_,false,false⟩) ∧ to_.val = at_.val+4+n ∧
      x.offset = at_ ∧ x.id.val = id ∧ x.format = .Dwarf32 ∧ x.id_offset.val = at_.val+4 ∧ x.bytes.val.length = 4+n := by
  obtain ⟨item,t,run,ans⟩ := EhFrame.step ⟨data,at_,false,false⟩ rfl (by simp only; omega)
  have left : (data.val.drop at_.val).length = data.val.length-at_.val := by simp
  have read (k : Nat) (room : at_.val+k+4 ≤ data.val.length) : Stub.unsigned ((data.val.drop (at_.val+k)).take 4) = Relr.Elf.number (LinkBytes.bytes data.val) (at_.val+k) 4 := by
    rw [LinkFields.number_unsigned _ _ _ (by omega)]; rfl
  have first : EhFrame.number false ((data.val.drop at_.val).take 4) = n := by
    simp only [EhFrame.number,Bool.false_eq_true,ite_false]
    exact (read 0 (by omega)).trans len
  have shape : EhFrame.frame false (data.val.drop at_.val) = .record false 4 4 n := by
    unfold EhFrame.frame
    rw [ite_eq_right (by omega)]
    simp only [first]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),EhFrame.body,ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [shape] at ans
  obtain ⟨to_,pos,bytes,x,rfl,rfl,stops,second,holds,value⟩ := ans
  refine ⟨_,to_,run,by simp only at stops; omega,rfl,?_,rfl,second,?_⟩
  · simp only at value ⊢
    rw [value]
    simp only [EhFrame.number,Bool.false_eq_true,ite_false,List.drop_drop]
    exact (read 4 (by omega)).trans ident
  · simp only at holds ⊢
    rw [holds,List.length_take,left]; omega

/-- The reader stops at a zero word. -/
theorem stops {data : Slice Std.U8} (at_ : Std.Usize) (inside : at_.val+4 ≤ data.val.length)
    (zero : Relr.Elf.number (LinkBytes.bytes data.val) at_.val 4 = 0) :
    ∃ t, EhFrame.next ⟨data,at_,false,false⟩ = ok (some (.Ok (.Terminator at_)),t) := by
  obtain ⟨item,t,run,ans⟩ := EhFrame.step ⟨data,at_,false,false⟩ rfl (by simp only; omega)
  have first : EhFrame.number false ((data.val.drop at_.val).take 4) = 0 := by
    simp only [EhFrame.number,Bool.false_eq_true,ite_false]
    rw [LinkFields.number_unsigned _ _ _ (by omega)] at zero
    exact zero
  have shape : EhFrame.frame false (data.val.drop at_.val) = .terminator := by
    unfold EhFrame.frame
    rw [ite_eq_right (by simp; omega)]
    simp only [first,ite_true]
  simp only [shape] at ans
  obtain ⟨rfl,_⟩ := ans
  exact ⟨t,run⟩

/-- **The walk over all records.** `done_` are those that it has seen. -/
theorem walk (reader : Reader σ) {D : Type} {inst : core.ops.function.Fn D (Std.Usize × Bool) Bool} {d : D} {t : bald_reloc_records.Relocations}
    {rs : List bald_elf_abi.Rela} (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) {bad : bald_elf_abi.Rela → Bool}
    (asks : ∀ y ∈ rs, ranges.closure.Insts.CoreOpsFunctionFnOnceTupleRelaBool.call_once inst d y = ok (bad y))
    {c : SystemLink.Contribution} {data : Slice Std.U8} (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16) :
    ∀ {pos next : Nat} {rem : List Record}, Split c .x86 pos next rem → ∀ (at_ : Std.Usize) (done_ : List Record) (xs : List _root_.bald_eh_frame_read.Record)
      (records : alloc.vec.Vec (bald_eh_frame_live.bald_eh_frame_read.Record (σ := σ))) (cies used : std.collections.hash.set.HashSet Std.Usize)
      (out : alloc.vec.Vec (core.ops.range.Range Std.U64)), at_.val = pos → List.Forall₂ Same xs done_ → records.val = xs.map reader.up →
      (∀ n : Std.Usize, n ∈ cies.keys ↔ ∃ q ∈ done_, q.cie = none ∧ q.start = n.val) → (∀ n : Std.Usize, n ∈ used.keys ↔ uses (gone rs bad) done_ n.val = true) →
      List.Forall₂ isPair out.val ((done_.filter (gone rs bad)).map pair) →
      (∀ r ∈ rem, ∀ o, r.cie = some o → (∃ q ∈ done_, q.cie = none ∧ q.start = o) ∨ ∃ q ∈ rem, q.cie = none ∧ q.start = o) →
      (∀ r ∈ rem, r.cie.isSome = true → 12 ≤ r.size) → (done_ ++ rem).Pairwise (·.start < ·.start) → 2*(done_ ++ rem).length < Std.Usize.max →
      ∃ v, ranges_loop inst (reader.ups ⟨data,at_,false,false⟩) d records cies used out t = ok v ∧ List.Forall₂ isPair v.val (answer (gone rs bad) (done_ ++ rem)) := by
  have fdes : ∀ r, gone rs bad r = true → r.cie.isSome = true := fun r h => by
    unfold gone at h; rw [Bool.and_eq_true] at h; exact h.1
  intro pos next rem s
  induction s with
  | @done pos next upto ends =>
    rintro at_ done_ xs records cies used out rfl same isRecords isCies isUsed held names long order room
    simp only [List.append_nil] at order room ⊢
    obtain ⟨v,run,all_⟩ := with_exact reader fdes order isUsed same records isRecords out held room
    refine ⟨v,LoopRounds.last ?_,all_⟩
    rcases ends with ⟨over,_⟩ | ⟨inside,zero,_⟩
    · rw [is] at over
      have := EhFrame.ended ⟨data,at_,false,false⟩ (.inr (by simpa using over))
      simp only [ranges_loop.body,reader.next,this,bind_ok,uncurry_apply_pair,Option.map,run]
    · rw [is] at inside zero
      obtain ⟨t',this⟩ := stops at_ (by simpa using inside) zero
      simp only [ranges_loop.body,reader.next,this,bind_ok,uncurry_apply_pair,Option.map,run]
  | @more pos next after relocs rem n id length ident long short inside back rows rest ih =>
    rintro at_ done_ xs records cies used out rfl same isRecords isCies isUsed held names long' order room
    have mx := data.property
    have fits : at_.val+4+n ≤ data.val.length := by rw [is] at inside; simpa using inside
    rw [is] at length ident
    obtain ⟨x,to_,read,isTo,isAt,isId,isFormat,isSecond,isSize⟩ := one at_ n id length ident long (by omega) fits
    generalize rec_ : (⟨at_.val,4+n,if (id == 0) = true then none else some (at_.val+4-id),relocs⟩ : Record) = r at *
    have rStart : r.start = at_.val := by rw [← rec_]
    have rSize : r.size = 4+n := by rw [← rec_]
    have rCie : r.cie = if (id == 0) = true then none else some (at_.val+4-id) := by rw [← rec_]
    have sameR : Same x r := by
      refine ⟨by rw [isAt,rStart],?_,by rw [isId,rCie]; by_cases h : id = 0 <;> simp [h]⟩
      obtain ⟨z,plus,plus',sum⟩ := Straight.plusSize x.offset (Slice.len x.bytes) (by rw [isAt]; simp [isSize]; omega)
      have both := And.intro (And.intro plus plus') (fun {α : Type} (x : α) => (rfl : lift x = ok x))
      refine ⟨z,by simp only [_root_.bald_eh_frame_read.Record.end,both],?_,by scalar_tac⟩
      rw [sum,isAt,rStart,rSize]; simp [isSize]
    have same' : List.Forall₂ Same (xs ++ [x]) (done_ ++ [r]) := List.rel_append same (.cons sameR .nil)
    have again : done_ ++ [r] ++ rem = done_ ++ r :: rem := by simp
    have count : records.val.length = done_.length := by rw [isRecords,List.length_map,same.length_eq]
    have room' : 2*(done_.length+rem.length+1) < Std.Usize.max := by simpa [Nat.add_assoc] using room
    obtain ⟨records1,push,isPush⟩ := Straight.result (alloc.vec.Vec.push_spec records (reader.up x) (by omega))
    have isRecords' : records1.val = (xs ++ [x]).map reader.up := by rw [isPush,isRecords]; simp
    have dwarf : core.cmp.PartialEq.ne.trait_default bald_eh_frame_live.bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat .Dwarf32 .Dwarf32 = ok false := by
      simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_eh_frame_live.bald_eh_frame_read.Format.Insts.CoreCmpPartialEqFormat.eq]
    have namesRest : ∀ q ∈ rem, ∀ o, q.cie = some o → (∃ y ∈ done_ ++ [r], y.cie = none ∧ y.start = o) ∨ ∃ y ∈ rem, y.cie = none ∧ y.start = o := by
      intro q m o told
      rcases names q (List.mem_cons_of_mem _ m) o told with ⟨y,a,b⟩ | ⟨y,a,b⟩
      · exact .inl ⟨y,List.mem_append_left _ a,b⟩
      · rcases List.mem_cons.mp a with rfl | a
        · exact .inl ⟨y,by simp,b⟩
        · exact .inr ⟨y,a,b⟩
    have longRest : ∀ q ∈ rem, q.cie.isSome = true → 12 ≤ q.size := fun q m => long' q (List.mem_cons_of_mem _ m)
    unfold ranges_loop
    by_cases header : id = 0
    · -- a header
      have none_ : r.cie = none := by rw [rCie]; simp [header]
      have notGone : gone rs bad r = false := by simp [gone,none_]
      obtain ⟨b,cies1,insert,isInsert⟩ := add cies x.offset
      obtain ⟨v,run,all_⟩ := ih to_ (done_ ++ [r]) (xs ++ [x]) records1 cies1 used out (by omega) same' isRecords'
        (fun k => by
          rw [isInsert,isCies]
          constructor
          · rintro (⟨q,m,h⟩ | rfl)
            · exact ⟨q,List.mem_append_left _ m,h⟩
            · exact ⟨r,by simp,none_,by rw [rStart,isAt]⟩
          · rintro ⟨q,m,h⟩
            rcases List.mem_append.mp m with m | m
            · exact .inl ⟨q,m,h⟩
            · obtain rfl := List.mem_singleton.mp m
              exact .inr (UScalar.eq_of_val_eq (by rw [← h.2,rStart,isAt])))
        (fun k => by rw [isUsed]; simp [uses,none_]) (by simpa [notGone] using held) namesRest longRest (by rw [again]; exact order) (by rw [again]; exact room)
      rw [again] at all_
      refine ⟨v,(LoopRounds.more (y := (reader.ups ⟨data,to_,false,false⟩,records1,cies1,used,out)) ?_).trans run,all_⟩
      simp only [ranges_loop.body,reader.next,read,bind_ok,uncurry_apply_pair,Option.map,reader.format,isFormat,dwarf,Bool.false_eq_true,ite_false,push,reader.is_cie,isId,header,
        decide_true,ite_true,reader.offset,insert]
    · -- a frame description
      have some_ : r.cie = some (at_.val+4-id) := by rw [rCie]; simp [header]
      have wide := long' r List.mem_cons_self (by rw [some_]; rfl)
      rw [rSize] at wide
      have cast : (UScalar.cast .Usize x.id : Std.Usize).val = id := by
        rw [UScalar.cast_val_eq,isId]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show id ≤ at_.val+4+n by omega) (Nat.lt_of_le_of_lt fits (Slice.len data).hBounds |> fun h => by simpa using h))
      obtain ⟨owner,sub,isOwner⟩ : ∃ o, Usize.checked_sub x.id_offset (UScalar.cast .Usize x.id) = some o ∧ o.val = at_.val+4-id := by
        have spec := Std.Usize.checked_sub_bv_spec x.id_offset (UScalar.cast .Usize x.id)
        cases e : Usize.checked_sub x.id_offset (UScalar.cast .Usize x.id) with
        | none => rw [e] at spec; simp only [cast,isSecond] at spec; omega
        | some o => rw [e] at spec; simp only [cast,isSecond] at spec; exact ⟨o,rfl,by omega⟩
      have known : owner ∈ cies.keys := (isCies owner).mpr (by
        rcases names r List.mem_cons_self _ some_ with ⟨q,m,a,b⟩ | ⟨q,m,a,b⟩
        · exact ⟨q,m,a,by rw [b,isOwner]⟩
        · rcases List.mem_cons.mp m with rfl | m
          · rw [some_] at a; cases a
          · have := FrameFile.starts rest q m; omega)
      have lit : (4#usize : Std.Usize).val = 4 := rfl
      obtain ⟨body_,cut_,enough⟩ : ∃ b : Slice Std.U8, _root_.bald_eh_frame_read.Record.body x = ok b ∧ 4 ≤ b.val.length := by
        obtain ⟨a,m1,m1',e1⟩ := Straight.minusSize x.id_offset x.offset (by rw [isAt]; omega)
        obtain ⟨b,m2,m2',e2⟩ := Straight.plusSize a 4#usize (by rw [e1,isAt,isSecond,lit]; omega)
        have four : b.val = 8 := by rw [e2,e1,isAt,isSecond,lit]; omega
        obtain ⟨z,run,isZ,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨b⟩ x.bytes (by change b.val ≤ x.bytes.val.length; omega))
        have pure_ {α : Type} (x : α) : lift x = ok x := rfl
        have both := And.intro (And.intro (And.intro m1 m1') (And.intro m2 m2')) @pure_
        have cut_ : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) x.bytes { start := b } = ok z := run
        refine ⟨z,?_,by rw [isZ]; simp only [four,List.length_drop]; omega⟩
        simp only [_root_.bald_eh_frame_read.Record.body,both,bind_ok,isFormat,_root_.bald_eh_frame_read.Format.id_size,cut_]
      have enough : ¬ Slice.len body_ < 4#usize := fun h => by
        have h : (Slice.len body_).val < 4 := h
        have : (Slice.len body_).val = body_.val.length := by simp
        omega
      obtain ⟨field,plus,plus',isField⟩ := Straight.plusSize x.id_offset 4#usize (by rw [isSecond,lit]; omega)
      have isField : field.val = at_.val+8 := by rw [isField,isSecond,lit]
      have up64 (k : Std.Usize) : (UScalar.cast .U64 k : Std.U64).val = k.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have h := k.hBounds; have : 2 ^ UScalarTy.Usize.numBits ≤ 2^64 := Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with e | e <;> simp [e]); exact Nat.lt_of_lt_of_le h this)
      have looked := at_exact table sorted (UScalar.cast .U64 field)
      rw [up64,isField] at looked
      have verdict : core.option.Option.is_some_and (ranges.closure.Insts.CoreOpsFunctionFnOnceTupleRelaBool inst)
          (rs.find? fun y => decide (y.r_offset.val = at_.val+8)) d = ok (gone rs bad r) := by
        unfold gone
        rw [some_,rStart]
        cases e : rs.find? fun y => decide (y.r_offset.val = at_.val+8) with
        | none => simp [core.option.Option.is_some_and]
        | some y => simpa [core.option.Option.is_some_and] using asks y (List.mem_of_find?_eq_some e)
      have cies' : ∀ k : Std.Usize, k ∈ cies.keys ↔ ∃ q ∈ done_ ++ [r], q.cie = none ∧ q.start = k.val := fun k => by
        rw [isCies]
        constructor
        · rintro ⟨q,m,h⟩; exact ⟨q,List.mem_append_left _ m,h⟩
        · rintro ⟨q,m,h⟩
          rcases List.mem_append.mp m with m | m
          · exact ⟨q,m,h⟩
          · obtain rfl := List.mem_singleton.mp m
            rw [some_] at h; cases h.1
      have goes : ∀ (used1 : std.collections.hash.set.HashSet Std.Usize) (out1 : alloc.vec.Vec (core.ops.range.Range Std.U64)),
          ranges_loop.body inst d t (reader.ups ⟨data,at_,false,false⟩) records cies used out = ok (cont (reader.ups ⟨data,to_,false,false⟩,records1,cies,used1,out1)) →
          (∀ k : Std.Usize, k ∈ used1.keys ↔ uses (gone rs bad) (done_ ++ [r]) k.val = true) →
          List.Forall₂ isPair out1.val (((done_ ++ [r]).filter (gone rs bad)).map pair) →
          ∃ v, loop (fun (s : _ × _ × _ × _ × _) => ranges_loop.body inst d t s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2)
            (reader.ups ⟨data,at_,false,false⟩,records,cies,used,out) = ok v ∧ List.Forall₂ isPair v.val (answer (gone rs bad) (done_ ++ r :: rem)) := by
        intro used1 out1 body isUsed' held'
        obtain ⟨v,run,all_⟩ := ih to_ (done_ ++ [r]) (xs ++ [x]) records1 cies used1 out1 (by omega) same' isRecords' cies' isUsed' held' namesRest longRest
          (by rw [again]; exact order) (by rw [again]; exact room)
        rw [again] at all_
        exact ⟨v,(LoopRounds.more (y := (reader.ups ⟨data,to_,false,false⟩,records1,cies,used1,out1)) body).trans run,all_⟩
      have nonzero : ¬ x.id.val = 0 := by rw [isId]; exact header
      have both := And.intro (And.intro plus plus') (And.intro looked verdict)
      cases verdict_ : gone rs bad r with
      | false =>
        obtain ⟨b,used1,insert,isInsert⟩ := add used owner
        refine goes used1 out ?_ (fun k => ?_) (by simpa [verdict_] using held)
        · simp only [ranges_loop.body,reader.next,read,bind_ok,uncurry_apply_pair,Option.map,reader.format,isFormat,dwarf,Bool.false_eq_true,ite_false,push,reader.is_cie,nonzero,
            decide_false,reader.id_offset,reader.id,lift,sub,has,known,decide_true,ite_true,reader.body,cut_,enough,both,verdict_,insert]
        · rw [isInsert,isUsed]
          have : (k = owner) ↔ at_.val+4-id = k.val := ⟨fun h => by rw [h,isOwner],fun h => UScalar.eq_of_val_eq (by rw [isOwner,h])⟩
          simp [uses,some_,verdict_,this]
      | true =>
        have less := held.length_eq
        rw [List.length_map] at less
        have size : (done_.filter (gone rs bad)).length ≤ done_.length := List.length_filter_le _ _
        obtain ⟨z,stop,isStop,_⟩ := sameR.stop
        obtain ⟨out1,push',isOut⟩ := Straight.result (alloc.vec.Vec.push_spec out ({ start := UScalar.cast .U64 x.offset, «end» := UScalar.cast .U64 z } : core.ops.range.Range Std.U64)
          (by omega))
        refine goes used out1 ?_ (fun k => by rw [isUsed]; simp [uses,verdict_]) ?_
        · simp only [ranges_loop.body,reader.next,read,bind_ok,uncurry_apply_pair,Option.map,reader.format,isFormat,dwarf,Bool.false_eq_true,ite_false,push,reader.is_cie,nonzero,
            decide_false,reader.id_offset,reader.id,lift,sub,has,known,decide_true,ite_true,reader.body,cut_,enough,both,verdict_,reader.offset,reader.stop,stop,push']
        · rw [isOut,List.filter_append,List.map_append]
          refine List.rel_append held ?_
          simp only [List.filter_cons,verdict_,ite_true,List.filter_nil,List.map_cons,List.map_nil]
          exact .cons ⟨by rw [up64]; exact sameR.offset,by rw [up64]; exact isStop⟩ .nil

/-- Bald leaves a table that is in order as it is. -/
theorem in_order {t : bald_reloc_records.Relocations} {rs : List bald_elf_abi.Rela} (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val))
    (scratch : alloc.vec.Vec bald_elf_abi.Rela) : bald_reloc_records.Relocations.in_offset_order (σ := σ) t scratch = ok (t,scratch) := by
  obtain ⟨rows⟩ := table
  unfold bald_reloc_records.Relocations.in_offset_order
  cases t with
  | Full xs =>
    obtain rfl : xs.val = rs := rows
    obtain ⟨b,run,yes⟩ := core.slice.Slice.is_sorted_by_key.pairwise
      bald_reloc_records.Relocations.in_offset_order.closure.Insts.CoreOpsFunctionFnMutTupleShared0RelaU64 core.cmp.PartialOrdU64 xs () (·.r_offset)
      (fun a b => a.val ≤ b.val) (fun _ => rfl) (fun a b => by simp [core.cmp.impls.PartialOrdU64.le]) (fun _ _ _ => Nat.le_trans)
    have : b = true := yes.mpr sorted
    simp only [run,this,bind_ok,ite_true]
  | Compact xs =>
    have rows : List.Forall₂ (fun x y => x.decode = ok y) xs.val rs := rows
    obtain ⟨b,run,yes⟩ := core.slice.Slice.is_sorted_by_key.pairwise
      bald_reloc_records.Relocations.in_offset_order.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0CompactRelaU32 core.cmp.PartialOrdU32 xs () (·.offset)
      (fun a b => a.val ≤ b.val) (fun _ => rfl) (fun a b => by simp [core.cmp.impls.PartialOrdU32.le]) (fun _ _ _ => Nat.le_trans)
    have len := rows.length_eq
    have : b = true := yes.mpr (List.pairwise_iff_getElem.mpr fun i j hi hj lt => by
      have a := decoded (forall_at rows i hi (by omega))
      have b := decoded (forall_at rows j hj (by omega))
      rw [← a,← b]
      exact List.pairwise_iff_getElem.mp sorted i j _ _ lt)
    simp only [run,this,bind_ok,ite_true]

/-- **`ranges` returns the records that only belong to dropped code**, in order: the FDEs whose code address has a relocation that `bad` names, and the CIEs that
no other FDE uses. It returns nothing if there is no such FDE. `all` are the records that the Lean linker reads in the section. -/
theorem ranges_exact (reader : Reader σ) {D : Type} {inst : core.ops.function.Fn D (Std.Usize × Bool) Bool} {d : D} {t : bald_reloc_records.Relocations}
    {rs : List bald_elf_abi.Rela} (table : Table t rs) (sorted : rs.Pairwise (·.r_offset.val ≤ ·.r_offset.val)) {bad : bald_elf_abi.Rela → Bool}
    (asks : ∀ y ∈ rs, ranges.closure.Insts.CoreOpsFunctionFnOnceTupleRelaBool.call_once inst d y = ok (bad y))
    {c : SystemLink.Contribution} {data : Slice Std.U8} (is : c.data = LinkBytes.bytes data.val) (small : data.val.length < 2^32-16) {all : _root_.Array Record}
    (read : SystemLink.Frames.records c = .ok all) (long : ∀ r ∈ all, r.cie.isSome = true → 12 ≤ r.size) :
    ∃ v, ranges (σ := σ) inst data false t d = ok v ∧ List.Forall₂ isPair v.val (answer (gone rs bad) all.toList) := by
  obtain ⟨s,names⟩ := SystemLink.Frames.split read
  have few : 2*all.toList.length < Std.Usize.max := by
    have top : 2^32-1 ≤ Std.Usize.max := by scalar_tac
    rcases FrameFile.count s with h | h
    · rw [h]; simp only [List.length_nil]; omega
    · rw [is] at h
      have : (LinkBytes.bytes data.val).size = data.val.length := by simp
      omega
  obtain ⟨v,run,held⟩ := walk reader table sorted asks is small s 0#usize [] [] (alloc.vec.Vec.new _) ⟨[]⟩ ⟨[]⟩ (alloc.vec.Vec.new _) rfl .nil rfl
    (by simp) (by simp [uses]) .nil (fun r m o told => by
      obtain ⟨x,mx,a,b⟩ := names r (by simpa using m) o told
      exact .inr ⟨x,by simpa using mx,b,a⟩) (fun r m => long r (by simpa using m)) (by simpa using increasing s) (by simpa using few)
  refine ⟨v,?_,by simpa using held⟩
  unfold ranges
  simp only [in_order table sorted,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false,reader.records,_root_.bald_eh_frame_read.records,
    std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default]
  exact run

#print axioms at_exact
#print axioms ranges_exact
end FrameDead
