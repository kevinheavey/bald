import ResolveShards
import ScatteredNames
import Straight
import IndexedList

/-! The first pass gives each global symbol of a file to the shard of its name. Each shard gets its symbols in the order of the
file, and an occurrence tells the hash and length of its name. Bald stores the numbers of names in the occurrences later. This
is about links without `--wrap`. -/
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
open Aeneas Aeneas.Std Result
open bald_resolve_names (Scattered before base base_next Intervals)
namespace bald_resolve_shards
open bald_resolve_occ (Occ OccName OccNameLength)
open bald_input_facts.member (GsymMeta)

private theorem opened {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all
private theorem level {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem top : OccNameLength.KEYED = ok (⟨0x80000000#32⟩ : Std.U32) := by unfold OccNameLength.KEYED; rfl
private theorem marker : OccNameLength.WRAPPED = ok (⟨0x7fffffff#32⟩ : Std.U32) := by unfold OccNameLength.WRAPPED; rfl

private theorem top_bit (i : Nat) (h : i < 32) : (0x80000000#32).getLsbD i = decide (i = 31) := by interval_cases i <;> rfl

private theorem masks (x : BitVec 32) (low : x.toNat < 2^31) :
    x &&& 0x80000000#32 = 0#32 ∧ (x ||| 0x80000000#32) &&& 0x80000000#32 = 0x80000000#32 ∧
      x &&& ~~~0x80000000#32 = x ∧ (x ||| 0x80000000#32) &&& ~~~0x80000000#32 = x := by
  have high : x[31] = false := by
    rw [← BitVec.getLsbD_eq_getElem,BitVec.getLsbD,Nat.testBit_lt_two_pow low]
  refine ⟨?_,?_,?_,?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i h
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,top_bit i h,h,decide_true,Bool.true_and,BitVec.getLsbD_zero]
    by_cases e : i = 31
    · subst e; simp [high]
    · simp [e]

private theorem picked {α : Type} (syms : List α) (first : Nat) (p : α → Bool) (none_ : ∀ i x, syms[i]? = some x → i < first → p x = false) :
    ((List.range (syms.length - first)).filter fun i => (syms[first+i]?).any p).map (first + ·) = (syms.indexed.filter fun x => p x.2).map Prod.fst := by
  have rises (ys : List Nat) (up : ys.Pairwise (· < ·)) : ys.Nodup := up.imp fun h => by omega
  have one : (((List.range (syms.length - first)).filter fun i => (syms[first+i]?).any p).map (first + ·)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range.imp fun h => by omega).filter _
  have two : ((syms.indexed.filter fun x => p x.2).map Prod.fst).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine List.Pairwise.filter _ ?_
    rw [← List.pairwise_map (f := Prod.fst) (R := (· < ·)),List.indexed_map_fst]
    exact List.pairwise_lt_range
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h h' => absurd h (by omega)) one two ?_
  refine (List.perm_ext_iff_of_nodup (rises _ one) (rises _ two)).mpr fun n => ?_
  simp only [List.mem_map,List.mem_filter,List.mem_range]
  constructor
  · rintro ⟨i,⟨_,yes⟩,rfl⟩
    obtain ⟨x,at_,px⟩ := (Option.any_eq_true _ _).mp yes
    exact ⟨(first+i,x),⟨List.mk_mem_indexed_iff_getElem?.mpr at_,px⟩,rfl⟩
  · rintro ⟨⟨n,x⟩,⟨mem,px⟩,rfl⟩
    have at_ := List.mk_mem_indexed_iff_getElem?.mp mem
    have low : first ≤ n := by
      by_contra no
      have := none_ n x at_ (by omega)
      simp only at px; rw [this] at px; cases px
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨n-first,⟨by omega,by rw [show first + (n-first) = n by omega,at_]; exact px⟩,by dsimp only; omega⟩

/-- An occurrence tells what was stored in it. No length is the mark of a name that `--wrap` changed. The first pass checks this
(`original_lengths_fit`). -/
theorem original_reads {sym len : Std.U32} {c : Std.U64} {keyed : Bool} {o : Occ} (less : len.val < 2147483647) (ran : Occ.original sym len c keyed = ok o) :
    o.sym = sym ∧ Occ.keyed o = ok keyed ∧ Occ.name o = ok (.Original (UScalar.cast .Usize len) c) := by
  have low : len.bv.toNat < 2^31 := Nat.lt_trans less (by decide)
  obtain ⟨m1,m2,m3,m4⟩ := masks len.bv low
  unfold Occ.original at ran
  -- Without overflow checks there are no debug assertions either.
  have ran : (do
      let n ← OccNameLength.new len keyed
      let a ← core.sync.atomic.AtomicU64Align8U64.new c
      ok (⟨sym,n,a⟩ : Occ)) = ok o := by
    first
      | exact ran
      | (rw [marker,bind_ok] at ran; obtain ⟨_,_,ran⟩ := opened ran; exact ran)
  obtain ⟨n,made,ran⟩ := opened ran
  obtain ⟨a,atom,ran⟩ := opened ran
  unfold OccNameLength.new at made
  have made : (do
      let k ← if keyed then OccNameLength.KEYED else ok 0#u32
      let j ← lift (len ||| k)
      ok j) = ok n := by
    first
      | exact made
      | (rw [marker,bind_ok] at made; obtain ⟨_,_,made⟩ := opened made; exact made)
  rw [top] at made
  obtain ⟨k,flag,made⟩ := opened made
  obtain ⟨j,join,made⟩ := opened made
  have atom := level atom
  subst atom
  have ran := level ran
  subst ran
  have made := level made
  subst made
  have join := level join
  have bits : k.bv = if keyed then 0x80000000#32 else 0#32 := by cases keyed <;> (rw [← level flag]; rfl)
  have n_ : j.bv = len.bv ||| k.bv := by rw [← join]; rfl
  have off : (j &&& ~~~(⟨0x80000000#32⟩ : Std.U32)) = len := by
    refine UScalar.eq_of_val_eq ?_
    change ((show BitVec 32 from j.bv) &&& ~~~0x80000000#32).toNat = len.bv.toNat
    rw [show (show BitVec 32 from j.bv) = len.bv ||| k.bv from n_,bits]; cases keyed
    · rw [ite_eq_right (by simp),BitVec.or_zero,m3]
    · rw [ite_eq_left rfl,m4]
  have on : (j &&& (⟨0x80000000#32⟩ : Std.U32)).bv = if keyed then 0x80000000#32 else 0#32 := by
    change (show BitVec 32 from j.bv) &&& 0x80000000#32 = _
    rw [show (show BitVec 32 from j.bv) = len.bv ||| k.bv from n_,bits]; cases keyed
    · rw [ite_eq_right (by simp),BitVec.or_zero,m1]
    · rw [ite_eq_left rfl,m2]
  refine ⟨rfl,?_,?_⟩
  · unfold Occ.keyed
    simp only [top,bind_ok,lift]
    rw [ok.injEq]
    cases keyed
    · have : (j &&& (⟨0x80000000#32⟩ : Std.U32)) = 0#u32 := UScalar.eq_of_val_eq (by change BitVec.toNat _ = _; rw [on]; rfl)
      rw [this]; rfl
    · rw [bne_iff_ne]
      intro h
      rw [h] at on
      exact absurd (congrArg BitVec.toNat on) (by decide)
  · unfold Occ.name OccNameLength.original_len
    simp only [top,marker,bind_ok,lift]
    rw [off]
    have ne : len ≠ (⟨0x7fffffff#32⟩ : Std.U32) := fun h => by rw [h] at less; exact absurd less (by decide)
    rw [ite_eq_right ne]
    simp only [core.sync.atomic.AtomicU64Align8U64.load,bind_ok]

theorem shard_mod {h : Std.U64} {s : Std.Usize} (ran : bald_resolve_types.shard_of_hash h = ok s) : s.val = h.val % 16 := by
  unfold bald_resolve_types.shard_of_hash at ran
  obtain ⟨x,cast,ran⟩ := opened ran
  obtain ⟨y,less,ran⟩ := opened ran
  have n_ : bald_resolve_types.NSHARDS.val = 16 := by unfold bald_resolve_types.NSHARDS; rfl
  have y_ : y.val = 15 := by
    obtain ⟨z,run,wrap,is⟩ := Straight.minusSize bald_resolve_types.NSHARDS 1#usize (by rw [n_]; decide)
    first
      | rw [level (less.symm.trans run),is,n_]; rfl
      | rw [← level less,wrap,is,n_]; rfl
  rw [← level ran,← level cast]
  have : ((UScalar.cast .Usize h : Std.Usize) &&& y).val = (UScalar.cast .Usize h : Std.Usize).val &&& y.val := by simp
  rw [this,y_,show (15 : Nat) = 2^4 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod,UScalar.cast_val_eq]
  exact Nat.mod_mod_of_dvd _ (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide)

variable {σ : Type} [Foreign σ] {K : Type} {keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32}

/-- The reader of a file, as the loops of ScatteredNames take it. The two translations have a copy each of the trait. -/
noncomputable def shared (keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32) :
    _root_.bald_resolve_names.scatter.Rows (FileRows (σ := σ) K) Occ where
  counted := FileRows.Insts.Bald_resolve_namesScatterRowsOcc.counted keys
  next r i := do
    let (w,r') ← FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next keys r i
    ok (⟨w.shard,w.slot,w.entry⟩,r')

/-- What a shard gets for a global symbol with this metadata, which is symbol `sym` of the file. -/
structure Tells (m : GsymMeta) (sym : Nat) (w : _root_.bald_resolve_names.scatter.Row Occ) : Prop where
  shard : w.shard.val = m.h.val % 16
  sym : w.entry.sym.val = sym
  name_ : Occ.name w.entry = ok (.Original (UScalar.cast .Usize m.len) m.c)
  /-- The slot of a name holds its key, if it has one. -/
  keyed : Occ.keyed w.entry = ok (decide (w.slot ≠ 0#u32))

theorem next_tells {r r' : FileRows (σ := σ) K} {i : Std.Usize} {w} (ran : (shared keys).next r i = ok (w,r')) (few : r.first.val + i.val < 2^32)
    (lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647) :
    r' = r ∧ ∃ m, r.metas.val[i.val]? = some m ∧ Tells m (r.first.val + i.val) w := by
  obtain ⟨⟨w1,r1⟩,ran,eq⟩ := opened ran
  cases level eq
  unfold FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next at ran
  obtain ⟨m,read,ran⟩ := opened ran
  obtain ⟨n,wide,ran⟩ := opened ran
  obtain ⟨key,_,ran⟩ := opened ran
  obtain ⟨w2,row,ran⟩ := opened ran
  cases level ran
  have there : r.metas.val[i.val]? = some m := by
    unfold Slice.index_usize at read
    split at read
    · cases show False by simp at read
    · rename_i y there; rw [← level read]; exact there
  refine ⟨rfl,m,there,?_⟩
  have made {keyed : Bool} {o : Occ}
      (ran : RowsFileRowsOcc.next.closure.Insts.CoreOpsFunctionFnTupleBoolOcc.call keys (r.first,i,m) keyed = ok o) :
      o.sym.val = r.first.val + i.val ∧ Occ.keyed o = ok keyed ∧ Occ.name o = ok (.Original (UScalar.cast .Usize m.len) m.c) := by
    unfold RowsFileRowsOcc.next.closure.Insts.CoreOpsFunctionFnTupleBoolOcc.call at ran
    obtain ⟨s,add,ran⟩ := opened ran
    obtain ⟨t,narrow,ran⟩ := opened ran
    obtain ⟨sym_,rest⟩ := original_reads (lens m (List.mem_of_getElem? there)) ran
    refine ⟨?_,rest⟩
    have sum : s.val = r.first.val + i.val := by
      obtain ⟨z,run,wrap,is⟩ := Straight.plusSize r.first i (by scalar_tac)
      first
        | rw [level (add.symm.trans run),is]
        | rw [← level add,wrap,is]
    rw [sym_,← level narrow,UScalar.cast_val_eq,sum]
    exact Nat.mod_eq_of_lt (by simpa using few)
  unfold keyed_row at row
  obtain ⟨u,shard,row⟩ := opened row
  split at row
  · obtain ⟨o,entry,row⟩ := opened row
    obtain ⟨sym_,keyed_,name_⟩ := made entry
    rw [← level row]
    exact ⟨shard_mod shard,sym_,name_,by rw [keyed_]; simp⟩
  · obtain ⟨slot,encoded,row⟩ := opened row
    obtain ⟨o,entry,row⟩ := opened row
    obtain ⟨sym_,keyed_,name_⟩ := made entry
    rw [← level row]
    refine ⟨shard_mod shard,sym_,name_,?_⟩
    have : slot ≠ 0#u32 := by
      unfold encode_key at encoded
      rw [show bald_resolve_occ.KEYED = ok (⟨0x80000000#32⟩ : Std.U32) by unfold bald_resolve_occ.KEYED; rfl,bind_ok] at encoded
      intro none_
      have bits := congrArg UScalar.bv (level encoded)
      rw [none_] at bits
      have bit := congrArg (fun x : BitVec 32 => x.getLsbD 31) (show (show BitVec 32 from key.bv) ||| 0x80000000#32 = 0#32 from bits)
      simp at bit
    rw [keyed_]; simp [this]

/-- The entry of a name. -/
noncomputable def rowOf (keys : core.ops.function.Fn K ((Option Std.Usize) × (Std.U64 × Std.U64 × Std.Usize)) Std.U32) (r : FileRows (σ := σ) K) (i : Nat) :
    _root_.bald_resolve_names.scatter.Row Occ :=
  match ((shared keys).next r ⟨BitVec.ofNat _ i⟩).match with
  | .ok (w,_) => w
  | _ => ⟨0#usize,0#u32,⟨0#u32,0#u32,(0#u64,id)⟩⟩

/-- The reader keeps the laws of ScatteredNames. -/
theorem file_rows (r : FileRows (σ := σ) K) (few : r.first.val + r.metas.val.length < 2^32)
    (lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647) :
    Scattered (shared keys) (r.metas.val.map (·.h.val % 16)) (fun i => (rowOf keys r i).entry) (fun i => (rowOf keys r i).slot)
      (fun i => ∃ m, r.metas.val[i]? = some m ∧ Tells m (r.first.val + i) (rowOf keys r i)) (· = r) where
  counted := by
    intro r0 i s r' is ran
    subst is
    change FileRows.Insts.Bald_resolve_namesScatterRowsOcc.counted keys r0 i = _ at ran
    unfold FileRows.Insts.Bald_resolve_namesScatterRowsOcc.counted at ran
    obtain ⟨m,read,ran⟩ := opened ran
    obtain ⟨t,count,ran⟩ := opened ran
    cases level ran
    refine ⟨?_,rfl⟩
    rw [List.getElem?_map,show r0.metas.val[i.val]? = some m by
      unfold Slice.index_usize at read
      split at read
      · cases show False by simp at read
      · rename_i y there; rw [← level read]; exact there]
    unfold FileRows.count at count
    obtain ⟨u,shard,count⟩ := opened count
    have : u = s := by
      split at count
      · exact level count
      · obtain ⟨_,_,count⟩ := opened count; exact level count
    rw [Option.map_some,← this,shard_mod shard]
  next := by
    intro r0 i w r' is ran
    subst is
    have same : (⟨BitVec.ofNat _ i.val⟩ : Std.Usize) = i := UScalar.eq_of_val_eq (by change (BitVec.ofNat _ i.bv.toNat).toNat = _; simp)
    have here : ∃ m, r0.metas.val[i.val]? = some m := by
      obtain ⟨⟨_,_⟩,ran,_⟩ := opened ran
      unfold FileRows.Insts.Bald_resolve_namesScatterRowsOcc.next at ran
      obtain ⟨m,read,_⟩ := opened ran
      unfold Slice.index_usize at read
      split at read
      · cases show False by simp at read
      · exact ⟨_,by assumption⟩
    obtain ⟨_,at_⟩ := here
    obtain ⟨rfl,m,at_,tells⟩ := next_tells ran (by have := (List.getElem?_eq_some_iff.mp at_).1; omega) lens
    have row : rowOf keys r' i.val = w := by simp only [rowOf,same,ran]; rfl
    exact ⟨by rw [List.getElem?_map,at_,Option.map_some,tells.shard],by rw [row],by rw [row],⟨m,at_,by rw [row]; exact tells⟩,rfl⟩

/-- The order on each shard holds for a subrange of a shared batch as well. -/
theorem shard_lists_at {α : Type} {r : FileRows (σ := σ) K} (few : r.first.val + r.metas.val.length < 2^32)
    (lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647) {syms : List α} {global : α → Bool} {route : α → Nat}
    (metas : List.Forall₂ (fun m s => m.h.val % 16 = route s) r.metas.val (syms.drop r.first.val))
    (split : ∀ i x, syms[i]? = some x → (global x = true ↔ r.first.val ≤ i))
    {origin : Nat → Nat} (ranges : Intervals (r.metas.val.map (·.h.val % 16)) origin)
    {offsets : Std.Array Std.U32 17#usize} (starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧ x.val = origin s)
    {sorted : Slice Occ} {slots : Slice Std.U32} {out} (ran : _root_.bald_resolve_names.scatter.scatter (shared keys) r r.metas.len offsets sorted slots = ok out) (s : Nat) :
    let l := r.metas.val.map (·.h.val % 16)
    (List.range' (origin s) (before l s l.length)).map (fun p => (out.2.2.1.val[p]?).map (·.sym.val)) =
      ((syms.indexed.filter fun x => global x.2 && route x.2 == s).map Prod.fst).map some := by
  intro l
  have small : ∀ t ∈ l, t < 16 := fun t mem => by obtain ⟨m,_,rfl⟩ := List.mem_map.mp mem; exact Nat.mod_lt _ (by decide)
  have len : l.length = r.metas.val.length := by simp [l]
  obtain ⟨entries,_,_,_,good⟩ := bald_resolve_names.scatteredAt ranges (file_rows (keys := keys) r few lens) small (by change _ = l.length; rw [len]; simp) starts rfl ran
  have at_ (i : Nat) (h : l[i]? = some s) : (out.2.2.1.val[origin s + before l s i]?).map (·.sym.val) = some (r.first.val + i) := by
    rw [entries i s h,Option.map_some]
    obtain ⟨_,_,tells⟩ := good i (List.getElem?_eq_some_iff.mp h).1
    rw [tells.sym]
  rw [bald_resolve_names.listedAt (row := fun p => (out.2.2.1.val[p]?).map (·.sym.val)) (f := fun i => some (r.first.val + i)) s (origin s) at_,
    ← picked syms r.first.val (fun x => global x && route x == s) (fun i x h lt => by
      have := (split i x h).not.mpr (by omega)
      simp [this]),List.map_map]
  have size : l.length = syms.length - r.first.val := by rw [len,metas.length_eq,List.length_drop]
  rw [size]
  congr 1
  refine List.filter_congr fun i mem => ?_
  have lt := List.mem_range.mp mem
  have hs : i < (syms.drop r.first.val).length := by rw [List.length_drop]; exact lt
  have hm : i < r.metas.val.length := by omega
  have same := (List.forall₂_iff_get.mp metas).2 i hm hs
  have there : syms[r.first.val+i]? = some (syms[r.first.val+i]'(by omega)) := List.getElem?_eq_getElem _
  have g := (split _ _ there).mpr (by omega)
  simp only [List.get_eq_getElem,List.getElem_drop] at same
  rw [there,Option.any_some,g,Bool.true_and,List.getElem?_map,List.getElem?_eq_getElem hm,Option.map_some,same]
  rfl

/-- After the first pass, shard `s` has the global symbols whose names belong to it, in the order of the file. `syms` are the
symbols of the file, `global` says which are global, and `route` gives the shard of a name. The parser keeps the shard with the
name (`Indexed` in BaldStage). -/
theorem shard_lists {α : Type} {r : FileRows (σ := σ) K} (few : r.first.val + r.metas.val.length < 2^32)
    (lens : ∀ m ∈ r.metas.val, m.len.val < 2147483647) {syms : List α} {global : α → Bool} {route : α → Nat}
    (metas : List.Forall₂ (fun m s => m.h.val % 16 = route s) r.metas.val (syms.drop r.first.val))
    (split : ∀ i x, syms[i]? = some x → (global x = true ↔ r.first.val ≤ i))
    {offsets : Std.Array Std.U32 17#usize} (starts : ∀ s ≤ 16, ∃ x, offsets.val[s]? = some x ∧ x.val = base (r.metas.val.map (·.h.val % 16)) s)
    {sorted : Slice Occ} {slots : Slice Std.U32} {out} (ran : _root_.bald_resolve_names.scatter.scatter (shared keys) r r.metas.len offsets sorted slots = ok out) (s : Nat) :
    let l := r.metas.val.map (·.h.val % 16)
    (List.range' (base l s) (base l (s+1) - base l s)).map (fun p => (out.2.2.1.val[p]?).map (·.sym.val)) =
      ((syms.indexed.filter fun x => global x.2 && route x.2 == s).map Prod.fst).map some := by
  intro l
  have bound : l.length < 2^32 := by simp only [l,List.length_map]; omega
  rw [base_next,Nat.add_sub_cancel_left]
  exact shard_lists_at few lens metas split (Intervals.adjacent bound) starts ran s

/-! ## The occurrences when names get their numbers -/

/-- The numbering reads the hash and length of a name from its occurrence, and leaves out a name with a key. -/
theorem identity_reads {s : ShardSymbols} {at_ : Std.Usize} {w : _root_.bald_resolve_names.scatter.Row Occ} {m : GsymMeta} {sym : Nat}
    (tells : Tells m sym w) (here : s.occurrences.val[at_.val]? = some w.entry) :
    ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.identity s at_ = ok (if w.slot = 0#u32 then some (m.c,m.len) else none) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
  obtain ⟨o,run,eq⟩ := Straight.result (Slice.index_usize_spec s.occurrences at_ lt)
  rw [is] at eq
  unfold ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.identity
  rw [run,bind_ok,eq,tells.keyed,bind_ok]
  by_cases zero : w.slot = 0#u32
  · have back : (UScalar.cast .U32 (UScalar.cast .Usize m.len : Std.Usize) : Std.U32) = m.len := by
      refine UScalar.eq_of_val_eq ?_
      rw [UScalar.cast_val_eq,UScalar.cast_val_eq]
      have := m.len.hBounds
      simp only [UScalarTy.numBits] at this ⊢
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
    simp only [zero,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,ite_true,tells.name_,bind_ok,lift,back]
  · simp [zero]

/-- The numbering goes through the shard's part of a file, or through nothing if all names of the file there have keys. -/
theorem enter_reads {s s' : ShardSymbols} {f : Std.Usize} {r} (small : s.shard.val < 16) (ran : ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter s f = ok (r,s')) :
    (∃ k, s.unkeyed.val[f.val]? = some k ∧ k.val.testBit s.shard.val = false ∧ r = (0#usize,0#usize) ∧ s' = s) ∨
    ∃ occs offsets low high, s.per_file.val[f.val]? = some (occs,offsets) ∧ offsets.1.val[s.shard.val]? = some low ∧ offsets.2.val[s.shard.val]? = some high ∧
      r.1.val = 0 ∧ r.2.val = high.val - low.val ∧ s'.occurrences.val = (occs.val.drop low.val).take (high.val - low.val) ∧ s'.shard = s.shard ∧
      s'.per_file = s.per_file ∧ s'.unkeyed = s.unkeyed := by
  have at_ {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (read : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
    unfold Slice.index_usize at read
    split at read
    · cases show False by simp at read
    · rename_i y there; rw [← level read]; exact there
  have at' {v : Std.Array Std.U32 17#usize} {i : Std.Usize} {x} (read : Array.index_usize v i = ok x) : v.val[i.val]? = some x := by
    unfold Array.index_usize at read
    split at read
    · cases show False by simp at read
    · rename_i y there; rw [← level read]; exact there
  unfold ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter at ran
  obtain ⟨_,_,ran⟩ := opened ran
  obtain ⟨k,read,ran⟩ := opened ran
  obtain ⟨bit,shift,ran⟩ := opened ran
  obtain ⟨both,meet,ran⟩ := opened ran
  have meet := level meet
  split at ran
  · rename_i zero
    have ran := level ran
    refine .inl ⟨k,at_ read,?_,by simpa using (congrArg Prod.fst ran).symm,by simpa using (congrArg Prod.snd ran).symm⟩
    have one := (bald_resolve_names.mark small (by first | exact .inl shift | exact .inr shift) s.shard.val).mpr rfl
    have none_ : (k &&& bit).val.testBit s.shard.val = false := by rw [meet,zero]; simp
    have and_ : (k &&& bit).val = k.val &&& bit.val := by simp
    rw [and_,Nat.testBit_and,one,Bool.and_true] at none_
    exact none_
  · refine .inr ?_
    obtain ⟨⟨occs,offsets⟩,file,ran⟩ := opened ran
    simp only at ran
    obtain ⟨low,first,ran⟩ := opened ran
    obtain ⟨low',wide,ran⟩ := opened ran
    obtain ⟨high,last,ran⟩ := opened ran
    obtain ⟨high',wide',ran⟩ := opened ran
    obtain ⟨part,cut,ran⟩ := opened ran
    have ran := level ran
    have up {x : Std.U32} : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.hBounds (by simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]))
    have low_ : low'.val = low.val := by rw [← level wide]; exact up
    have high_ : high'.val = high.val := by rw [← level wide']; exact up
    change core.slice.index.SliceIndexRangeUsizeSlice.index _ _ = _ at cut
    unfold core.slice.index.SliceIndexRangeUsizeSlice.index at cut
    split at cut
    · rename_i fits
      have part_ : part.val = (occs.val.drop low.val).take (high.val - low.val) := by
        rw [← level cut]; simp [List.slice,low_,high_]
      have order : low.val ≤ high.val ∧ high.val ≤ occs.val.length := by
        rw [← low_,← high_]; exact ⟨fits.1,fits.2⟩
      cases ran
      refine ⟨occs,offsets,low,high,at_ file,at' first,at' last,rfl,?_,part_,rfl,rfl,rfl⟩
      change part.val.length = _
      rw [part_,List.length_take,List.length_drop]; omega
    · simp at cut

#print axioms identity_reads
#print axioms enter_reads
#print axioms original_reads
#print axioms file_rows
#print axioms shard_lists_at
#print axioms shard_lists
end bald_resolve_shards
