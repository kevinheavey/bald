import PeExtractQueue

/-! The tables of Bald's queue for `lld-link` (`bald_pe_extract_selection`): which names are defined or referenced, and which library
member is offered for each. Each function is read backwards: if it returns, it did what the theorem says. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
-- Arithmetic is checked or wraps, depending on the build.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bits of a name. Names beyond the table have none. -/
def bits (v : List Std.U8) (id : Nat) : Nat := ((v[id]?).map (·.val)).getD 0

theorem bind_ok {α β : Type} {m : Result α} {k : α → Result β} {r : β} :
    (Aeneas.Std.bind m k = ok r) ↔ ∃ x, m = ok x ∧ k x = ok r := by
  cases m with
  | ret x => rw [Std.bind_ok]; simp
  | vis i c => rw [Std.bind_vis]; simp
  | div => rw [Std.bind_div]; simp

theorem same {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem index_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i y at_
    cases same h
    exact at_

theorem index_mut_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.Usize.index_mut,Slice.index_mut_usize] at h
  obtain ⟨⟨y,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨z,at_,got⟩ := bind_ok.mp got
  cases same got
  cases same h
  refine ⟨?_,fun w => Slice.set_val_eq ..⟩
  simp only [Slice.index_usize] at at_
  split at at_
  · simp at at_
  · rename_i seen; cases same at_; exact seen

theorem is_defined_ok {s : bald_archive_extract.IdState} {id : Std.Usize} {b : Bool}
    (h : bald_archive_extract.IdState.is_defined s id = ok b) : b = decide (bits s.bits.val id.val &&& 1 ≠ 0) := by
  simp only [bald_archive_extract.IdState.is_defined,core.slice.Slice.get,core.slice.index.Usize.get,core.option.Option.is_some_and,
    bald_archive_extract.IdState.is_defined.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U8Bool.call_once,alloc.vec.Vec.deref] at h
  unfold bits
  cases at_ : s.bits.val[id.val]? with
  | none => simp_all
  | some x =>
    simp [at_,bald_archive_extract.DEFINED] at h
    obtain ⟨i,one,h⟩ := bind_ok.mp h
    simp only [core.ops.bit.BitAndSharedU8.bitand] at one
    cases same one
    cases same h
    have zero : ∀ y : Std.U8, (y != 0#u8) = decide (y.val ≠ 0) := fun y => by
      by_cases h : y = 0#u8
      · subst h; rfl
      · have : y.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
        simp [h,this]
    rw [zero]
    simp [UScalar.val_and]

/-- The bit is set in place. -/
theorem set_bit {BIT : Std.U8} {v w : alloc.vec.Vec Std.U8} {id : Std.Usize} {r : core.result.Result Bool anyhow.Error}
    (h : (do
      let previous ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) v id
      let (i1, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v id
      let i2 ← lift (i1 ||| BIT)
      let i3 ← lift (previous &&& BIT)
      ok (core.result.Result.Ok (decide (i3 = 0#u8)), index_mut_back i2)) = ok (r, w)) :
    bits w.val id.val = bits v.val id.val ||| BIT.val ∧ ∀ a, a ≠ id.val → bits w.val a = bits v.val a := by
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨⟨x,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨at_,put_⟩ := index_mut_vec got
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same h
  have small := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨?_,fun a ne => ?_⟩
  · simp only [bits,put_,at_,List.getElem?_set_self small,Option.map_some,Option.getD_some]
    exact UScalar.val_or ..
  · simp [bits,put_,List.getElem?_set_ne (Ne.symm ne)]
/-- A table that grows has no bits for the new names. -/
theorem grown_bits (l : List Std.U8) {n : Nat} (more : l.length ≤ n) (a : Nat) : bits (l.resize n 0#u8) a = bits l a := by
  have : l.resize n 0#u8 = l ++ List.replicate (n-l.length) 0#u8 := by simp [List.resize,List.take_of_length_le more]
  unfold bits
  rw [this,List.getElem?_append]
  split
  · rfl
  · rename_i out
    rw [List.getElem?_eq_none (by omega : l.length ≤ a),List.getElem?_replicate]
    split <;> rfl

theorem mark_ok {BIT : Std.U8} {v w : alloc.vec.Vec Std.U8} {id : Std.Usize} {b : Bool}
    (h : bald_archive_extract.mark BIT v id = ok (.Ok b,w)) :
    bits w.val id.val = bits v.val id.val ||| BIT.val ∧ ∀ a, a ≠ id.val → bits w.val a = bits v.val a := by
  unfold bald_archive_extract.mark at h
  simp only [core.option.Option.Insts.AnyhowContextTNever.context,alloc.vec.Vec.try_reserve] at h
  split at h
  · rename_i long
    obtain ⟨o,add,h⟩ := bind_ok.mp h
    cases same add
    cases sum : Usize.checked_add id 1#usize with
    | none => simp [sum,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at h
    | some val =>
      simp only [sum,core.result.Result.Insts.CoreOpsTry.branch,Std.bind_ok] at h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,go,h⟩ := bind_ok.mp h
      cases same go
      obtain ⟨grown,resize,h⟩ := bind_ok.mp h
      have is : grown.val = v.val.resize val 0#u8 := by
        unfold alloc.vec.Vec.resize at resize
        split at resize
        · cases same resize; simp
        · obtain ⟨_,c,resize⟩ := bind_ok.mp resize
          cases same c; cases same resize; simp
      have more : v.val.length ≤ val.val := by
        have : val.val = id.val + 1 := by
          have := Usize.checked_add_bv_spec id 1#usize
          rw [sum] at this; simpa using this.2.1
        have : v.val.length ≤ id.val := by simpa using long
        omega
      obtain ⟨one,others⟩ := set_bit h
      rw [is] at one others
      exact ⟨by rw [one,grown_bits _ more],fun a ne => by rw [others a ne,grown_bits _ more]⟩
  · exact set_bit h

/-! ## Which member a library offers for a name -/

theorem settled_val : bald_pe_extract_level.providers.SETTLED = ok (0x8000000000000000#u64) := by
  unfold bald_pe_extract_level.providers.SETTLED; rfl
theorem spilled_val : bald_pe_extract_level.providers.SPILLED = ok (0x4000000000000000#u64) := by
  unfold bald_pe_extract_level.providers.SPILLED; rfl
theorem none_val : bald_pe_extract_level.providers.NONE = ok (0x7fffffffffffffff#u64) := by
  unfold bald_pe_extract_level.providers.NONE
  rw [settled_val,Std.bind_ok]
  rfl

theorem not_zero (y : Std.U64) : (y != 0#u64) = decide (y.val ≠ 0) := by
  by_cases h : y = 0#u64
  · subst h; rfl
  · have : y.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    simp [h,this]

theorem settled_bit {p : bald_pe_extract_level.providers.Providers} {id : Std.Usize} {b : Bool}
    (h : bald_pe_extract_level.providers.Providers.settled p id = ok b) :
    ∃ w, p.words.val[id.val]? = some w ∧ b = decide (w.val &&& 2^63 ≠ 0) := by
  unfold bald_pe_extract_level.providers.Providers.settled at h
  obtain ⟨w,at_,h⟩ := bind_ok.mp h
  rw [settled_val,Std.bind_ok] at h
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  cases same h
  refine ⟨w,index_vec at_,?_⟩
  rw [not_zero,UScalar.val_and]; rfl

/-- The member that a word stands for. -/
def member (spilled : List (Std.Usize × Std.U64)) (w : Nat) : Option (Nat × Nat) :=
  let w := w &&& (2^63-1)
  if w = 2^63-1 then none
  else if w &&& 2^62 ≠ 0 then (spilled[w &&& (2^62-1)]?).map fun m => (m.1.val,m.2.val)
  else some (w >>> 43,w &&& (2^43-1))

theorem index_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  simp only [Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i seen; cases same h; exact seen

-- Shifts are checked or wrap, depending on the build.
theorem shr43 {x y : Std.U64} (h : (x >>> 43#u32 : Result Std.U64) = ok y) : y.val = x.val >>> 43 := by
  have e : (x >>> 43#u32 : Result Std.U64) = ok ⟨x.bv >>> 43⟩ := rfl
  rw [e] at h
  cases same h
  exact BitVec.toNat_ushiftRight ..

theorem shr43_wraps {x y : Std.U64} (h : lift (Std.U64.wrapping_shr x 43#u32) = ok y) : y.val = x.val >>> 43 := by
  cases same h
  exact BitVec.toNat_ushiftRight ..

theorem unpack_ok (wide : System.Platform.numBits = 64) {spilled : Slice (Std.Usize × Std.U64)} {w : Std.U64} {o : Option (Std.Usize × Std.U64)}
    (h : bald_pe_extract_level.providers.unpack spilled w = ok o) : o.map (fun m => (m.1.val,m.2.val)) = member spilled.val w.val := by
  unfold bald_pe_extract_level.providers.unpack at h
  simp only [settled_val,none_val,spilled_val,Std.bind_ok,lift] at h
  have low : (w &&& ~~~0x8000000000000000#u64).val = w.val &&& (2^63-1) := by
    rw [UScalar.val_and]; congr 1
  have cast : ∀ x : Std.U64, (UScalar.cast .Usize x).val = x.val := fun x => by
    rw [UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have : x.val < 2^64 := by simpa using x.hBounds
    simpa [UScalarTy.numBits,wide] using this
  unfold member
  dsimp only
  rw [← low]
  have clear : (w &&& ~~~0x8000000000000000#u64).val &&& (2^63-1) = (w &&& ~~~0x8000000000000000#u64).val := by
    rw [low,Nat.and_assoc,Nat.and_self]
  generalize w &&& ~~~0x8000000000000000#u64 = x at h clear ⊢
  split at h
  · rename_i e
    cases same h
    rw [e,ite_eq_left (by rfl)]; rfl
  · rename_i ne
    rw [ite_eq_right (fun e : x.val = 2^63-1 => ne (UScalar.eq_of_val_eq e))]
    rw [not_zero,UScalar.val_and] at h
    split at h
    · rename_i sp
      rw [ite_eq_left (by simpa using sp)]
      obtain ⟨m,at_,h⟩ := bind_ok.mp h
      cases same h
      have at_ := index_slice at_
      rw [cast,UScalar.val_and] at at_
      rw [show x.val &&& (2^62-1) = x.val &&& (~~~0x4000000000000000#u64 : Std.U64).val from ?_,at_]
      rw [← clear,Nat.and_assoc,Nat.and_assoc]
      congr 1
    · rename_i sp
      rw [ite_eq_right (by simpa using sp)]
      have by_ : bald_pe_extract_level.providers.OFFSET_BITS = 43#u32 := by unfold bald_pe_extract_level.providers.OFFSET_BITS; rfl
      rw [by_] at h
      obtain ⟨y,shift,rfl⟩ : ∃ y : Std.U64, y.val = x.val >>> 43 ∧ o = some (UScalar.cast .Usize y,x &&& 0x7ffffffffff#u64) := by
        first
        | exact ⟨_,shr43_wraps rfl,(same h).symm⟩
        | obtain ⟨y,shift,h⟩ := bind_ok.mp h
          obtain ⟨_,e,h⟩ := bind_ok.mp h
          cases same e
          obtain ⟨_,e,h⟩ := bind_ok.mp h
          cases same e
          exact ⟨y,shr43 shift,(same h).symm⟩
      simp only [Option.map_some,cast,shift,UScalar.val_and]
      rfl
open bald_pe_extract_level.providers (Providers)

/-- The word of a name. One beyond the table is offered by nobody. -/
def word (p : Providers) (id : Nat) : Nat := ((p.words.val[id]?).map (·.val)).getD (2^63-1)

def offers (p : Providers) (id : Nat) : Option (Nat × Nat) := member p.spilled.val (word p id)
def settledAt (p : Providers) (id : Nat) : Bool := decide (word p id &&& 2^63 ≠ 0)

theorem provider_ok (wide : System.Platform.numBits = 64) {p : Providers} {id : Std.Usize} {o}
    (h : Providers.provider p id = ok o) : o.map (fun m => (m.1.val,m.2.val)) = offers p id.val := by
  unfold Providers.provider at h
  dsimp only at h
  obtain ⟨x,got,h⟩ := bind_ok.mp h
  have got : p.words.val[id.val]? = x := by
    simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref] using got
  obtain ⟨cf,branch,h⟩ := bind_ok.mp h
  unfold offers word
  rw [got]
  cases x with
  | none =>
    cases same branch
    cases same h
    simp [member]
  | some w =>
    cases same branch
    have := unpack_ok wide (spilled := p.spilled.deref) h
    simpa [alloc.vec.Vec.deref] using this

/-- What a longer table says of a name. -/
theorem grow_ok {p q : Providers} {n : Std.Usize} (h : Providers.grow_to p n = ok q) :
    q.spilled = p.spilled ∧ (∀ id, word q id = word p id) ∧ n.val ≤ q.words.val.length := by
  unfold Providers.grow_to at h
  dsimp only at h
  split at h
  · rename_i more
    rw [none_val,Std.bind_ok] at h
    obtain ⟨v,resize,h⟩ := bind_ok.mp h
    cases same h
    have more : p.words.val.length < n.val := by simpa using more
    have is : v.val = p.words.val ++ List.replicate (n.val-p.words.val.length) 0x7fffffffffffffff#u64 := by
      unfold alloc.vec.Vec.resize at resize
      split at resize
      · rename_i less; simp at less; omega
      · obtain ⟨_,c,resize⟩ := bind_ok.mp resize
        cases same c; cases same resize
        simp [List.resize,List.take_of_length_le (le_of_lt more)]
    refine ⟨rfl,fun id => ?_,by simp [is]; omega⟩
    simp only [word,is,List.getElem?_append]
    split
    · rfl
    · rename_i out
      rw [List.getElem?_eq_none (by omega : p.words.val.length ≤ id),List.getElem?_replicate]
      split <;> rfl
  · rename_i less
    cases same h
    exact ⟨rfl,fun _ => rfl,by simpa using less⟩

theorem settle_ok {p q : Providers} {id : Std.Usize} (h : Providers.settle p id = ok q) :
    q.spilled = p.spilled ∧ word q id.val = word p id.val ||| 2^63 ∧ ∀ a, a ≠ id.val → word q a = word p a := by
  unfold Providers.settle at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨g,grow,h⟩ := bind_ok.mp h
  obtain ⟨same_,words,_⟩ := grow_ok grow
  obtain ⟨⟨x,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨at_,put_⟩ := index_mut_vec got
  obtain ⟨m,e,h⟩ := bind_ok.mp h
  rw [settled_val] at e
  cases same e
  obtain ⟨_,e,h⟩ := bind_ok.mp h
  cases same e
  cases same h
  have small := (List.getElem?_eq_some_iff.mp at_).1
  refine ⟨same_,?_,fun a ne => ?_⟩
  · rw [← words]
    simp only [word,put_,at_,List.getElem?_set_self small,Option.map_some,Option.getD_some]
    exact UScalar.val_or ..
  · rw [← words]
    simp [word,put_,List.getElem?_set_ne (Ne.symm ne)]

/-- Settling a name doesn't change which member a library offers for it. -/
theorem settle_offers {p q : Providers} {id : Std.Usize} (h : Providers.settle p id = ok q) :
    (∀ a, offers q a = offers p a) ∧ ∀ a, settledAt q a = (decide (a = id.val) || settledAt p a) := by
  obtain ⟨s,here,others⟩ := settle_ok h
  refine ⟨fun a => ?_,fun a => ?_⟩
  · by_cases e : a = id.val
    · subst e
      have hidden : (word p id.val ||| 2^63) &&& (2^63-1) = word p id.val &&& (2^63-1) := by
        rw [Nat.and_or_distrib_right,show (2^63 : Nat) &&& (2^63-1) = 0 from rfl,Nat.or_zero]
      simp only [offers,s,here,member,hidden]
    · simp only [offers,s,others a e]
  · by_cases e : a = id.val
    · subst e
      have : (word p id.val ||| 2^63) &&& 2^63 = 2^63 := by
        apply Nat.eq_of_testBit_eq
        intro i
        simp only [Nat.testBit_and,Nat.testBit_or]
        cases (word p id.val).testBit i <;> cases (2^63 : Nat).testBit i <;> rfl
      simp only [settledAt,here,this]
      simp
    · simp [settledAt,others a e,e]
end PeQueueRust
