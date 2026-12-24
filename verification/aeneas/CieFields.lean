import ConvertNumber
import CfiWalk
import LeFields

/-! The parts of a CIE that say how its FDEs are encoded, for any valid record. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_rewrite CfiLeb CfiWalk
set_option linter.unusedSimpArgs false
namespace CieFields

abbrev Bytes := List Std.U8

/-- A whole LEB128 number. -/
def Leb (signed : Bool) (ds : Bytes) (n : Int) : Prop := bald_binary_read.decoded signed ds = (.number n,ds.length)

theorem longer {signed : Bool} {ds : Bytes} {n : Int} (h : Leb signed ds n) (r : Bytes) :
    bald_binary_read.decoded signed (ds ++ r) = (.number n,ds.length) := by
  unfold Leb at h
  rw [← h]
  unfold bald_binary_read.decoded at h ⊢
  simp only at h ⊢
  split at h
  · cases h
  rename_i long
  obtain ⟨count,last⟩ : min 10 (ds.findIdx (fun b => b.val < 128) + 1) = ds.length ∧
      ¬ 128 ≤ (ds.take (min 10 (ds.findIdx (fun b => b.val < 128) + 1))).getLast?.elim 0 (·.val) := by
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i last
        exact ⟨(Prod.mk.inj h).2,last⟩
  have found : ds.findIdx (fun b => b.val < 128) < ds.length := by
    by_contra none_
    rw [count,List.take_length] at last
    have big := List.findIdx_le_length (p := fun b : Std.U8 => decide (b.val < 128)) (xs := ds)
    have some_ : ds ≠ [] := by rintro rfl; simp at count
    refine last ?_
    rw [List.getLast?_eq_some_getLast some_]
    change 128 ≤ (ds.getLast some_).val
    by_contra low
    exact none_ (List.findIdx_lt_length.mpr ⟨_,List.getLast_mem some_,by simpa using low⟩)
  have there : (ds ++ r).findIdx (fun b => b.val < 128) = ds.findIdx (fun b => b.val < 128) := by
    rw [List.findIdx_append,ite_eq_left found]
  rw [there,count]
  simp

/-- These bytes are at this offset. -/
def Here (bytes : Slice Std.U8) (at_ : Std.Usize) (ds : Bytes) : Prop := ∃ r, bytes.val.drop at_.val = ds ++ r

theorem here_len {bytes : Slice Std.U8} {at_ : Std.Usize} {ds : Bytes} (h : Here bytes at_ ds) : ds.length ≤ bytes.val.length - at_.val := by
  obtain ⟨r,h⟩ := h
  have := congrArg List.length h
  simp only [List.length_drop,List.length_append] at this
  omega

theorem leb_at {bytes : Slice Std.U8} {at_ : Std.Usize} {ds : Bytes} {n : Int} (h : Here bytes at_ ds) (l : Leb false ds n) :
    ∃ v q, leb bytes at_ = ok (.Ok v,q) ∧ (v.val : Int) = n ∧ q.val = at_.val + ds.length := by
  obtain ⟨r,h⟩ := h
  obtain ⟨x,q,run,le,is⟩ := ConvertNumber.unsigned_exact bytes at_
  rw [h,longer l] at is
  cases x with
  | Err e => cases is
  | Ok v =>
    simp only [bald_binary_read.unsigned,Prod.mk.injEq,bald_binary_read.Outcome.number.injEq] at is
    refine ⟨v,q,?_,is.1.symm,by omega⟩
    unfold leb
    simp only [run,bind_ok,uncurry,ConvertNumber.carry,core.result.Result.map_err]

theorem align_at {bytes : Slice Std.U8} {at_ : Std.Usize} {ds : Bytes} {n : Int} (h : Here bytes at_ ds) (l : Leb true ds n) :
    ∃ v q, bald_eh_frame_read.augmentation.DataAlignment.read bytes at_ = ok (.Ok v,q) ∧ q.val = at_.val + ds.length := by
  obtain ⟨r,h⟩ := h
  obtain ⟨x,q,run,le,is⟩ := ConvertNumber.signed_exact bytes at_
  rw [h,longer l] at is
  cases x with
  | Err e => cases is
  | Ok v =>
    simp only [Prod.mk.injEq] at is
    refine ⟨v,q,?_,by omega⟩
    unfold bald_eh_frame_read.augmentation.DataAlignment.read
    simp only [run,bind_ok,uncurry,ConvertNumber.carry,core.result.Result.Insts.CoreOpsTry.branch]

theorem skip_at (bytes : Slice Std.U8) (at_ w : Std.Usize) (h : at_.val + w.val ≤ bytes.val.length) :
    ∃ z, skip bytes at_ w = ok (.Ok z) ∧ z.val = at_.val + w.val := by
  have top := bytes.property
  have add := Std.Usize.checked_add_bv_spec at_ w
  unfold skip
  cases c : Std.Usize.checked_add at_ w with
  | none =>
    rw [c] at add
    simp only at add
    omega
  | some z =>
    rw [c] at add
    simp only at add
    have fits : ¬ z > Slice.len bytes := by change ¬ (Slice.len bytes).val < z.val; rw [Slice.len_val]; change ¬ bytes.val.length < _; omega
    exact ⟨z,by simp only [c,lift,bind_ok,core.option.Option.ok_or,goes,fits,ite_false],add.2.1⟩

/-- The register is one byte in version 1 and a LEB128 number after. -/
def Register (v : Std.U8) (ds : Bytes) : Prop := if v = 1#u8 then ds.length = 1 else ∃ n, Leb false ds n

theorem factors_at {bytes : Slice Std.U8} {at_ : Std.Usize} {code align register : Bytes} {v : Std.U8} {c a : Int}
    (h : Here bytes at_ (code ++ (align ++ register))) (lc : Leb false code c) (la : Leb true align a) (lr : Register v register) :
    ∃ q, factors bytes at_ v = ok (.Ok q) ∧ q.val = at_.val + (code ++ (align ++ register)).length := by
  have len := here_len h
  obtain ⟨r,h⟩ := h
  obtain ⟨_,q1,run1,_,is1⟩ := leb_at (bytes := bytes) (at_ := at_) ⟨align ++ register ++ r,by rw [h]; simp⟩ lc
  have h1 : bytes.val.drop q1.val = align ++ (register ++ r) := by rw [is1,← List.drop_drop,h]; simp
  obtain ⟨_,q2,run2,is2⟩ := align_at (bytes := bytes) (at_ := q1) ⟨_,h1⟩ la
  have h2 : bytes.val.drop q2.val = register ++ r := by rw [is2,← List.drop_drop,h1]; simp
  unfold factors
  simp only [run1,run2,bind_ok,uncurry,goes,core.result.Result.map_err]
  simp only [List.length_append] at len ⊢
  by_cases one : v = 1#u8
  · rw [Register,ite_eq_left one] at lr
    obtain ⟨z,run,isz⟩ := skip_at bytes q2 1#usize (by change q2.val + 1 ≤ _; omega)
    have isz : z.val = q2.val + 1 := isz
    exact ⟨z,by simp only [one,ite_true,run],by omega⟩
  · rw [Register,ite_eq_right one] at lr
    obtain ⟨_,lr⟩ := lr
    obtain ⟨_,q3,run3,_,is3⟩ := leb_at (bytes := bytes) (at_ := q2) ⟨_,h2⟩ lr
    exact ⟨q3,by simp only [one,ite_false,run3,bind_ok,uncurry,goes],by omega⟩

/-- A pointer with this encoding. -/
def Pointer (word : Nat) (enc : Std.U8) (p : Bytes) : Prop :=
  let k := enc.val % 16
  (k = 0 ∨ k = 8) ∧ p.length = word ∨ (k = 2 ∨ k = 10) ∧ p.length = 2 ∨ (k = 3 ∨ k = 11) ∧ p.length = 4 ∨
    (k = 4 ∨ k = 12) ∧ p.length = 8 ∨ (k = 1 ∨ k = 9) ∧ ∃ n, Leb false p n

/-- A letter and its field: an encoding, or an encoding and a pointer, or nothing. -/
def Item (word : Nat) (i : Std.U8 × Bytes) : Prop :=
  (i.1 = 82#u8 ∨ i.1 = 76#u8) ∧ i.2.length = 1 ∨ i.1 = 80#u8 ∧ (∃ enc p, i.2 = enc :: p ∧ Pointer word enc p) ∨
    (i.1 = 83#u8 ∨ i.1 = 66#u8 ∨ i.1 = 71#u8) ∧ i.2 = []

theorem low (enc : Std.U8) : (enc &&& 15#u8).val = enc.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod enc.val 4

theorem encoded_at {bytes : Slice Std.U8} {at_ : Std.Usize} {p : Bytes} {enc : Std.U8} {word : Std.Usize} (h : Here bytes at_ p)
    (le : at_.val ≤ bytes.val.length) (is : Pointer word.val enc p) : ∃ q, encoded bytes at_ enc word = ok (.Ok q) ∧ q.val = at_.val + p.length := by
  have len := here_len h
  have m := low enc
  have pick (k : Std.U8) (e : enc.val % 16 = k.val) : enc &&& 15#u8 = k := UScalar.eq_of_val_eq (m.trans e)
  have go (w : Std.Usize) (e : p.length = w.val) : ∃ q, skip bytes at_ w = ok (.Ok q) ∧ q.val = at_.val + p.length := by
    rw [e]; exact skip_at bytes at_ w (by omega)
  have two : (2#usize : Std.Usize).val = 2 := by simp
  have four : (4#usize : Std.Usize).val = 4 := by simp
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  unfold encoded
  simp only [lift,bind_ok]
  rcases is with ⟨k | k,e⟩ | ⟨k | k,e⟩ | ⟨k | k,e⟩ | ⟨k | k,e⟩ | ⟨k | k,n,l⟩
  · rw [pick 0#u8 k]; exact go word e
  · rw [pick 8#u8 k]; exact go word e
  · rw [pick 2#u8 k]; exact go 2#usize (by omega)
  · rw [pick 10#u8 k]; exact go 2#usize (by omega)
  · rw [pick 3#u8 k]; exact go 4#usize (by omega)
  · rw [pick 11#u8 k]; exact go 4#usize (by omega)
  · rw [pick 4#u8 k]; exact go 8#usize (by omega)
  · rw [pick 12#u8 k]; exact go 8#usize (by omega)
  · rw [pick 1#u8 k]
    obtain ⟨_,q,run,_,isq⟩ := leb_at h l
    exact ⟨q,by simp only [run,bind_ok,uncurry,goes]; rfl,isq⟩
  · rw [pick 9#u8 k]
    obtain ⟨_,q,run,_,isq⟩ := leb_at h l
    exact ⟨q,by simp only [run,bind_ok,uncurry,goes]; rfl,isq⟩

/-- The offset and value of the last FDE encoding. -/
def last : Nat → Option (Nat × Std.U8) → List (Std.U8 × Bytes) → Option (Nat × Std.U8)
  | _,f,[] => f
  | o,f,i :: t => last (o + i.2.length) (if i.1 = 82#u8 then i.2.head?.map (o,·) else f) t

/-- What the loop holds of it. -/
def Held (f : Option (Nat × Std.U8)) (enc : Std.U8) (at_ : Option Std.Usize) : Prop :=
  f = at_.map fun o => (o.val,enc)

theorem data_at (bytes : Slice Std.U8) (letters : Slice Std.U8) (word : Std.Usize) (r : Bytes) :
    ∀ (items : List (Std.U8 × Bytes)) (i : Nat) (a : Std.Usize) (enc : Std.U8) (ea : Option Std.Usize) (f : Option (Nat × Std.U8)),
      letters.val.drop i = items.map (·.1) → i ≤ letters.val.length → bytes.val.drop a.val = items.flatMap (·.2) ++ r → a.val ≤ bytes.val.length →
      (∀ x ∈ items, Item word.val x) → Held f enc ea →
      ∃ z enc' ea', data_loop ⟨letters,i⟩ bytes a word enc ea = ok (.Ok (z,enc',ea')) ∧ z.val = a.val + (items.flatMap (·.2)).length ∧
        Held (last a.val f items) enc' ea' := by
  have top := bytes.property
  intro items
  induction items with
  | nil =>
    intro i a enc ea f names le _ _ _ held
    have full : ¬ i < letters.val.length := fun lt => by
      have := congrArg List.length names
      simp at this; omega
    refine ⟨a,enc,ea,?_,by simp,held⟩
    rw [data_loop,loop.eq_def]
    have stop : core.slice.iter.IteratorSliceIter.next ⟨letters,i⟩ = ok (none,⟨letters,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,full]
    simp only [data_loop.body,stop,bind_ok,uncurry]
  | cons x items ih =>
    intro i a enc ea f names le there ale valid held
    have lt : i < letters.val.length := by
      by_contra no
      rw [List.drop_eq_nil_of_le (by omega)] at names
      cases names
    rw [List.drop_eq_getElem_cons lt,List.map_cons,List.cons.injEq] at names
    obtain ⟨named,names⟩ := names
    have next : core.slice.iter.IteratorSliceIter.next ⟨letters,i⟩ = ok (some x.1,⟨letters,i + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      exact named
    rw [List.flatMap_cons,List.append_assoc] at there
    have size : x.2.length ≤ bytes.val.length - a.val := here_len ⟨_,there⟩
    -- After the field of this letter.
    have go (q : Std.Usize) (enc' : Std.U8) (ea' : Option Std.Usize) (isq : q.val = a.val + x.2.length)
        (body : data_loop.body bytes word ⟨letters,i⟩ a enc ea = ok (.cont (⟨letters,i + 1⟩,q,enc',ea')))
        (held' : Held (if x.1 = 82#u8 then x.2.head?.map (a.val,·) else f) enc' ea') :
        ∃ z enc' ea', data_loop ⟨letters,i⟩ bytes a word enc ea = ok (.Ok (z,enc',ea')) ∧ z.val = a.val + ((x :: items).flatMap (·.2)).length ∧
          Held (last a.val f (x :: items)) enc' ea' := by
      obtain ⟨z,e,u,run,isz,held''⟩ := ih (i + 1) q enc' ea' _ names (by omega) (by rw [isq,← List.drop_drop,there,List.drop_left]) (by omega)
        (fun y hy => valid y (List.mem_cons_of_mem _ hy)) held'
      refine ⟨z,e,u,?_,by rw [List.flatMap_cons,List.length_append]; omega,by rw [last,← isq]; exact held''⟩
      rw [data_loop,again (y := (⟨letters,i + 1⟩,q,enc',ea')) body]
      exact run
    have byte (b : Std.U8) (t : Bytes) (e : x.2 = b :: t) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) bytes a = ok (some b) := by
      have : bytes.val[a.val]? = some b := by rw [← List.head?_drop,there,e]; rfl
      simp [core.slice.Slice.get,core.slice.index.Usize.get,this]
    have item := valid x List.mem_cons_self
    obtain ⟨l,d⟩ := x
    simp only at next named there size go byte item
    rcases item with ⟨rfl | rfl,one⟩ | ⟨rfl,b,p,rfl,isp⟩ | ⟨rfl | rfl | rfl,rfl⟩
    · obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp one
      obtain ⟨q,add,wadd,isq⟩ := Straight.plusSize a 1#usize (by change a.val + 1 ≤ _; simp only [List.length_singleton] at size; omega)
      refine go q b (some a) isq ?_ rfl
      unfold data_loop.body
      simp only [next,byte b [] rfl,bind_ok,uncurry,core.option.Option.ok_or,goes,add,wadd,lift]
      rfl
    · obtain ⟨q,run,isq⟩ := skip_at bytes a 1#usize (by change a.val + 1 ≤ _; have : d.length = 1 := one; omega)
      refine go q enc ea (by have : d.length = 1 := one; rw [this]; exact isq) ?_ (by rw [ite_eq_right (by decide)]; exact held)
      unfold data_loop.body
      simp only [next,run,bind_ok,uncurry,goes]
      rfl
    · obtain ⟨q,add,wadd,isq⟩ := Straight.plusSize a 1#usize (by change a.val + 1 ≤ _; simp only [List.length_cons] at size; omega)
      have isq : q.val = a.val + 1 := isq
      simp only [List.length_cons] at size
      obtain ⟨z,run,isz⟩ := encoded_at (bytes := bytes) (at_ := q) ⟨items.flatMap (·.2) ++ r,by rw [isq,← List.drop_drop,there]; rfl⟩ (by omega) isp
      refine go z enc ea (by simp only [List.length_cons]; omega) ?_ (by rw [ite_eq_right (by decide)]; exact held)
      unfold data_loop.body
      simp only [next,byte b p rfl,run,bind_ok,uncurry,core.option.Option.ok_or,goes,add,wadd,lift]
      rfl
    all_goals
      refine go a enc ea (by simp) ?_ (by rw [ite_eq_right (by decide)]; exact held)
      unfold data_loop.body
      simp only [next,bind_ok,uncurry]
      rfl

#print axioms factors_at

end CieFields
