import Straight
import RelocScanX8664
import LinkTlsForms

/-! Which x86-64 thread-local accesses the relocation scan recognizes: the
code sequences that the reference linker rewrites, and no others. Such an
access needs no GOT slot in a static executable. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false

namespace Scan.Forms

abbrev nats (s : Slice Std.U8) : List Nat := s.val.map (·.val)

/-- The `n` bytes before a position, and those after a four-byte field there. -/
def before (l : List Nat) (p n : Nat) : List Nat := if n ≤ p then (l.drop (p-n)).take n else []
def after (l : List Nat) (p n : Nat) : List Nat := (l.drop (p+4)).take n

/-- The rewritten code lies inside the section. -/
def Fits (size p : Nat) (f : Form) : Prop := f.back ≤ p ∧ p - f.back + f.code.length ≤ size

instance (size p f) : Decidable (Fits size p f) := inferInstanceAs (Decidable (_ ∧ _))

theorem size (s : Slice Std.U8) : (nats s).length = s.val.length := List.length_map ..

theorem most (s : Slice Std.U8) : s.val.length ≤ Std.Usize.max := s.property

theorem get (s : Slice Std.U8) (i : Std.Usize) (lt : i.val < s.val.length) :
    ∃ b, Slice.index_usize s i = ok b ∧ (nats s)[i.val]? = some b.val := by
  obtain ⟨b,run,is⟩ := Straight.result (Slice.index_usize_spec s i lt)
  refine ⟨b,run,?_⟩
  rw [List.getElem?_map,is]
  simp [lt]

/-- Cut out the bytes from `i` to `j`. -/
theorem cut (s : Slice Std.U8) (i j : Std.Usize) (le : i.val ≤ j.val) (fits : j.val ≤ s.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := i, «end» := j } = ok t ∧ nats t = ((nats s).drop i.val).take (j.val - i.val) := by
  have order : i ≤ j ∧ j ≤ s.length := ⟨le,fits⟩
  refine ⟨.from (s.val.slice i.val j.val) (by scalar_tac),?_,?_⟩
  · simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index,order,and_self,ite_true]
  · simp [nats,List.slice,List.map_drop,List.map_take]

theorem all_same (xs ys : List Std.U8) (same : xs.length = ys.length) :
    List.allM (m := Result) (fun x => core.cmp.PartialEqU8.eq x.1 x.2) (xs.zip ys) = ok (decide (xs.map (·.val) = ys.map (·.val))) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases same
  | cons x xs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      have ih := ih ys (by simpa using same)
      have one : core.cmp.PartialEqU8.eq x y = ok (decide (x = y)) := rfl
      rw [List.zip_cons_cons,List.allM,one,bind_tc_ok]
      simp only [List.map_cons,List.cons.injEq]
      by_cases h : x = y
      · subst h
        simp only [decide_true,ih,true_and]
      · have ne : ¬x.val = y.val := fun e => h ((UScalar.eq_equiv _ _).mpr e)
        simp only [h,decide_false,ne,false_and]
        rfl

theorem eq_exact {n} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (nats s = a.val.map (·.val))) := by
  unfold core.array.equality.SliceArray.eq
  split
  · rename_i h
    exact all_same _ _ h
  · rename_i h
    have : nats s ≠ a.val.map (·.val) := fun e => h (by simpa using congrArg List.length e)
    simp [this]

theorem ne_exact {n} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SliceArray.ne core.cmp.PartialEqU8 s a = ok (decide (nats s ≠ a.val.map (·.val))) := by
  simp [core.array.equality.SliceArray.ne,eq_exact]

theorem shared_exact {n} (s : Slice Std.U8) (a : Std.Array Std.U8 n) :
    core.array.equality.SharedSliceArray.eq core.cmp.PartialEqU8 s a = ok (decide (nats s = a.val.map (·.val))) :=
  eq_exact s a

/-- Bytes at known places. -/
theorem taken (l : List Nat) (p n : Nat) (fits : p + n ≤ l.length) :
    (l.drop p).take n = (List.range n).map fun k => (l[p+k]?).getD 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h _
    simp only [List.length_take,List.length_drop] at h
    simp [List.getElem?_eq_getElem (show p+i < l.length by omega)]

/-- The byte at each place of a section, or zero beyond its end. -/
def byte (s : Slice Std.U8) (p : Nat) : Nat := ((nats s)[p]?).getD 0

theorem single (s : Slice Std.U8) (i : Std.Usize) (lt : i.val < s.val.length) :
    ∃ b : Std.U8, Slice.index_usize s i = ok b ∧ b.val = byte s i.val := by
  obtain ⟨b,run,is⟩ := get s i lt
  exact ⟨b,run,by simp [byte,is]⟩

theorem pieces (s : Slice Std.U8) (i j : Std.Usize) (p n : Nat) (from_ : i.val = p) (to_ : j.val = p + n)
    (fits : p + n ≤ s.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s
      { start := i, «end» := j } = ok t ∧ nats t = (List.range n).map fun k => byte s (p + k) := by
  obtain ⟨t,run,is⟩ := cut s i j (by omega) (by omega)
  refine ⟨t,run,?_⟩
  rw [is,taken _ _ _ (by rw [size]; omega),from_,to_,Nat.add_sub_cancel_left]
  rfl

theorem before_bytes (s : Slice Std.U8) (p n : Nat) (le : n ≤ p) (fits : p ≤ s.val.length) :
    before (nats s) p n = (List.range n).map fun k => byte s (p - n + k) := by
  rw [before,ite_eq_left le,taken _ _ _ (by rw [size]; omega)]
  rfl

/-- The call after a general- or local-dynamic `lea` in the large code model. -/
def Large (s : Slice Std.U8) (p : Nat) : Prop :=
  p + 19 ≤ s.val.length ∧ byte s (p+4) = 0x48 ∧ byte s (p+5) = 0xb8 ∧ (byte s (p+14) = 0x48 ∨ byte s (p+14) = 0x4c) ∧
    byte s (p+15) = 1 ∧ byte s (p+16) &&& 0xc7 = 0xc0 ∧ byte s (p+17) = 0xff ∧ byte s (p+18) = 0xd0

instance (s p) : Decidable (Large s p) := by unfold Large; infer_instance

theorem rexes (b : Std.U8) : (match b with | 72#uscalar => ok true | 76#uscalar => ok true | _ => ok false : Result Bool) =
    ok (decide (b.val = 0x48 ∨ b.val = 0x4c)) := by
  split
  · rfl
  · rfl
  · rename_i a c
    have a : ¬b.val = 0x48 := fun e => a ((UScalar.eq_equiv _ _).mpr e)
    have c : ¬b.val = 0x4c := fun e => c ((UScalar.eq_equiv _ _).mpr e)
    simp [a,c]

theorem rex_then {β : Type} (b : Std.U8) (f : Bool → Result β) :
    (do let r ← (match b with | 72#uscalar => ok true | 76#uscalar => ok true | _ => ok false : Result Bool); f r) =
      f (decide (b.val = 0x48 ∨ b.val = 0x4c)) := by
  rw [rexes]
  simp only [bind_ok,bind_tc_ok]

theorem large_exact (s : Slice Std.U8) (off : Std.Usize) (inside : off.val ≤ s.val.length)
    (room : s.val.length + 32 ≤ Std.Usize.max) : large_model_call s off = ok (decide (Large s off.val)) := by
  have at_ (n : Nat) (small : n ≤ 32) (k : Std.Usize) (is : k.val = n) : ∃ z, off + k = ok z ∧
      Std.Usize.wrapping_add off k = z ∧ z.val = off.val + n := by
    obtain ⟨z,a,b,c⟩ := Straight.plusSize off k (by omega)
    exact ⟨z,a,b,by omega⟩
  obtain ⟨e,r19,w19,v19⟩ := at_ 19 (by decide) 19#usize rfl
  obtain ⟨a4,r4,w4,v4⟩ := at_ 4 (by decide) 4#usize rfl
  obtain ⟨a6,r6,w6,v6⟩ := at_ 6 (by decide) 6#usize rfl
  obtain ⟨a14,r14,w14,v14⟩ := at_ 14 (by decide) 14#usize rfl
  obtain ⟨a15,r15,w15,v15⟩ := at_ 15 (by decide) 15#usize rfl
  obtain ⟨a16,r16,w16,v16⟩ := at_ 16 (by decide) 16#usize rfl
  obtain ⟨a17,r17,w17,v17⟩ := at_ 17 (by decide) 17#usize rfl
  unfold large_model_call
  simp only [r19,w19,r4,w4,r6,w6,r14,w14,r15,w15,r16,w16,r17,w17,lift,bind_ok,bind_tc_ok]
  have le : e ≤ Slice.len s ↔ off.val + 19 ≤ s.val.length := by rw [← v19]; exact Iff.rfl
  by_cases fits : off.val + 19 ≤ s.val.length
  swap
  · have no : ¬Large s off.val := fun h => fits h.1
    simp only [le,fits,ite_false,no,decide_false]
  obtain ⟨t,rt,vt⟩ := pieces s a4 a6 (off.val+4) 2 v4 v6 (by omega)
  obtain ⟨b14,q14,u14⟩ := single s a14 (by omega)
  obtain ⟨b15,q15,u15⟩ := single s a15 (by omega)
  obtain ⟨b16,q16,u16⟩ := single s a16 (by omega)
  obtain ⟨t',rt',vt'⟩ := pieces s a17 e (off.val+17) 2 v17 v19 (by omega)
  rw [v14] at u14
  rw [v15] at u15
  rw [v16] at u16
  have two : (List.range 2) = [0,1] := rfl
  simp only [le,fits,ite_true,rt,rt',q14,q15,q16,eq_exact,bind_ok,bind_tc_ok,vt,vt',lift,two,List.map_cons,List.map_nil]
  have one : b15 = 1#u8 ↔ byte s (off.val+15) = 1 := by rw [← u15]; exact UScalar.eq_equiv _ _
  have modrm : (b16 &&& 199#u8) = 192#u8 ↔ byte s (off.val+16) &&& 0xc7 = 0xc0 := by
    rw [← u16,UScalar.eq_equiv,UScalar.val_and]; exact Iff.rfl
  simp only [one,modrm,bind_ok,bind_tc_ok]
  unfold Large
  simp only [fits,true_and]
  have first : (decide ([byte s (off.val + 4 + 0),byte s (off.val + 4 + 1)] = [72,184]) = true) ↔
      byte s (off.val+4) = 0x48 ∧ byte s (off.val+5) = 0xb8 := by simp
  have last : ([byte s (off.val + 17 + 0),byte s (off.val + 17 + 1)] = [255,208]) ↔
      byte s (off.val+17) = 0xff ∧ byte s (off.val+18) = 0xd0 := by simp
  change (if decide ([byte s (off.val + 4 + 0),byte s (off.val + 4 + 1)] = [72,184]) = true then _ else _) = _
  rw [if_congr first rfl rfl]
  split
  case isFalse h => simp only [ok.injEq]; exact (decide_eq_false fun all => h ⟨all.1,all.2.1⟩).symm
  rename_i a
  refine (rex_then b14 _).trans ?_
  simp only [u14]
  split
  case isFalse h => simp only [ok.injEq]; exact (decide_eq_false fun all => h (decide_eq_true all.2.2.1)).symm
  rename_i b
  split
  case isFalse h => simp only [ok.injEq]; exact (decide_eq_false fun all => h all.2.2.2.1).symm
  rename_i c
  split
  case isFalse h => simp only [ok.injEq]; exact (decide_eq_false fun all => h all.2.2.2.2.1).symm
  rename_i d
  change ok (decide ([byte s (off.val + 17 + 0),byte s (off.val + 17 + 1)] = [255,208])) = _
  simp only [ok.injEq,decide_eq_decide]
  exact last.trans ⟨fun h => ⟨a.1,a.2,of_decide_eq_true b,c,d,h⟩,fun h => h.2.2.2.2.2⟩

theorem after_bytes (s : Slice Std.U8) (p n : Nat) (fits : p + 4 + n ≤ s.val.length) :
    after (nats s) p n = (List.range n).map fun k => byte s (p + 4 + k) := by
  rw [after,taken _ _ _ (by rw [size]; omega)]
  rfl

theorem large_after (s : Slice Std.U8) (p : Nat) : largeCall (after (nats s) p 15) = decide (Large s p) := by
  by_cases fits : p + 19 ≤ s.val.length
  · rw [after_bytes s p 15 (by omega),Bool.eq_iff_iff,decide_eq_true_iff]
    simp only [show List.range 15 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14] from rfl,List.map_cons,List.map_nil,Nat.add_assoc,
      Nat.reduceAdd,Large,fits,true_and]
    generalize byte s (p+4) = a
    generalize byte s (p+5) = b
    generalize byte s (p+14) = c
    generalize byte s (p+15) = d
    generalize byte s (p+16) = e
    generalize byte s (p+17) = f
    generalize byte s (p+18) = g
    unfold largeCall
    split
    · rename_i h
      simp only [List.cons.injEq] at h
      obtain ⟨rfl,rfl,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,rfl,_⟩ := h
      simp
    · rename_i h
      constructor
      · intro no; cases no
      · rintro ⟨rfl,rfl,_,rfl,_,rfl,rfl⟩
        exact (h _ _ _ _ _ _ _ _ _ _ _ rfl).elim
  · have no : ¬Large s p := fun h => fits h.1
    rw [decide_eq_false no]
    have short : (after (nats s) p 15).length < 15 := by
      simp only [after,List.length_take,List.length_drop,size]
      omega
    unfold largeCall
    split
    · rename_i h
      rw [h] at short
      simp only [List.length_cons] at short
      omega
    · rfl

/-- The small code model: a prefix, the `lea` and one of two calls. -/
def Small (s : Slice Std.U8) (p : Nat) : Prop :=
  4 ≤ p ∧ p + 12 ≤ s.val.length ∧ byte s (p-4) = 0x66 ∧ byte s (p-3) = 0x48 ∧ byte s (p-2) = 0x8d ∧ byte s (p-1) = 0x3d ∧
    byte s (p+4) = 0x66 ∧ ((byte s (p+5) = 0x66 ∧ byte s (p+6) = 0x48 ∧ byte s (p+7) = 0xe8) ∨
      (byte s (p+5) = 0x48 ∧ byte s (p+6) = 0xff ∧ byte s (p+7) = 0x15))

def Wide (s : Slice Std.U8) (p : Nat) : Prop :=
  3 ≤ p ∧ byte s (p-3) = 0x48 ∧ byte s (p-2) = 0x8d ∧ byte s (p-1) = 0x3d ∧ Large s p

instance (s p) : Decidable (Small s p) := by unfold Small; infer_instance
instance (s p) : Decidable (Wide s p) := by unfold Wide; infer_instance

/-- The general-dynamic access at this field, if its rewritten code fits. -/
def gd (l : List Nat) (p : Nat) : Option (Form × Callee) :=
  ((gdForm (before l p 4) (after l p 15)).or (gdForm (before l p 3) (after l p 15))).filter fun x => Fits l.length p x.1

def gdKind (x : Form × Callee) : GdForm := if x.2 = largeCallee then .Large else .Small

theorem before_four (s : Slice Std.U8) (p : Nat) (fits : p ≤ s.val.length) : before (nats s) p 4 =
    if 4 ≤ p then [byte s (p-4),byte s (p-3),byte s (p-2),byte s (p-1)] else [] := by
  split
  · rename_i h
    rw [before_bytes s p 4 h fits]
    simp only [show List.range 4 = [0,1,2,3] from rfl,List.map_cons,List.map_nil,Nat.add_zero,
      show p-4+1 = p-3 by omega,show p-4+2 = p-2 by omega,show p-4+3 = p-1 by omega]
  · rename_i h
    simp [before,h]

theorem before_three (s : Slice Std.U8) (p : Nat) (fits : p ≤ s.val.length) : before (nats s) p 3 =
    if 3 ≤ p then [byte s (p-3),byte s (p-2),byte s (p-1)] else [] := by
  split
  · rename_i h
    rw [before_bytes s p 3 h fits]
    simp only [show List.range 3 = [0,1,2] from rfl,List.map_cons,List.map_nil,Nat.add_zero,
      show p-3+1 = p-2 by omega,show p-3+2 = p-1 by omega]
  · rename_i h
    simp [before,h]

theorem after_start (s : Slice Std.U8) (p : Nat) (fits : p + 8 ≤ s.val.length) :
    (after (nats s) p 15).take 4 = [byte s (p+4),byte s (p+5),byte s (p+6),byte s (p+7)] := by
  have : (after (nats s) p 15).take 4 = after (nats s) p 4 := by simp [after,List.take_take]
  rw [this,after_bytes s p 4 (by omega)]
  simp [show List.range 4 = [0,1,2,3] from rfl,Nat.add_assoc]

/-- The bytes before an access end with its `lea`. -/
theorem drop_lea (a b c d : Nat) : [a,b,c,d].drop ([a,b,c,d].length - 3) = [b,c,d] := rfl

theorem gd_exact (s : Slice Std.U8) (p : Nat) (fits : p ≤ s.val.length) : (gd (nats s) p).map gdKind =
    if Small s p then some .Small else if Wide s p then some .Large else none := by
  by_cases three : 3 ≤ p
  swap
  · have a : ¬Small s p := fun h => by have := h.1; omega
    have b : ¬Wide s p := fun h => three h.1
    have c : ¬4 ≤ p := by omega
    unfold gd gdForm
    rw [before_four s p fits,before_three s p fits,ite_eq_right c,ite_eq_right three]
    simp [a,b]
  by_cases room : p + 12 ≤ s.val.length
  swap
  · have a : ¬Small s p := fun h => room h.2.1
    have large : ¬Large s p := fun h => by have := h.1; omega
    have b : ¬Wide s p := fun h => large h.2.2.2.2
    rw [ite_eq_right a,ite_eq_right b]
    have small (x) (h : gdForm (before (nats s) p 4) (after (nats s) p 15) = some x ∨
        gdForm (before (nats s) p 3) (after (nats s) p 15) = some x) : ¬Fits (nats s).length p x.1 := by
      have : x.1 = ⟨4,loadTP ++ addOffset,some 12⟩ := by
        unfold gdForm at h
        rw [large_after,decide_eq_false large] at h
        simp only [Bool.and_false,Bool.false_eq_true,ite_false] at h
        grind
      rw [this,Fits,size]
      simp only [loadTP,addOffset,List.length_append,List.length_cons,List.length_nil]
      omega
    unfold gd
    rw [Option.map_eq_none_iff,Option.filter_eq_none_iff]
    intro x h
    simp only [decide_eq_true_eq]
    apply small
    rcases Option.or_eq_some_iff.mp h with h | h
    · exact .inl h
    · exact .inr h.2
  · unfold gd gdForm
    rw [before_four s p fits,before_three s p fits,large_after,after_start s p (by omega),ite_eq_left three,size]
    have fitSmall : 4 ≤ p → Fits s.val.length p ⟨4,loadTP ++ addOffset,some 12⟩ := by
      intro h
      rw [Fits]
      simp only [loadTP,addOffset,List.length_append,List.length_cons,List.length_nil]
      omega
    have fitLarge : Large s p → Fits s.val.length p ⟨3,loadTP ++ addOffset ++ [0x66,0x0f,0x1f,0x44,0,0],some 12⟩ := by
      intro h
      have := h.1
      rw [Fits]
      simp only [loadTP,addOffset,List.length_append,List.length_cons,List.length_nil]
      omega
    have lea3 : [byte s (p-3),byte s (p-2),byte s (p-1)].drop ([byte s (p-3),byte s (p-2),byte s (p-1)].length - 3) =
        [byte s (p-3),byte s (p-2),byte s (p-1)] := rfl
    have never (x : Nat) : ¬([] : List Nat) = [x] := nofun
    dsimp only
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,lea3]
    by_cases four : 4 ≤ p
    · simp only [four,ite_true,List.cons.injEq,and_true,drop_lea,never,and_false,false_and,ite_false]
      by_cases small : Small s p
      · rw [ite_eq_left small]
        obtain ⟨_,_,a,b,c,d,e,⟨f,g,h⟩ | ⟨f,g,h⟩⟩ := small
        · simp [a,b,c,d,e,f,g,h,fitSmall four,gdKind,largeCallee]
        · simp [a,b,c,d,e,f,g,h,fitSmall four,gdKind,largeCallee]
      · rw [ite_eq_right small]
        have one : ¬((byte s (p-4) = 102 ∧ byte s (p-3) = 72 ∧ byte s (p-2) = 141 ∧ byte s (p-1) = 61) ∧
            byte s (p+4) = 102 ∧ byte s (p+5) = 102 ∧ byte s (p+6) = 72 ∧ byte s (p+7) = 232) :=
          fun ⟨⟨a,b,c,d⟩,e,f,g,h⟩ => small ⟨four,room,a,b,c,d,e,.inl ⟨f,g,h⟩⟩
        have two : ¬((byte s (p-4) = 102 ∧ byte s (p-3) = 72 ∧ byte s (p-2) = 141 ∧ byte s (p-1) = 61) ∧
            byte s (p+4) = 102 ∧ byte s (p+5) = 72 ∧ byte s (p+6) = 255 ∧ byte s (p+7) = 21) :=
          fun ⟨⟨a,b,c,d⟩,e,f,g,h⟩ => small ⟨four,room,a,b,c,d,e,.inr ⟨f,g,h⟩⟩
        rw [ite_eq_right one,ite_eq_right two]
        by_cases wide : Wide s p
        · obtain ⟨_,a,b,c,large⟩ := wide
          simpa [a,b,c,large,gdKind,Wide,three] using fitLarge large
        · have no : ¬((byte s (p-3) = 72 ∧ byte s (p-2) = 141 ∧ byte s (p-1) = 61) ∧ Large s p) :=
            fun ⟨⟨a,b,c⟩,large⟩ => wide ⟨three,a,b,c,large⟩
          simp [no,wide]
    · have small : ¬Small s p := fun h => four h.1
      have none_ (a b c d : Nat) : ¬([] : List Nat) = [a,b,c,d] := nofun
      have none_' (a b c : Nat) : ¬(([] : List Nat).drop (([] : List Nat).length - 3)) = [a,b,c] := nofun
      simp only [four,ite_false,List.cons.injEq,and_true,never,and_false,false_and,small,none_,none_']
      by_cases wide : Wide s p
      · obtain ⟨_,a,b,c,large⟩ := wide
        simpa [a,b,c,large,gdKind,Wide,three] using fitLarge large
      · have no : ¬((byte s (p-3) = 72 ∧ byte s (p-2) = 141 ∧ byte s (p-1) = 61) ∧ Large s p) :=
          fun ⟨⟨a,b,c⟩,large⟩ => wide ⟨three,a,b,c,large⟩
        simp [no,wide]

/-- Literal bytes of the translation. -/
theorem lits (b : Std.U8) (n : Std.U8) : (b = n) ↔ b.val = n.val := UScalar.eq_equiv _ _

theorem offset_exact (s : Slice Std.U8) (r : Std.U64) (inside : r.val ≤ s.val.length) :
    ∃ off : Std.Usize, UScalar.cast .Usize r = off ∧ off.val = r.val := by
  refine ⟨_,rfl,?_⟩
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by have := most s; scalar_tac)

/-- Bald recognizes exactly the general-dynamic accesses that the reference rewrites. -/
theorem tlsgd_exact (s : Slice Std.U8) (r : Std.U64) (inside : r.val ≤ s.val.length)
    (room : s.val.length + 32 ≤ Std.Usize.max) :
    tlsgd_form s r false = ok ((gd (nats s) r.val).map gdKind) := by
  rw [gd_exact s r.val inside]
  obtain ⟨off,cast,same⟩ := offset_exact s r inside
  rw [← same] at inside ⊢
  clear same
  obtain ⟨a12,r12,w12,v12⟩ := Straight.plusSize off 12#usize (by change off.val + 12 ≤ _; omega)
  obtain ⟨a4,r4,w4,v4⟩ := Straight.plusSize off 4#usize (by change off.val + 4 ≤ _; omega)
  obtain ⟨a8,r8,w8,v8⟩ := Straight.plusSize off 8#usize (by change off.val + 8 ≤ _; omega)
  replace v12 : a12.val = off.val + 12 := v12
  replace v4 : a4.val = off.val + 4 := v4
  replace v8 : a8.val = off.val + 8 := v8
  unfold tlsgd_form
  simp only [cast,r12,w12,r4,w4,r8,w8,lift,bind_ok,bind_tc_ok]
  have low : off < 3#usize ↔ ¬3 ≤ off.val := by change off.val < 3 ↔ _; omega
  have high : a12 > Slice.len s ↔ ¬off.val + 12 ≤ s.val.length := by change s.val.length < a12.val ↔ _; omega
  by_cases three : 3 ≤ off.val
  swap
  · have a : ¬Small s off.val := fun h => by have := h.1; omega
    have b : ¬Wide s off.val := fun h => three h.1
    simp only [low,three,not_false_eq_true,ite_true,a,b,ite_false]
  by_cases fits : off.val + 12 ≤ s.val.length
  swap
  · have a : ¬Small s off.val := fun h => fits h.2.1
    have b : ¬Wide s off.val := fun h => by have := h.2.2.2.2.1; omega
    simp only [low,three,high,fits,not_true_eq_false,not_false_eq_true,ite_true,a,b,ite_false]
  obtain ⟨m3,s3,x3,y3⟩ := Straight.minusSize off 3#usize three
  replace y3 : m3.val = off.val - 3 := y3
  obtain ⟨t,rt,vt⟩ := pieces s m3 off (off.val-3) 3 y3 (by omega) (by omega)
  obtain ⟨u,ru,vu⟩ := pieces s a4 a8 (off.val+4) 4 v4 (by omega) (by omega)
  simp only [low,three,high,fits,not_true_eq_false,ite_false,s3,x3,rt,ru,ne_exact,shared_exact,vt,vu,
    bind_ok,bind_tc_ok,large_exact s off inside room]
  have pre : (if off ≥ 4#usize then do
        let i5 ← off - 4#usize
        let i6 ← s.index_usize i5
        ok (decide (i6 = 102#u8))
      else ok false) = ok (decide (4 ≤ off.val ∧ byte s (off.val-4) = 0x66)) := by
    by_cases four : 4 ≤ off.val
    · obtain ⟨m4,s4,_,y4⟩ := Straight.minusSize off 4#usize four
      replace y4 : m4.val = off.val - 4 := y4
      obtain ⟨b,q,v⟩ := single s m4 (by omega)
      rw [y4] at v
      have ge : off ≥ 4#usize := four
      have is : b = 102#u8 ↔ byte s (off.val-4) = 0x66 := by rw [← v]; exact lits b 102#u8
      simp only [ge,ite_true,s4,q,bind_ok,bind_tc_ok,four,true_and,is]
    · have ge : ¬off ≥ 4#usize := four
      simp only [ge,four,ite_false,false_and,decide_false]
  have pre' : (if off ≥ 4#usize then do
        let i6 ← s.index_usize (Std.Usize.wrapping_sub off 4#usize)
        ok (decide (i6 = 102#u8))
      else ok false) = ok (decide (4 ≤ off.val ∧ byte s (off.val-4) = 0x66)) := by
    rw [← pre]
    split
    · rename_i four
      obtain ⟨m4,s4,x4,_⟩ := Straight.minusSize off 4#usize four
      simp only [s4,x4,bind_ok,bind_tc_ok]
    · rfl
  have lea : ((List.range 3).map (fun k => byte s (off.val - 3 + k)) ≠ [72,141,61]) ↔
      ¬(byte s (off.val-3) = 72 ∧ byte s (off.val-2) = 141 ∧ byte s (off.val-1) = 61) := by
    simp [show List.range 3 = [0,1,2] from rfl,show off.val-3+1 = off.val-2 by omega,show off.val-3+2 = off.val-1 by omega]
  have four (a b c d : Nat) : ((List.range 4).map (fun k => byte s (off.val + 4 + k)) = [a,b,c,d]) ↔
      byte s (off.val+4) = a ∧ byte s (off.val+5) = b ∧ byte s (off.val+6) = c ∧ byte s (off.val+7) = d := by
    simp [show List.range 4 = [0,1,2,3] from rfl,Nat.add_assoc]
  have some_ (b : Bool) (k : GdForm) : core.bool.Bool.then_some b k = ok (if b then some k else none) := by
    cases b <;> rfl
  simp only [pre,pre',Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,some_,decide_eq_true_eq]
  refine (if_congr lea rfl rfl).trans ?_
  by_cases head : byte s (off.val-3) = 72 ∧ byte s (off.val-2) = 141 ∧ byte s (off.val-1) = 61
  swap
  · have a : ¬Small s off.val := fun h => head ⟨h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
    have b : ¬Wide s off.val := fun h => head ⟨h.2.1,h.2.2.1,h.2.2.2.1⟩
    simp only [head,not_false_eq_true,ite_true,a,b,ite_false]
  simp only [head,and_self,not_true_eq_false,ite_false]
  refine (if_congr (four 102 102 72 232) rfl rfl).trans ?_
  have large : Wide s off.val ↔ Large s off.val := ⟨fun h => h.2.2.2.2,fun h => ⟨three,head.1,head.2.1,head.2.2,h⟩⟩
  have apart : Large s off.val → ¬byte s (off.val+4) = 0x66 := fun h e => by have := h.2.1; omega
  by_cases direct : byte s (off.val+4) = 102 ∧ byte s (off.val+5) = 102 ∧ byte s (off.val+6) = 72 ∧ byte s (off.val+7) = 232
  · have small : Small s off.val ↔ 4 ≤ off.val ∧ byte s (off.val-4) = 0x66 :=
      ⟨fun h => ⟨h.1,h.2.2.1⟩,fun h => ⟨h.1,fits,h.2,head.1,head.2.1,head.2.2,direct.1,.inl direct.2⟩⟩
    have no : ¬Large s off.val := fun h => apart h direct.1
    simp only [direct,and_self,ite_true,small,large,no,ite_false]
  rw [ite_eq_right direct]
  refine (if_congr (four 102 72 255 21) rfl rfl).trans ?_
  by_cases indirect : byte s (off.val+4) = 102 ∧ byte s (off.val+5) = 72 ∧ byte s (off.val+6) = 255 ∧ byte s (off.val+7) = 21
  · have small : Small s off.val ↔ 4 ≤ off.val ∧ byte s (off.val-4) = 0x66 :=
      ⟨fun h => ⟨h.1,h.2.2.1⟩,fun h => ⟨h.1,fits,h.2,head.1,head.2.1,head.2.2,indirect.1,.inr indirect.2⟩⟩
    have no : ¬Large s off.val := fun h => apart h indirect.1
    simp only [indirect,and_self,ite_true,small,large,no,ite_false]
  · have small : ¬Small s off.val := fun h => h.2.2.2.2.2.2.2.elim (fun x => direct ⟨h.2.2.2.2.2.2.1,x⟩) (fun x => indirect ⟨h.2.2.2.2.2.2.1,x⟩)
    rw [ite_eq_right indirect]
    simp only [small,large,ite_false]

#print axioms tlsgd_exact
end Scan.Forms
