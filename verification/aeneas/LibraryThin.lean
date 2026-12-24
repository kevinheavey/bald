import LibraryMember

/-! Bald finds the file with the first member of a thin archive that the reference finds. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_library_target LibraryFormats LibraryMember
open LinkReference.ScriptSource (digit decimal piece isIndex firstMember headerAt nestedMember thinMember thinName longName shortName)
set_option linter.unusedSimpArgs false
namespace LibraryThin

/-! ## Names -/

theorem find_run (text : Slice Std.U8) (c : Std.U8) : ∃ e : Std.Usize, find text c = ok e ∧ e.val ≤ text.val.length ∧
    raw (text.val.take e.val) = (raw text.val).takeWhile (· != u c) ∧ (e.val = text.val.length ↔ (raw text.val).contains (u c) = false) := by
  obtain ⟨e,run,_,hi,rest,front⟩ := scan text (· != u c) (find_loop.body text c)
    (fun i h => by simp [find_loop.body,show ¬ i.val < text.val.length by omega])
    (fun i h => by
      obtain ⟨b,read,is_,_⟩ := byte text i h
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      refine ⟨j,by simpa using jv,?_⟩
      have : i < Slice.len text := by simpa using h
      simp only [find_loop.body,this,ite_true,read,add,wrap,lift,bind_ok,is_,lit_ne]) 0#usize (by simp)
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  rw [zero,List.drop_zero] at rest front
  refine ⟨e,run,hi,by simpa using front,?_⟩
  have both : (raw text.val).takeWhile (· != u c) ++ (raw text.val).dropWhile (· != u c) = raw text.val := List.takeWhile_append_dropWhile
  constructor
  · intro full
    rw [full,List.drop_length] at rest
    rw [← rest] at both
    have whole : (raw text.val).takeWhile (· != u c) = raw text.val := by simpa [raw] using both
    rw [Bool.eq_false_iff]
    intro has
    rw [List.contains_iff_mem,← whole] at has
    have := List.all_eq_true.mp List.all_takeWhile _ has
    simp at this
  · intro no
    by_contra short
    have l : e.val < text.val.length := by omega
    obtain ⟨b,_,_,cut⟩ := byte text e l
    rw [cut] at rest
    have stop : (u b != u c) = false := by
      have := List.head?_dropWhile_not (· != u c) (raw text.val)
      rw [← rest] at this
      simpa using this
    have mem : u b ∈ raw text.val := by rw [← both,← rest]; simp
    have : u b = u c := by simpa using stop
    rw [this] at mem
    rw [Bool.eq_false_iff] at no
    exact no (List.contains_iff_mem.mpr mem)

/-- The name of a file in the record that Bald returns. -/
structure Names (t : Thin) (text : List UInt8) (at_ : Nat) : Prop where
  order : t.start.val ≤ t.end.val
  inside : t.end.val ≤ t.names.val.length
  is_ : raw ((t.names.val.drop t.start.val).take (t.end.val - t.start.val)) = text
  origin : t.origin.val = at_

theorem short_run (v : alloc.vec.Vec Std.U8) : ∃ t, short_name v = ok t ∧ Names t (shortName (raw v.val)) 0 := by
  have same : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  have len (e : Std.Usize) : e = alloc.vec.Vec.len v ↔ e.val = v.val.length := by
    constructor
    · rintro rfl; simp
    · intro h; exact UScalar.eq_of_val_eq (by simpa using h)
  obtain ⟨e0,run0,hi0,front0,full0⟩ := find_run (alloc.vec.Vec.deref v) 0#u8
  obtain ⟨e1,run1,hi1,front1,full1⟩ := find_run (alloc.vec.Vec.deref v) 47#u8
  obtain ⟨e2,run2,hi2,front2,full2⟩ := find_run (alloc.vec.Vec.deref v) 32#u8
  have z : u 0#u8 = 0 := rfl
  have s : u 47#u8 = 47 := rfl
  have b : u 32#u8 = 32 := rfl
  rw [same] at hi0 front0 full0 hi1 front1 full1 hi2 front2 full2
  rw [z] at front0 full0
  rw [s] at front1 full1
  rw [b] at front2 full2
  have made (e : Std.Usize) (hi : e.val ≤ v.val.length) (same_ : raw (v.val.take e.val) = shortName (raw v.val)) :
      Names { names := v, start := 0#usize, «end» := e, origin := 0#usize } (shortName (raw v.val)) 0 :=
    ⟨Nat.zero_le _,hi,by simpa using same_,rfl⟩
  unfold short_name
  simp only [run0,run1,run2,bind_ok,len]
  by_cases f0 : e0.val = v.val.length
  · rw [ite_eq_left f0]
    simp only [bind_ok]
    by_cases f1 : e1.val = v.val.length
    · rw [ite_eq_left f1]
      refine ⟨_,rfl,made e2 hi2 ?_⟩
      rw [front2]
      unfold shortName
      simp only [List.find?_cons,full0.mp f0,full1.mp f1]
      cases c : (raw v.val).contains 32 with
      | true => rfl
      | false =>
        rw [← front2,full2.mpr c,List.take_length]; rfl
    · rw [ite_eq_right f1]
      refine ⟨_,rfl,made e1 hi1 ?_⟩
      have c : (raw v.val).contains 47 = true := by by_contra no; exact f1 (full1.mpr (by simpa using no))
      rw [front1]
      unfold shortName
      simp only [List.find?_cons,full0.mp f0,c]
  · rw [ite_eq_right f0]
    simp only [bind_ok]
    rw [ite_eq_right f0]
    refine ⟨_,rfl,made e0 hi0 ?_⟩
    have c : (raw v.val).contains 0 = true := by by_contra no; exact f0 (full0.mpr (by simpa using no))
    rw [front0]
    unfold shortName
    simp only [List.find?_cons,c]

/-- The end of a line in the table of long names. -/
theorem long_end_run (text : Slice Std.U8) (p : Std.Usize) (l : p.val < text.val.length) : ∃ e, long_name_end text p = ok e ∧
    p.val ≤ e.val ∧ e.val ≤ text.val.length ∧ raw ((text.val.drop p.val).take (e.val - p.val)) = longName (raw (text.val.drop p.val)) := by
  have go : ∀ (n : Nat) (i : Std.Usize), text.val.length - i.val = n → p.val ≤ i.val → i.val ≤ text.val.length →
      (∀ c ∈ raw ((text.val.drop p.val).take (i.val - p.val)), (c != 0 && c != 10) = true) →
      ∃ e, long_name_end_loop text p i = ok e ∧ p.val ≤ e.val ∧ e.val ≤ text.val.length ∧
        raw ((text.val.drop p.val).take (e.val - p.val)) = longName (raw (text.val.drop p.val)) := by
    intro n
    unfold long_name_end_loop
    induction n with
    | zero =>
      intro i k lo hi all
      have no : ¬ i < Slice.len text := by simp; omega
      have whole : (text.val.drop p.val).take (i.val - p.val) = text.val.drop p.val := List.take_of_length_le (by simp; omega)
      refine ⟨i,by rw [loop.eq_def]; simp only [long_name_end_loop.body,no,ite_false,Std.bind_ok],lo,hi,?_⟩
      rw [whole] at all ⊢
      have line : (raw (text.val.drop p.val)).takeWhile (fun c => c != 0 && c != 10) = raw (text.val.drop p.val) :=
        by
        have : ∀ xs : List UInt8, (∀ c ∈ xs, (c != 0 && c != 10) = true) → xs.takeWhile (fun c => c != 0 && c != 10) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x xs ih => intro h; rw [List.takeWhile_cons,h x (List.mem_cons_self ..)]; simp only [ite_true]; rw [ih fun c m => h c (List.mem_cons_of_mem _ m)]
        exact this _ all
      unfold longName
      simp only [line,List.drop_length,List.head?_nil]
      rfl
    | succ n ih =>
      intro i k lo hi all
      have il : i.val < text.val.length := by omega
      obtain ⟨x,read,is_,cut⟩ := byte text i il
      obtain ⟨j,add,wrap,jv⟩ := after i 1#usize text (by simp; omega)
      have jv : j.val = i.val+1 := by simpa using jv
      have in_ : i < Slice.len text := by simpa using il
      have zero : (x != 0#u8) = (u x != 0) := lit_ne x 0#u8
      have line_ : x = 10#u8 ↔ u x = 10 := lit x 10#u8
      -- The text from `p` on is what the loop has passed, and the rest.
      have split_ : raw (text.val.drop p.val) = raw ((text.val.drop p.val).take (i.val - p.val)) ++ u x :: raw (text.val.drop (i.val+1)) := by
        rw [← cut]
        have : text.val.drop i.val = (text.val.drop p.val).drop (i.val - p.val) := by rw [List.drop_drop]; congr 1; omega
        rw [this]
        unfold raw
        rw [← List.map_append,List.take_append_drop]
      rw [loop.eq_def]
      by_cases good : (u x != 0 && u x != 10) = true
      · have nz : (u x != 0) = true := (Bool.and_eq_true _ _ ▸ good).1
        have nl : ¬ x = 10#u8 := fun e => by rw [line_.mp e] at good; simp at good
        have one : long_name_end_loop.body text p i = ok (cont j) := by
          simp only [long_name_end_loop.body,in_,ite_true,read,bind_ok,zero,nz,nl,ite_false,add,wrap,lift]
        simp only [one,Std.bind_ok]
        refine ih j (by omega) (by omega) (by omega) ?_
        have more : (text.val.drop p.val).take (j.val - p.val) = (text.val.drop p.val).take (i.val - p.val) ++ [x] := by
          rw [show j.val - p.val = (i.val - p.val)+1 by omega,List.take_add_one]
          congr 1
          rw [List.getElem?_drop,show p.val + (i.val - p.val) = i.val by omega,List.getElem?_eq_getElem il,is_]
          rfl
        rw [more]
        intro c m
        rw [show raw ((text.val.drop p.val).take (i.val - p.val) ++ [x]) = raw ((text.val.drop p.val).take (i.val - p.val)) ++ [u x] from List.map_append,
          List.mem_append,List.mem_singleton] at m
        rcases m with m | rfl
        · exact all c m
        · exact good
      · have good' : (u x != 0 && u x != 10) = false := by simpa using good
        have line : (raw (text.val.drop p.val)).takeWhile (fun c => c != 0 && c != 10) = raw ((text.val.drop p.val).take (i.val - p.val)) := by
          rw [split_,List.takeWhile_append_of_pos all,List.takeWhile_cons]
          simp only [good',Bool.false_eq_true,ite_false,List.append_nil]
        have next_ : (raw (text.val.drop p.val)).drop (raw ((text.val.drop p.val).take (i.val - p.val))).length = u x :: raw (text.val.drop (i.val+1)) := by
          rw [split_,List.drop_left]
        have name_ : longName (raw (text.val.drop p.val)) =
            if u x == 10 && (raw ((text.val.drop p.val).take (i.val - p.val))).getLast? == some 47 then
              (raw ((text.val.drop p.val).take (i.val - p.val))).dropLast else raw ((text.val.drop p.val).take (i.val - p.val)) := by
          unfold longName
          simp only [line,next_,List.head?_cons]
          rfl
        rw [name_]
        by_cases nl : x = 10#u8
        · have ten := line_.mp nl
          have ten_ : (10#u8 != 0#u8) = true := by decide
          by_cases first : p.val < i.val
          · have gt : i > p := by scalar_tac
            obtain ⟨q,sub,wrap',qv⟩ := Straight.minusSize i 1#usize (by simp; omega)
            have qv : q.val = i.val - 1 := by simpa using qv
            obtain ⟨y,ready,isy,_⟩ := byte text q (by omega)
            have slash : y = 47#u8 ↔ u y = 47 := lit y 47#u8
            have more : (text.val.drop p.val).take (i.val - p.val) = (text.val.drop p.val).take (q.val - p.val) ++ [y] := by
              rw [show i.val - p.val = (q.val - p.val)+1 by omega,List.take_add_one]
              congr 1
              rw [List.getElem?_drop,show p.val + (q.val - p.val) = q.val by omega,List.getElem?_eq_getElem (by omega),isy]
              rfl
            have more' : raw ((text.val.drop p.val).take (i.val - p.val)) = raw ((text.val.drop p.val).take (q.val - p.val)) ++ [u y] := by
              rw [more]; exact List.map_append
            rw [more',List.getLast?_concat,List.dropLast_concat,ten]
            by_cases sl : y = 47#u8
            · have one : long_name_end_loop.body text p i = ok (done q) := by
                simp only [long_name_end_loop.body,in_,ite_true,read,bind_ok,ten_,nl,gt,sub,wrap',lift,ready,sl]
              refine ⟨q,by simp only [one,Std.bind_ok],by omega,by omega,?_⟩
              rw [slash.mp sl]; rfl
            · have one : long_name_end_loop.body text p i = ok (done i) := by
                simp only [long_name_end_loop.body,in_,ite_true,read,bind_ok,ten_,nl,gt,sub,wrap',lift,ready,sl,ite_false]
              refine ⟨i,by simp only [one,Std.bind_ok],lo,hi,?_⟩
              have : ((10:UInt8) == 10 && some (u y) == some 47) = false := by
                have : u y ≠ 47 := fun e => sl (slash.mpr e)
                simp [this]
              rw [this,more']; rfl
          · have gt : ¬ i > p := by scalar_tac
            have one : long_name_end_loop.body text p i = ok (done i) := by
              simp only [long_name_end_loop.body,in_,ite_true,read,bind_ok,ten_,nl,gt,ite_false]
            refine ⟨i,by simp only [one,Std.bind_ok],lo,hi,?_⟩
            rw [show i.val - p.val = 0 by omega]
            simp [raw]
        · have nt : (u x == 10) = false := beq_eq_false_iff_ne.mpr fun e => nl (line_.mpr e)
          have z : (u x != 0) = false := by
            have : (u x != 10) = true := bne_iff_ne.mpr fun e => nl (line_.mpr e)
            simpa [this] using good'
          have one : long_name_end_loop.body text p i = ok (done i) := by
            simp only [long_name_end_loop.body,in_,ite_true,read,bind_ok,zero,z,Bool.false_eq_true,ite_false]
          refine ⟨i,by simp only [one,Std.bind_ok],lo,hi,?_⟩
          rw [nt]; rfl
  exact go _ p rfl (le_refl _) (by omega) (by rw [Nat.sub_self]; simp [raw])

/-- The same name, or none. The reference may also have one of a member beyond the end of every file. -/
def Points (o : Option Thin) (n : Option (List UInt8 × Nat)) : Prop :=
  match o with
  | some t => ∃ text at_, n = some (text,at_) ∧ Names t text at_
  | none => n = none ∨ ∃ text at_, n = some (text,at_) ∧ Std.Usize.max < at_

theorem long_run (h : Array Std.U8 60#usize) (v : alloc.vec.Vec Std.U8) (slash : (raw h.val).head? = some 47) :
    ∃ o, long_name h v = ok o ∧ Points o (thinName (raw h.val) (raw v.val)) := by
  have same : (alloc.vec.Vec.deref v).val = v.val := Slice.from_val _ _
  have room : v.val.length ≤ Std.Usize.max := v.property
  have part_ : ((raw h.val).drop 1).take 15 = part h 1 16 := rfl
  obtain ⟨s,digits,lo,hi,rest,front⟩ := digits_run h 1#usize 16#usize (by decide) (by decide)
  obtain ⟨o,val,size⟩ := digits_value h 1#usize 16#usize (by decide) lo hi front
  change part h s.val 16 = (part h 1 16).dropWhile digit at rest
  change Same o (some (LinkReference.ScriptSource.value (part h 1 16))) at size
  have not_ : ((raw h.val).head? != some 47) = false := by rw [slash]; rfl
  have shape : thinName (raw h.val) (raw v.val) = if LinkReference.ScriptSource.value (part h 1 16) < (raw v.val).length then
      some (longName ((raw v.val).drop (LinkReference.ScriptSource.value (part h 1 16))),
        match part h s.val 16 with | 58::cs => LinkReference.ScriptSource.value cs | _ => 0) else none := by
    unfold thinName
    simp only [not_,Bool.false_eq_true,ite_false,part_]
    rw [rest]
    rfl
  have count : (raw v.val).length = v.val.length := by simp [raw]
  rw [shape,count]
  unfold long_name
  simp only [digits,val,bind_ok]
  cases o with
  | none =>
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
    refine ⟨none,rfl,.inl ?_⟩
    rcases size.2 rfl with no | ⟨k,is_,large⟩
    · cases no
    · cases is_; rw [ite_eq_right (by omega)]
  | some p =>
  have pv : LinkReference.ScriptSource.value (part h 1 16) = p.val := by simpa using size.1 p rfl
  rw [pv]
  simp only [core.option.Try.branch,bind_ok]
  by_cases far : p.val < v.val.length
  swap
  · have : p ≥ alloc.vec.Vec.len v := by scalar_tac
    simp only [this,ite_true]
    exact ⟨none,rfl,.inl (by rw [ite_eq_right far])⟩
  have : ¬ p ≥ alloc.vec.Vec.len v := by scalar_tac
  simp only [this,ite_false]
  rw [ite_eq_left far]
  obtain ⟨e,ended,elo,ehi,line⟩ := long_end_run (alloc.vec.Vec.deref v) p (by rw [same]; exact far)
  rw [same] at ehi line
  have line : raw ((v.val.drop p.val).take (e.val - p.val)) = longName ((raw v.val).drop p.val) := by
    rw [line]; unfold raw; rw [List.map_drop]
  have made (at_ : Std.Usize) : Names { names := v, start := p, «end» := e, origin := at_ } (longName ((raw v.val).drop p.val)) at_.val :=
    ⟨elo,ehi,line,rfl⟩
  simp only [ended,bind_ok]
  by_cases more : s.val < 16
  · obtain ⟨b,read,cut⟩ := part_cons h s 16 more (by decide)
    have colon : b = 58#u8 ↔ u b = 58 := lit b 58#u8
    have lt : s < 16#usize := by scalar_tac
    simp only [lt,ite_true,read,bind_ok]
    by_cases c : b = 58#u8
    · obtain ⟨j,add,wrap,jv⟩ := step_one s (by omega)
      obtain ⟨s',digits',lo',hi',_,front'⟩ := digits_run h j 16#usize (by simp; omega) (by decide)
      obtain ⟨o,val',size'⟩ := digits_value h j 16#usize (by decide) lo' hi' front'
      change Same o (some (LinkReference.ScriptSource.value (part h j.val 16))) at size'
      rw [cut,colon.mp c,← jv]
      simp only [c,ite_true,add,wrap,lift,bind_ok,digits',val']
      cases o with
      | none =>
        simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok]
        refine ⟨none,rfl,.inr ⟨_,_,rfl,?_⟩⟩
        rcases size'.2 rfl with no | ⟨k,is_,large⟩
        · cases no
        · cases is_; exact large
      | some q =>
        have qv : LinkReference.ScriptSource.value (part h j.val 16) = q.val := by simpa using size'.1 q rfl
        simp only [core.option.Try.branch,bind_ok]
        exact ⟨_,rfl,_,_,rfl,by rw [qv]; exact made q⟩
    · simp only [c,ite_false]
      refine ⟨_,rfl,_,_,rfl,?_⟩
      have zero : (match part h s.val 16 with | 58::cs => LinkReference.ScriptSource.value cs | _ => 0) = 0 := by
        rw [cut]
        split
        · rename_i e'; exact absurd (colon.mpr (List.cons.inj e').1) c
        · rfl
      rw [zero]
      exact made 0#usize
  · have lt : ¬ s < 16#usize := by scalar_tac
    simp only [lt,ite_false]
    refine ⟨_,rfl,_,_,rfl,?_⟩
    rw [part_nil h s.val 16 (by omega)]
    exact made 0#usize

/-! ## Members -/

variable {L : Type} {inst : Library L} {b : ByteArray} {Good : L → Prop}

theorem thin_run (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) (f : L) (good : Good f) (i : Std.Usize) (v : alloc.vec.Vec Std.U8) :
    ∃ o f', thin_member_loop inst f i v = ok (o,f') ∧ Good f' ∧ Points o (thinMember b (raw v.val) i.val) := by
  unfold thin_member_loop
  induction k : b.size - i.val using Nat.strong_induction_on generalizing i f v with
  | _ k ih =>
  obtain ⟨o,f1,run,good1,is_,room⟩ := header_run reads f good i
  have stop (o : Option Thin) (f' : L) (good' : Good f') (n : Option (List UInt8 × Nat)) (h : Points o n)
      (body : thin_member_loop.body inst f i v = ok (done (o,f'))) (same : thinMember b (raw v.val) i.val = n) :
      ∃ o f', loop (fun (x : L × Std.Usize × alloc.vec.Vec Std.U8) => thin_member_loop.body inst x.1 x.2.1 x.2.2) (f,i,v) = ok (o,f') ∧ Good f' ∧
        Points o (thinMember b (raw v.val) i.val) := by
    refine ⟨o,f',?_,good',by rw [same]; exact h⟩
    rw [loop.eq_def]
    simp only [body,Std.bind_ok]
  cases o with
  | none =>
    refine stop none f1 good1 none (.inl rfl) ?_ ?_
    · simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,pair,core.option.FromResidual.from_residual]
    · rw [thinMember]
      split
      · rw [← is_]; rfl
      · rfl
  | some h =>
  have room := room h rfl
  have is_ : headerAt b i.val = some (raw h.val) := is_.symm
  obtain ⟨s,sum,sv⟩ := past_run small i room
  obtain ⟨c0,read0,_,cut0⟩ := at_ h 0#usize (by decide)
  obtain ⟨c1,read1,_,cut1⟩ := at_ h 1#usize (by decide)
  have head0 : (raw h.val).head? = some (u c0) := by
    change (raw h.val).drop 0 = _ at cut0
    rw [List.drop_zero] at cut0
    rw [cut0]; rfl
  have head1 : ((raw h.val).drop 1).head? = some (u c1) := by
    change (raw h.val).drop 1 = _ at cut1
    rw [cut1]; rfl
  have s0 : c0 = 47#u8 ↔ u c0 = 47 := lit c0 47#u8
  have s1 : c1 = 47#u8 ↔ u c1 = 47 := lit c1 47#u8
  have same : thinMember b (raw v.val) i.val = if isIndex (raw h.val) then
        (decimal (((raw h.val).drop 48).take 10)).bind fun size =>
          (if ((raw h.val).drop 1).head? == some 47 then piece b s.val size else some (raw v.val)).bind fun table =>
            thinMember b table (s.val+size+size%2)
      else thinName (raw h.val) (raw v.val) := by
    rw [thinMember,dite_eq_left room,is_,sv]
    simp only [Option.bind_eq_bind,Option.bind_some]
    split
    · cases decimal (((raw h.val).drop 48).take 10) with
      | none => rfl
      | some size => simp only [Option.bind_some]; split <;> rfl
    · rfl
  cases q : isIndex (raw h.val) with
  | false =>
    simp only [q,Bool.false_eq_true,ite_false] at same
    by_cases z : c0 = 47#u8
    · obtain ⟨o,long,points⟩ := long_run h v (by rw [head0,s0.mp z])
      refine stop o f1 good1 _ points ?_ same
      simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,pair,sum,lift,index_run,q,Bool.false_eq_true,ite_false,read0,z,ite_true,long]
    · obtain ⟨o,f2,bytes,good2,field⟩ := reads.bytes f1 i 16#usize good1
      have whole : piece b i.val 60 = some (raw h.val) := by
        unfold LinkReference.ScriptSource.headerAt at is_
        cases p : piece b i.val 60 with
        | none => rw [p] at is_; cases is_
        | some x =>
          rw [p] at is_
          simp only [Option.bind_some] at is_
          split at is_
          · exact is_
          · cases is_
      have front : piece b i.val 16 = some ((raw h.val).take 16) := by
        unfold LinkReference.ScriptSource.piece at whole ⊢
        rw [ite_eq_left room] at whole
        rw [ite_eq_left (by omega)]
        simp only [Option.some.injEq] at whole ⊢
        rw [← whole]
        simp only [ByteArray.data_extract,Array.toList_extract,List.extract_eq_take_drop]
        rw [List.take_take]
        congr 1; omega
      have field : o.map (fun a => raw a.val) = some ((raw h.val).take 16) := field.trans front
      cases o with
      | none => cases field
      | some w =>
        have field : raw w.val = (raw h.val).take 16 := by simpa using field
        obtain ⟨t,short,names⟩ := short_run w
        refine stop (some t) f2 good2 (some (shortName ((raw h.val).take 16),0)) ⟨_,_,rfl,by rw [← field]; exact names⟩ ?_ ?_
        · simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,pair,sum,lift,index_run,q,Bool.false_eq_true,ite_false,read0,z,bytes,short]
        · rw [same]
          have : ((raw h.val).head? != some 47) = true := by
            rw [head0,bne_iff_ne]; intro e; exact z (s0.mpr (Option.some.inj e))
          unfold thinName
          simp only [this,ite_true]
  | true =>
    simp only [q,ite_true] at same
    obtain ⟨o,num,size⟩ := number_run h 48#usize 58#usize (by decide) (by decide)
    change Same o (decimal (((raw h.val).drop 48).take 10)) at size
    have beyond (table : List UInt8) (p : Nat) (h : b.size < p) : thinMember b table p = none := by
      rw [thinMember,dite_eq_right (by omega)]
    cases o with
    | none =>
      refine stop none f1 good1 none (.inl rfl) ?_ ?_
      · simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,pair,sum,lift,index_run,q,ite_true,num]
      · rw [same]
        rcases size.2 rfl with no | ⟨k,is2,large⟩
        · rw [no]; rfl
        · rw [is2,Option.bind_some]
          cases (if ((raw h.val).drop 1).head? == some 47 then piece b s.val k else some (raw v.val)) with
          | none => rfl
          | some t => exact beyond _ _ (by omega)
    | some n =>
      rw [size.1 n rfl,Option.bind_some] at same
      obtain ⟨o,nxt,where_⟩ := next_run s n
      -- What follows once the table is known.
      have go (f2 : L) (good2 : Good f2) (w : alloc.vec.Vec Std.U8) (same : thinMember b (raw v.val) i.val = thinMember b (raw w.val) (s.val+n.val+n.val%2))
          (stops : o = none → thin_member_loop.body inst f i v = ok (done (none,f2)))
          (goes : ∀ z, o = some z → thin_member_loop.body inst f i v = ok (cont (f2,z,w))) :
          ∃ o f', loop (fun (x : L × Std.Usize × alloc.vec.Vec Std.U8) => thin_member_loop.body inst x.1 x.2.1 x.2.2) (f,i,v) = ok (o,f') ∧ Good f' ∧
            Points o (thinMember b (raw v.val) i.val) := by
        cases o with
        | none => exact stop none f2 good2 none (.inl rfl) (stops rfl) (by rw [same]; exact beyond _ _ (by simp only at where_; omega))
        | some z =>
          simp only at where_
          obtain ⟨o,f3,again,good3,points⟩ := ih (b.size - z.val) (by omega) f2 good2 z w rfl
          refine ⟨o,f3,?_,good3,by rw [same,← where_]; exact points⟩
          rw [loop.eq_def]
          simp only [goes z rfl,Std.bind_ok]
          exact again
      by_cases z : c1 = 47#u8
      · have slash : (((raw h.val).drop 1).head? == some 47) = true := by rw [head1,s1.mp z]; rfl
        simp only [slash,ite_true] at same
        obtain ⟨t,f2,bytes,good2,field⟩ := reads.bytes f1 s n good1
        cases t with
        | none =>
          refine stop none f2 good2 none (.inl rfl) ?_ (by rw [same,← field]; rfl)
          simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,pair,sum,lift,index_run,q,ite_true,
            num,read1,z,bytes]
        | some w =>
          refine go f2 good2 w (by rw [same,← field]; rfl) ?_ ?_
          · rintro rfl
            simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,pair,sum,lift,index_run,q,ite_true,
              num,read1,z,bytes,nxt]
          · rintro y rfl
            simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,pair,sum,lift,index_run,q,ite_true,num,read1,z,bytes,nxt]
      · have slash : (((raw h.val).drop 1).head? == some 47) = false := by
          rw [head1,beq_eq_false_iff_ne]; intro e; exact z (s1.mpr (Option.some.inj e))
        simp only [slash,Bool.false_eq_true,ite_false,Option.bind_some] at same
        refine go f1 good1 v same ?_ ?_
        · rintro rfl
          simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,core.option.FromResidual.from_residual,pair,sum,lift,index_run,q,ite_true,
            num,read1,z,ite_false,nxt]
        · rintro y rfl
          simp only [thin_member_loop.body,run,bind_ok,core.option.Try.branch,pair,sum,lift,index_run,q,ite_true,num,read1,z,ite_false,nxt]

theorem nested_run (reads : Reads inst b Good) (small : b.size ≤ Std.Usize.max) (f : L) (good : Good f) (i : Std.Usize) :
    ∃ o f', nested_member inst f i = ok (o,f') ∧ Good f' ∧ Meets b o (nestedMember b i.val) := by
  obtain ⟨o,f1,run,good1,is_⟩ := reads.head f 0#usize good
  have arch : raw ARCHIVE.val = "!<arch>\n".toUTF8.data.toList := by unfold ARCHIVE; decide +kernel
  have shape : nestedMember b i.val = (piece b 0 20).bind fun first =>
      if first.take 8 != "!<arch>\n".toUTF8.data.toList then none else (headerAt b i.val).bind fun h => LinkReference.ScriptSource.contents h (i.val+60) := by
    unfold LinkReference.ScriptSource.nestedMember
    cases piece b 0 20 with
    | none => rfl
    | some x => simp only [Option.bind_eq_bind,Option.bind_some]; split <;> rfl
  change o.map _ = piece b 0 20 at is_
  rw [shape,← is_]
  unfold nested_member
  cases o with
  | none =>
    simp only [run,bind_ok,pair,core.option.Try.branch,core.option.FromResidual.from_residual]
    exact ⟨none,f1,rfl,good1,rfl⟩
  | some a =>
  obtain ⟨s,cut,front⟩ := front_run a 8#usize (by decide)
  have front : raw s.val = (raw a.val).take 8 := front
  simp only [run,bind_ok,pair,core.option.Try.branch,cut,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    Slice.Insts.CoreCmpPartialEqSlice,same_run,front,arch,Option.map_some,Option.bind_some,bne]
  by_cases yes : ((raw a.val).take 8 == "!<arch>\n".toUTF8.data.toList) = true
  swap
  · have yes : ((raw a.val).take 8 == "!<arch>\n".toUTF8.data.toList) = false := by simpa using yes
    simp only [yes]
    exact ⟨none,f1,by simp,good1,rfl⟩
  obtain ⟨o,f2,run2,good2,is2,room⟩ := header_run reads f1 good1 i
  simp only [yes,not_true,decide_false,Bool.not_true,Bool.false_eq_true,ite_false,run2,bind_ok,pair,← is2]
  cases o with
  | none =>
    simp only [core.option.FromResidual.from_residual,bind_ok]
    exact ⟨none,f2,by simp,good2,rfl⟩
  | some h =>
  obtain ⟨s,sum,sv⟩ := past_run small i (room h rfl)
  obtain ⟨o,con,meets⟩ := contents_run small h s
  rw [sv] at meets
  simp only [bind_ok,sum,lift,con]
  exact ⟨o,f2,by simp,good2,meets⟩

#print axioms thin_run
#print axioms nested_run
end LibraryThin
