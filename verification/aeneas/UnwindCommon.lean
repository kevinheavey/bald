import UnwindDigits
import FrameValue

/-! How a CIE's functions encode their addresses, read as the reference reads it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind
open CoreLink (text spell findZero findZero_exact require_ok)
open Relr.Elf (bytes)
open MachoLink.Runtime (Table)
open MachoLink.Runtime.Frames (Common common letter leb register width value get_bytes)
namespace UnwindFrames
set_option linter.unusedSimpArgs false

/-- The augmentation of a CIE, and where it ends. -/
theorem letters_are {b : ByteArray} {o stop : Nat} {s : List Std.U8} (holds : Holds b o s) (size : o+s.length = stop) (some : o < stop)
    (ends : o+(text b (o+1) (stop-o-1)).toList.length+2 ≤ stop) :
    ∃ z, 1 ≤ z ∧ ∃ h : z < s.length, s[z].val = 0 ∧ (∀ i, 1 ≤ i → (lt : i < z) → s[i].val ≠ 0) ∧
      (text b (o+1) (stop-o-1)).toList = ((s.drop 1).take (z-1)).map (fun x => Char.ofNat x.val) := by
  have := holds.room
  unfold text at ends ⊢
  rw [show min b.size (o+1+(stop-o-1)) = stop by omega] at ends ⊢
  obtain ⟨low,high,before,found⟩ := findZero_exact b (show o+1 ≤ stop by omega)
  rw [MachoLink.Runtime.Frames.spell_length] at ends
  simp only [ByteArray.size_extract] at ends
  generalize findZero b (o+1) stop = e at *
  have at_ : ∀ i (h : i < s.length), (b.get! (o+i)).toNat = s[i].val := fun i h => by rw [get_bytes,holds.same i h]
  refine ⟨e-o,by omega,by omega,?_,fun i l lt => ?_,?_⟩
  · have := found (by omega)
    rw [← at_ (e-o) (by omega),show o+(e-o) = e by omega,this]; rfl
  · have ne := before (o+i) (by omega) (by omega)
    rw [← at_ i (by omega)]
    exact fun z => ne (UInt8.toNat_inj.mp z)
  · apply List.ext_getElem
    · rw [MachoLink.Runtime.Frames.spell_length]
      simp only [ByteArray.size_extract,List.length_map,List.length_take,List.length_drop]; omega
    · intro i l r
      simp only [List.length_map,List.length_take,List.length_drop] at r
      have lt : i < (b.extract (o+1) e).size := by simp only [ByteArray.size_extract]; omega
      have one := MachoLink.Runtime.Frames.getElem_bytes (b.extract (o+1) e) lt
      rw [MachoLink.Runtime.Frames.bytes_extract b (by omega) (by omega),Nat.add_assoc,holds.same (1+i) (by omega)] at one
      simp only [spell,CoreLink.ofLetters,String.toList_ofList,List.getElem_map,List.getElem_take,List.getElem_drop]
      congr 1

theorem text_end_run {s : Slice Std.U8} {z : Nat} (h : z < s.val.length) (zero : s.val[z].val = 0) :
    ∀ (n : Nat) (p : Std.Usize), z - p.val = n → p.val ≤ z → (∀ i, p.val ≤ i → (lt : i < z) → s.val[i].val ≠ 0) →
      ∃ r : Std.Usize, text_end s p = ok (some r) ∧ r.val = z := by
  intro n
  have cap := s.property
  induction n with
  | zero =>
    intro p size le _
    have is : p.val = z := by omega
    subst is
    have none : s.val[p.val] = 0#u8 := UScalar.eq_of_val_eq zero
    refine ⟨p,?_,rfl⟩
    unfold text_end text_end_loop
    refine LoopRounds.last ?_
    simp [text_end_loop.body,byte_get s p h,core.option.Try.branch,none]
  | succ n ih =>
    intro p size le other
    have lt : p.val < z := by omega
    obtain ⟨p1,plus,wrap,is⟩ := Straight.plusSize p 1#usize (by change _+1 ≤ _; omega)
    have is : p1.val = p.val+1 := is
    obtain ⟨r,run,rs⟩ := ih p1 (by omega) (by omega) fun i l => other i (by omega)
    have here : ¬ s.val[p.val].val = 0 := other p.val (Nat.le_refl _) lt
    refine ⟨r,?_,rs⟩
    unfold text_end text_end_loop at run ⊢
    rw [LoopRounds.more (y := p1)]
    · exact run
    · simp [text_end_loop.body,byte_get s p (by omega),core.option.Try.branch,here,plus,wrap,lift]

theorem letter_code (x : Std.U8) : (Char.ofNat x.val = 'R' → x = ⟨82#8⟩) ∧ (Char.ofNat x.val = 'L' → x = ⟨76#8⟩) ∧
    (Char.ofNat x.val = 'P' → x = ⟨80#8⟩) ∧ (Char.ofNat x.val = 'S' → x = ⟨83#8⟩) ∧ (Char.ofNat x.val = 'B' → x = ⟨66#8⟩) ∧
    (Char.ofNat x.val = 'G' → x = ⟨71#8⟩) ∧ (Char.ofNat x.val = 'z' → x = 122#u8) := by
  have : ∀ v : BitVec 8, (Char.ofNat v.toNat = 'R' → v = 82#8) ∧ (Char.ofNat v.toNat = 'L' → v = 76#8) ∧
    (Char.ofNat v.toNat = 'P' → v = 80#8) ∧ (Char.ofNat v.toNat = 'S' → v = 83#8) ∧ (Char.ofNat v.toNat = 'B' → v = 66#8) ∧
    (Char.ofNat v.toNat = 'G' → v = 71#8) ∧ (Char.ofNat v.toNat = 'z' → v = 122#8) := by decide
  obtain ⟨a,b,c,d,e,f,g⟩ := this x.bv
  have eq {y : Std.U8} (h : x.bv = y.bv) : x = y := (UScalar.eq_equiv_bv_eq _ _).mpr h
  exact ⟨fun h => eq (a h),fun h => eq (b h),fun h => eq (c h),fun h => eq (d h),fun h => eq (e h),fun h => eq (f h),fun h => eq (g h)⟩

/-- What one letter says, and where the next one's data starts. -/
theorem letter_run {b : ByteArray} {t : Table} {o last : Nat} {s : Slice Std.U8} (holds : Holds b o s.val) {e at_ : Std.Usize}
    (ends : o+e.val = last) (room : e.val ≤ s.val.length) (low : at_.val ≤ e.val) {m m' : Common} {q : Nat} {x : Std.U8}
    (ok_ : letter b t last (m,o+at_.val) (Char.ofNat x.val) = .ok (m',q)) (known : Option (Std.Usize × Std.U8)) (code lsda : Option Std.U8)
    (is : m.pointer = (code.getD 0#u8).val) {it it' : core.slice.iter.Iter Std.U8}
    (next : core.slice.iter.IteratorSliceIter.next it = ok (some x,it')) :
    ∃ (at' : Std.Usize) (known' : Option (Std.Usize × Std.U8)) (code' lsda' : Option Std.U8), q = o+at'.val ∧ at'.val ≤ e.val ∧
      m'.pointer = (code'.getD 0#u8).val ∧
      read_letters_loop.body s e it at_ known code lsda = ok (cont (it',at',known',code',lsda')) := by
  have cap := s.property
  obtain ⟨R,L,P,S,B,G,-⟩ := letter_code x
  have at_get (h : at_.val < s.val.length) : (b.get! (o+at_.val)).toNat = s.val[at_.val].val := by rw [get_bytes,holds.same _ h]
  unfold letter at ok_
  simp only at ok_
  unfold read_letters_loop.body
  rw [next]
  split at ok_
  · next h =>
    cases R h
    simp only [CoreLink.bind_ok,require_ok,decide_eq_true_eq] at ok_
    obtain ⟨_,lt,z⟩ := ok_
    cases z
    obtain ⟨p1,plus,wrap,is'⟩ := Straight.plusSize at_ 1#usize (by change _+1 ≤ _; omega)
    have is' : p1.val = at_.val+1 := is'
    refine ⟨p1,known,some s.val[at_.val],lsda,by omega,by omega,at_get (by omega),?_⟩
    simp [byte_get s at_ (by omega),core.option.Try.branch,plus,wrap,lift]; omega
  · next h =>
    cases L h
    simp only [CoreLink.bind_ok,require_ok,decide_eq_true_eq] at ok_
    obtain ⟨_,lt,z⟩ := ok_
    cases z
    obtain ⟨p1,plus,wrap,is'⟩ := Straight.plusSize at_ 1#usize (by change _+1 ≤ _; omega)
    have is' : p1.val = at_.val+1 := is'
    refine ⟨p1,known,code,some s.val[at_.val],by omega,by omega,is,?_⟩
    simp [byte_get s at_ (by omega),core.option.Try.branch,plus,wrap,lift]; omega
  · next h =>
    cases P h
    simp only [CoreLink.bind_ok,require_ok,decide_eq_true_eq] at ok_
    obtain ⟨_,lt,_,_,⟨v,n⟩,val,z⟩ := ok_
    cases z
    obtain ⟨p1,plus,wrap,is'⟩ := Straight.plusSize at_ 1#usize (by change _+1 ≤ _; omega)
    have is' : p1.val = at_.val+1 := is'
    unfold value at val
    simp only [CoreLink.bind_ok,require_ok,decide_eq_true_eq] at val
    obtain ⟨w,wide,_,fit,val⟩ := val
    rw [at_get (by omega)] at wide
    obtain ⟨r,run,rs⟩ := FrameValue.size_read s.val[at_.val]
    rw [wide] at rs
    obtain ⟨r,rfl⟩ : ∃ y, r = some y := by cases r with
      | none => simp [Except.toOption] at rs
      | some y => exact ⟨y,rfl⟩
    have rs : r.val = w := by simpa [Except.toOption] using rs
    obtain ⟨p2,plus2,wrap2,is2⟩ := Straight.plusSize p1 r (by omega)
    have n : n = o+at_.val+1+w := by
      split at val
      · cases val; rfl
      · cases val; rfl
      · cases val
    subst n
    refine ⟨p2,some (p1,s.val[at_.val]),code,lsda,by simp only; omega,by omega,is,?_⟩
    have : ¬ p2 > e := by change ¬ e.val < p2.val; omega
    simp only [bind_ok,bind_tc_ok,uncurry,byte_get s at_ (by omega),core.option.Try.branch,plus,wrap,plus2,wrap2,run,lift,this,ite_false]
  · next h =>
    cases S h; cases ok_
    exact ⟨at_,known,code,lsda,rfl,low,is,by simp [low]⟩
  · next h =>
    cases B h; cases ok_
    exact ⟨at_,known,code,lsda,rfl,low,is,by simp [low]⟩
  · next h =>
    cases G h; cases ok_
    exact ⟨at_,known,code,lsda,rfl,low,is,by simp [low]⟩
  · cases ok_

theorem letters_run {b : ByteArray} {t : Table} {o last : Nat} {s : Slice Std.U8} (holds : Holds b o s.val) {e : Std.Usize}
    (ends : o+e.val = last) (room : e.val ≤ s.val.length) (names : Slice Std.U8) :
    ∀ (l : List Std.U8) (i : Nat) (at_ : Std.Usize) (known : Option (Std.Usize × Std.U8)) (code lsda : Option Std.U8) (m : Common) {r},
      names.val.drop i = l → at_.val ≤ e.val → m.pointer = (code.getD 0#u8).val →
      (l.map fun x => Char.ofNat x.val).foldlM (letter b t last) (m,o+at_.val) = .ok r →
      ∃ c, read_letters_loop ⟨names,i⟩ s at_ e known code lsda = ok (some c) ∧ r.1.pointer = (c.fde.getD 0#u8).val := by
  intro l
  induction l with
  | nil =>
    intro i at_ known code lsda m r left low is run
    cases run
    refine ⟨⟨known,code,lsda⟩,?_,is⟩
    unfold read_letters_loop
    refine LoopRounds.last ?_
    simp [read_letters_loop.body,LoopRounds.noItem names i left]
  | cons x l ih =>
    intro i at_ known code lsda m r left low is run
    simp only [List.map_cons,List.foldlM_cons,CoreLink.bind_ok] at run
    obtain ⟨⟨m',q⟩,one,run⟩ := run
    obtain ⟨next,rest,-⟩ := LoopRounds.item names i x l left
    obtain ⟨at',known',code',lsda',rfl,low',is',step⟩ := letter_run holds ends room low one known code lsda is next
    obtain ⟨c,again,cs⟩ := ih (i+1) at' known' code' lsda' m' rest low' is' run
    refine ⟨c,?_,cs⟩
    unfold read_letters_loop at again ⊢
    exact (LoopRounds.more step).trans again

theorem small_size (n : Std.U64) (h : n.val ≤ Std.Usize.max) : ∃ m : Std.Usize,
    core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from n = ok (.Ok m) ∧ m.val = n.val := by
  obtain ⟨q,run,fits,-⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  obtain ⟨m,rfl,val⟩ := fits h
  exact ⟨m,run,val⟩

theorem small_sum (x y : Std.Usize) (h : x.val+y.val ≤ Std.Usize.max) : ∃ z : Std.Usize, Usize.checked_add x y = some z ∧ z.val = x.val+y.val := by
  have add := Std.Usize.checked_add_bv_spec x y
  cases c : Usize.checked_add x y with
  | none => rw [c] at add; have : Std.Usize.max < x.val+y.val := by simpa using add
            omega
  | some z => rw [c] at add; exact ⟨z,rfl,add.2.1⟩

/-- The steps of a CIE's reader up to the letters. -/
theorem encodings_run {s names tail : Slice Std.U8} {p1 p2 p3 p4 p5 p6 p7 w' : Std.Usize} {w : Std.U64} (some_ : 1 < s.val.length)
    (first : text_end s 1#usize = ok (some p1)) (cut : core.slice.index.SliceIndexRangeUsizeSlice.index ⟨1#usize,p1⟩ s = ok names)
    (zed : names.val.head? = some 122#u8) (two : p2.val = p1.val+1)
    (second : number_end s p2 = ok (some p3)) (third : number_end s p3 = ok (some p4))
    (register : (s.val[0]'(by omega) = 1#u8 ∧ p5.val = p4.val+1) ∨ (s.val[0]'(by omega) ≠ 1#u8 ∧ number_end s p4 = ok (some p5)))
    (data : uleb s p5 = ok (some w,p6)) (narrow : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from w = ok (.Ok w'))
    (sum : Usize.checked_add p6 w' = some p7) (rest : core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨1#usize⟩ names = ok tail) :
    cie_encodings s = read_letters s tail p6 p7 := by
  have start : core.slice.Slice.first s = ok (some (s.val[0]'(by omega))) := by
    simp [core.slice.Slice.first,List.head?_eq_getElem?,show 0 < s.val.length by omega]
  have letter : core.slice.Slice.first names = ok (some 122#u8) := by simp [core.slice.Slice.first,zed]
  have cap := p2.hBounds
  obtain ⟨p2',plus,wrap,is⟩ := Straight.plusSize p1 1#usize (by change _+1 ≤ _; rw [← two]; scalar_tac)
  obtain rfl : p2' = p2 := UScalar.eq_of_val_eq (is.trans two.symm)
  have same : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU8))
      (some 122#u8) (some 122#u8) = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
  unfold cie_encodings
  rw [start]
  rcases register with ⟨one,five⟩ | ⟨one,five⟩
  · obtain ⟨p5',plus5,wrap5,is5⟩ := Straight.plusSize p4 1#usize (by change _+1 ≤ _; rw [← five]; scalar_tac)
    obtain rfl : p5' = p5 := UScalar.eq_of_val_eq (is5.trans five.symm)
    simp only [one,core.option.Try.branch,bind_ok,bind_tc_ok,first,core.slice.index.Slice.index,cut,letter,same,Bool.false_eq_true,ite_false,ite_true,plus,wrap,lift,
      second,third,plus5,wrap5,data,narrow,core.result.Result.ok,sum,rest,uncurry]
  · simp only [one,core.option.Try.branch,bind_ok,bind_tc_ok,first,core.slice.index.Slice.index,cut,letter,same,Bool.false_eq_true,ite_false,ite_true,plus,wrap,lift,
      second,third,five,data,narrow,core.result.Result.ok,sum,rest,uncurry]

theorem encoding_plain {s : Slice Std.U8} (some_ : 1 < s.val.length) (none : s.val[1].val = 0) : fde_encoding s = ok (some 0#u8) := by
  have none : s.val[(1#usize : Std.Usize).val] = 0#u8 := UScalar.eq_of_val_eq none
  unfold fde_encoding
  rw [byte_get s 1#usize some_]
  simp only [core.option.Try.branch,bind_ok,none,ite_true]

theorem encoding_named {s : Slice Std.U8} (some_ : 1 < s.val.length) (named : s.val[1].val ≠ 0) {c : CieEncodings} (run : cie_encodings s = ok (some c)) :
    fde_encoding s = ok (some (c.fde.getD 0#u8)) := by
  have named : ¬ s.val[(1#usize : Std.Usize).val] = 0#u8 := fun h => named (by
    have : s.val[1] = 0#u8 := h
    rw [this]; rfl)
  unfold fde_encoding
  rw [byte_get s 1#usize some_]
  simp only [core.option.Try.branch,bind_ok,named,ite_false,run,lift]
  cases c.fde <;> rfl

theorem rest_letters {l names tail : List Std.U8} {z : Nat} (part : names = (l.drop 1).take (z-1)) (rest : tail = names.drop 1) :
    tail.drop 0 = (l.drop 2).take (z-2) := by
  subst part rest
  simp [List.drop_take,List.drop_drop,Nat.sub_sub]

/-- A CIE that the reference reads says the same to Bald. -/
theorem encoding_read {b : ByteArray} {t : Table} {o stop : Nat} {s : Slice Std.U8} (holds : Holds b o s.val)
    (size : o+s.val.length = stop) {m : Common} (run : common b t o stop = .ok m) :
    ∃ e, fde_encoding s = ok (some e) ∧ e.val = m.pointer := by
  have cap := s.property
  unfold common at run
  simp only [CoreLink.bind_ok,require_ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at run
  obtain ⟨_,⟨some_,version⟩,_,ends,⟨f,q⟩,first,⟨g,q'⟩,second,q'',third,run⟩ := run
  obtain ⟨z,low,lt,zero,other,names⟩ := letters_are holds size some_ ends
  rw [names] at run ends first
  have long : (((s.val.drop 1).take (z-1)).map fun x => Char.ofNat x.val).length = z-1 := by simp; omega
  rw [long] at ends first
  have byte0 : (b.get! o).toNat = (s.val[0]'(by omega)).val := by rw [get_bytes]; exact holds.same 0 (by omega)
  have byte1 : s.val[1]? = some (s.val[1]'(by omega)) := List.getElem?_eq_getElem _
  obtain ⟨_,fit⟩ := within_ok first
  obtain ⟨first,_⟩ := within_ok first
  obtain ⟨second,fit'⟩ := within_ok second
  have first := unsigned_ends _ first
  have second := signed_ends _ second
  have := first.low; have := second.low
  by_cases one : z = 1
  · subst one
    simp only [Nat.sub_self,List.take_zero,List.map_nil,List.isEmpty_nil,ite_true] at run
    cases run
    exact ⟨0#u8,encoding_plain (by omega) zero,rfl⟩
  have cons : (s.val.drop 1).take (z-1) = s.val[1]'(by omega) :: (s.val.drop 2).take (z-2) := by
    rw [List.drop_eq_getElem_cons (by omega),show z-1 = z-2+1 by omega,List.take_succ_cons]
  rw [cons] at run
  simp only [List.map_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false,List.head?_cons,List.tail_cons,CoreLink.bind_ok,require_ok,beq_iff_eq,
    Option.some.injEq,decide_eq_true_eq] at run
  obtain ⟨_,zed,⟨n,start⟩,data,_,inside,⟨out,r⟩,all,e⟩ := run
  cases e
  have zed := (letter_code _).2.2.2.2.2.2 zed
  simp only at inside all third data
  obtain ⟨data,fit3⟩ := within_ok data
  obtain ⟨p1,first_run,one1⟩ := text_end_run lt zero (z-1) 1#usize rfl (by change 1 ≤ _; omega) other
  obtain ⟨names_,cut,part⟩ := Stub.middle s 1#usize p1 (by change 1 ≤ _; omega) (by omega)
  obtain ⟨p2,plus,wrap,two⟩ := Straight.plusSize p1 1#usize (by change _+1 ≤ _; omega)
  have two : p2.val = z+1 := by have : p2.val = p1.val+1 := two; omega
  have second_run := number_end_run holds _ p2 (q-o) rfl (by rw [two,show o+(q-o) = q by omega,show o+(z+1) = o+(z-1)+2 by omega]; exact first) (by omega)
  obtain ⟨p3,second_run,three⟩ := second_run
  obtain ⟨p4,third_run,four⟩ := number_end_run holds _ p3 (q'-o) rfl (by rw [three,show o+(q-o) = q by omega,show o+(q'-o) = q' by omega]; exact second) (by omega)
  have count := (unsigned_ends _ data).low
  obtain ⟨more,p5,five,choose⟩ : q' ≤ q'' ∧ ∃ p5 : Std.Usize, p5.val = q''-o ∧
      ((s.val[0]'(by omega) = 1#u8 ∧ p5.val = p4.val+1) ∨ (s.val[0]'(by omega) ≠ 1#u8 ∧ number_end s p4 = ok (some p5))) := by
    unfold register at third
    rcases version with v | v
    · rw [v] at third byte0
      cases third
      obtain ⟨p5,_,_,is⟩ := Straight.plusSize p4 1#usize (by change _+1 ≤ _; omega)
      have is : p5.val = p4.val+1 := is
      exact ⟨by omega,p5,by omega,.inl ⟨UScalar.eq_of_val_eq byte0.symm,is⟩⟩
    · rw [v] at third byte0
      cases got : leb b stop q' with
      | error e => rw [got] at third; cases third
      | ok x =>
        obtain ⟨n,x⟩ := x
        rw [got] at third
        obtain rfl : x = q'' := by cases third; rfl
        obtain ⟨got,fit⟩ := within_ok got
        have ends := unsigned_ends _ got
        have := ends.low
        obtain ⟨p5,run,is⟩ := number_end_run holds _ p4 (x-o) rfl (by rw [four,show o+(q'-o) = q' by omega,show o+(x-o) = x by omega]; exact ends) (by omega)
        exact ⟨by omega,p5,is,.inr ⟨fun e => by rw [e] at byte0; exact absurd byte0 (by decide),run⟩⟩
  obtain ⟨w,p6,fourth_run,ws,six⟩ := number_run holds p5 (q := start-o) (by
    rw [five,show o+(q''-o) = q'' by omega,show o+(start-o) = start by omega]; exact data) (by omega)
  obtain ⟨w',narrow,ws'⟩ := small_size w (by omega)
  obtain ⟨p7,sum,seven⟩ := small_sum p6 w' (by omega)
  obtain ⟨tail,cut',part'⟩ := Stub.tail names_ 1#usize (by rw [part]; change 1 ≤ _; simp; omega)
  have tail_is : tail.val.drop 0 = (s.val.drop 2).take (z-2) := by
    exact rest_letters (by rw [← one1]; exact part) part'
  rw [show start = o+p6.val by omega] at all
  obtain ⟨c,last_run,cs⟩ := letters_run holds (e := p7) (by omega) (by omega) tail _ 0 p6 none none none _ tail_is (by omega) rfl all
  have named := encodings_run (by omega) first_run cut (by
    have part : names_.val = (s.val.drop 1).take (p1.val-1) := part
    rw [part,one1,cons,zed]; rfl) (by omega) second_run third_run choose fourth_run narrow sum cut'
  refine ⟨_,encoding_named (by omega) (other 1 (Nat.le_refl _) (by omega)) (named.trans ?_),cs.symm⟩
  unfold read_letters
  exact (Straight.pass rfl _).trans last_run

#print axioms encoding_read
end UnwindFrames
