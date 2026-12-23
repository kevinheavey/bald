import CieReader

/-! What a CIE says about its FDEs, for any record, and that the scanner and the patch's reader find it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_eh_frame_read bald_eh_frame_read.augmentation CieReader
set_option linter.unusedSimpArgs false
namespace CieRead

/-- What the augmentation gives: the FDE and LSDA encodings, and the offset and encoding of the personality. -/
structure Found where
  fde : Std.U8 := 0#u8
  lsda : Option Std.U8 := none
  personality : Option (Nat × Std.U8) := none

/-- A personality pointer. Its encoding gives its size. -/
def pointer (patch : Bool) (enc : Std.U8) (word : Nat) (s : At) : Except Fault At :=
  let k := enc.val % 16
  if k = 0 ∨ k = 8 ∧ patch = false then (take word s).map (·.2)
  else if k = 4 ∨ k = 12 then (take 8 s).map (·.2)
  else if k = 3 ∨ k = 11 then (take 4 s).map (·.2)
  else if k = 2 ∨ k = 10 then (take 2 s).map (·.2)
  else if k = 1 ∨ k = 9 then (number false s).map (·.2)
  else .error ⟨.UnsupportedPointerEncoding enc,s.off⟩

/-- The field that one letter stands for: `L`, `P` or `R`. `S`, `B` and `G` have none. -/
def field (patch : Bool) (word : Nat) (letter : Std.U8) (c : Found) (s : At) : Step Found :=
  if letter = 76#u8 then (byte s).map fun (b,s) => ({ c with lsda := some b },s)
  else if letter = 80#u8 then
    match byte s with
    | .error f => .error f
    | .ok (enc,s) => (pointer patch enc word s).map fun s' => (if patch then { c with personality := some (s.off,enc) } else c,s')
  else if letter = 82#u8 then (byte s).map fun (b,s) => ({ c with fde := b },s)
  else if letter = 83#u8 ∨ letter = 66#u8 ∨ letter = 71#u8 then .ok (c,s)
  else .error ⟨.UnsupportedAugmentation letter,s.off⟩

/-- The fields in order. LLD stops at the first `R`. -/
def fields (patch : Bool) (word : Nat) (first : Bool) : List Std.U8 → Found → At → Except Fault Found
  | [],c,_ => .ok c
  | l :: ls,c,s =>
    match field patch word l c s with
    | .error f => .error f
    | .ok (c,s) => if l = 82#u8 ∧ first then .ok c else fields patch word first ls c s

/-- The version and the augmentation string. Version 4 also gives the sizes of an address and of a segment selector. -/
def head (patch : Bool) (word : Nat) (first : Bool) (s : At) : Step (Std.U8 × Bytes) :=
  match byte s with
  | .error f => .error f
  | .ok (v,s) =>
    if patch = false ∧ v ≠ 1#u8 ∧ v ≠ 3#u8 ∧ ¬ (v = 4#u8 ∧ first = false) then .error ⟨.UnsupportedVersion v,8⟩
    else match letters s with
    | .error f => .error f
    | .ok (aug,s) =>
      if v = 4#u8 ∧ first = false then
        match take 2 s with
        | .error f => .error f
        | .ok (sizes,s) => if sizes.map (·.val) = [word,0] then .ok ((v,aug),s) else .error ⟨.UnsupportedVersion v,s.off⟩
      else .ok ((v,aug),s)

/-- The code alignment, the signed data alignment and the return address register, which is one byte in version 1. -/
def factors (v : Std.U8) (s : At) : Except Fault At :=
  match number false s with
  | .error f => .error f
  | .ok (_,s) =>
    match number true s with
    | .error f => .error f
    | .ok (_,s) => if v = 1#u8 then (byte s).map (·.2) else (number false s).map (·.2)

/-- The augmentation data after its length. -/
def data (s : At) : Except Fault At :=
  match number false s with
  | .error f => .error f
  | .ok (n,s) => (take n.toNat s).map fun (l,_) => ⟨l,s.off⟩

/-- A CIE, from its length field on. -/
def cie (patch : Bool) (word : Nat) (first : Bool) (l : Bytes) : Except Fault (Found × Bool) :=
  if l.length < 8 then .error ⟨.Truncated,0⟩
  else match head patch word first ⟨l.drop 8,8⟩ with
  | .error f => .error f
  | .ok ((v,aug),s) =>
    match factors v s with
    | .error f => .error f
    | .ok s =>
      if aug.head? = some 122#u8 then
        match data s with
        | .error f => .error f
        | .ok s => (fields patch word first (aug.drop 1) {} s).map (·,true)
      else match patch,aug.head? with
      | true,some letter => .error ⟨.UnsupportedAugmentation letter,s.off⟩
      | _,_ => (fields patch word first aug {} s).map (·,false)

/-- The crate's `Cie` holds what was found. -/
def Holds (c : Found) (x : Cie) : Prop :=
  x.fde = c.fde ∧ x.lsda = c.lsda ∧ x.personality.map (fun p => (p.1.val,p.2)) = c.personality

def first : AugmentationScan → Bool
  | .All => false
  | .UntilFirstR => true

/-- An answer without the reader. -/
def Gives {α β : Type} (same : α → β → Prop) (x : Except Fault α) (out : core.result.Result β CieError) : Prop :=
  match x,out with
  | .ok a,.Ok b => same a b
  | .error f,.Err e => Reports e f
  | _,_ => False

private theorem low (enc : Std.U8) : (enc &&& 15#u8).val = enc.val % 16 := by
  rw [UScalar.val_and]
  exact Nat.and_two_pow_sub_one_eq_mod enc.val 4

private theorem pointer_exact (patch : Bool) {r : Reader} {s : At} (h : Reads r s) (enc : Std.U8) (word : Std.Usize) :
    ∃ out, Reader.skip_encoded_ptr patch r enc word = ok out ∧
      Agrees (fun _ (_ : Unit) => True) ((pointer patch enc word.val s).map fun s => ((),s)) out := by
  have small : (enc &&& 15#u8).val < 16 := by rw [low]; omega
  have skip (n : Std.Usize) : ∃ out, Reader.skip r n = ok out ∧ Agrees (fun _ (_ : Unit) => True) (((take n.val s).map (·.2)).map fun s => ((),s)) out := by
    obtain ⟨out,run,is⟩ := skip_exact h n
    refine ⟨out,run,?_⟩
    rcases is.split with ⟨f,e,r',x,rfl,said⟩ | ⟨a,s',b,r',x,rfl,-,at_⟩
    · rw [x]; exact said
    · rw [x]; exact ⟨trivial,at_⟩
  have leb : ∃ out, (do let (r1,r2) ← Reader.uleb r
                        let r3 ← core.result.Result.map (Reader.skip_encoded_ptr.closure.Insts.CoreOpsFunctionFnOnceTupleU64Tuple patch) r1 ()
                        ok (r3,r2)) = ok out ∧
      Agrees (fun _ (_ : Unit) => True) (((number false s).map (·.2)).map fun s => ((),s)) out := by
    obtain ⟨out,run,is⟩ := unsigned_exact h
    rcases is.split with ⟨f,e,r',x,rfl,said⟩ | ⟨a,s',b,r',x,rfl,-,at_⟩
    · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,core.result.Result.map],by rw [x]; exact said⟩
    · exact ⟨(.Ok (),r'),by simp only [run,bind_ok,uncurry,core.result.Result.map,bind_tc_ok,
        Reader.skip_encoded_ptr.closure.Insts.CoreOpsFunctionFnOnceTupleU64Tuple.call_once],by rw [x]; exact ⟨trivial,at_⟩⟩
  obtain ⟨e8,fail,is8⟩ := fail_exact h (.UnsupportedPointerEncoding enc)
  have k := low enc
  unfold Reader.skip_encoded_ptr pointer
  simp only [lift,bind_ok]
  rw [← k]
  generalize enc &&& 15#u8 = i at small
  obtain ⟨n,isn⟩ : ∃ n, i.val = n := ⟨_,rfl⟩
  rw [isn] at small ⊢
  have is (m : Std.U8) (e : n = m.val) : i = m := UScalar.eq_of_val_eq (isn.trans e)
  have bad : ∃ out, (do let ce ← Reader.fail r (.UnsupportedPointerEncoding enc); ok (core.result.Result.Err ce,r)) = ok out ∧
      Agrees (fun _ (_ : Unit) => True) ((Except.error ⟨.UnsupportedPointerEncoding enc,s.off⟩ : Except Fault At).map fun s => ((),s)) out :=
    ⟨(.Err e8,r),by simp only [fail,bind_ok],is8⟩
  interval_cases n
  · rw [is 0#u8 (by simp)]; exact skip word
  · rw [is 1#u8 (by simp)]; exact leb
  · rw [is 2#u8 (by simp)]; exact skip 2#usize
  · rw [is 3#u8 (by simp)]; exact skip 4#usize
  · rw [is 4#u8 (by simp)]; exact skip 8#usize
  · rw [is 5#u8 (by simp)]; exact bad
  · rw [is 6#u8 (by simp)]; exact bad
  · rw [is 7#u8 (by simp)]; exact bad
  · rw [is 8#u8 (by simp)]
    cases patch
    · exact skip word
    · exact bad
  · rw [is 9#u8 (by simp)]; exact leb
  · rw [is 10#u8 (by simp)]; exact skip 2#usize
  · rw [is 11#u8 (by simp)]; exact skip 4#usize
  · rw [is 12#u8 (by simp)]; exact skip 8#usize
  · rw [is 13#u8 (by simp)]; exact bad
  · rw [is 14#u8 (by simp)]; exact bad
  · rw [is 15#u8 (by simp)]; exact bad

/-- What the crate holds agrees, and so does the flag that it keeps. -/
def Same (flag : Bool) (c : Found) (x : Cie) : Prop := Holds c x ∧ x.augmented = flag

private theorem field_exact (patch : Bool) (letter : Std.U8) {r : Reader} {s : At} (h : Reads r s) (word : Std.Usize) {c : Found} {x : Cie} {flag : Bool}
    (holds : Same flag c x) : ∃ out, augmentation.field patch letter r word x = ok out ∧ Agrees (Same flag) (field patch word.val letter c s) out := by
  obtain ⟨⟨fde,lsda,personality⟩,flagged⟩ := id holds
  obtain ⟨out,run,is⟩ := byte_exact h
  unfold augmentation.field
  split
  · change ∃ out, _ ∧ Agrees _ (field patch word.val 76#u8 c s) out
    rw [show field patch word.val 76#u8 c s = _ from ite_eq_left rfl]
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,rfl,at_⟩
    · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
    · exact ⟨(.Ok { x with lsda := some a },r'),by simp only [run,bind_ok,uncurry,goes],by rw [y]; exact ⟨⟨⟨fde,rfl,personality⟩,flagged⟩,at_⟩⟩
  · change ∃ out, _ ∧ Agrees _ (field patch word.val 80#u8 c s) out
    rw [show field patch word.val 80#u8 c s = _ from (ite_eq_right (by decide)).trans (ite_eq_left rfl)]
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,rfl,at_⟩
    · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
    · obtain ⟨p,here,isp⟩ := position_exact at_
      obtain ⟨out,skip,is⟩ := pointer_exact patch at_ a word
      simp only [run,bind_ok,uncurry,goes,y]
      cases z : pointer patch a word.val s' with
      | error f =>
        rw [z] at is
        rcases is.split with ⟨f',e,r'',y',rfl,said⟩ | ⟨a,s',b,r'',y',rfl,-,at_⟩
        · cases y'
          cases patch
          · exact ⟨(.Err e,r''),by simp only [bind_ok,uncurry,Bool.false_eq_true,ite_false,skip,stops,raises],said⟩
          · exact ⟨(.Err e,r''),by simp only [bind_ok,uncurry,ite_true,here,skip,stops,raises],said⟩
        · cases y'
      | ok s'' =>
        rw [z] at is
        rcases is.split with ⟨f',e,r'',y',rfl,said⟩ | ⟨a,s',b,r'',y',rfl,-,at_⟩
        · cases y'
        · cases y'
          cases patch
          · exact ⟨(.Ok { x with personality := x.personality },r''),by simp only [bind_ok,uncurry,Bool.false_eq_true,ite_false,skip,goes],holds,at_⟩
          · refine ⟨(.Ok { x with personality := some (p,_) },r''),by simp only [bind_ok,uncurry,ite_true,here,skip,goes]; rfl,⟨⟨fde,lsda,?_⟩,flagged⟩,at_⟩
            simp [isp]
  · change ∃ out, _ ∧ Agrees _ (field patch word.val 82#u8 c s) out
    rw [show field patch word.val 82#u8 c s = _ from (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left rfl))]
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,rfl,at_⟩
    · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
    · exact ⟨(.Ok { x with fde := a },r'),by simp only [run,bind_ok,uncurry,goes],by rw [y]; exact ⟨⟨⟨rfl,lsda,personality⟩,flagged⟩,at_⟩⟩
  · change ∃ out, _ ∧ Agrees _ (field patch word.val 83#u8 c s) out
    rw [show field patch word.val 83#u8 c s = .ok (c,s) from
      (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left (by decide))))]
    exact ⟨(.Ok x,r),rfl,holds,h⟩
  · change ∃ out, _ ∧ Agrees _ (field patch word.val 66#u8 c s) out
    rw [show field patch word.val 66#u8 c s = .ok (c,s) from
      (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left (by decide))))]
    exact ⟨(.Ok x,r),rfl,holds,h⟩
  · change ∃ out, _ ∧ Agrees _ (field patch word.val 71#u8 c s) out
    rw [show field patch word.val 71#u8 c s = .ok (c,s) from
      (ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans ((ite_eq_right (by decide)).trans (ite_eq_left (by decide))))]
    exact ⟨(.Ok x,r),rfl,holds,h⟩
  · rename_i a b g d e f
    have a : ¬ letter = 76#u8 := a
    have b : ¬ letter = 80#u8 := b
    have g : ¬ letter = 82#u8 := g
    obtain ⟨e8,fail,is8⟩ := fail_exact h (.UnsupportedAugmentation letter)
    refine ⟨(.Err e8,r),by simp only [fail,bind_ok],?_⟩
    rw [field,ite_eq_right a,ite_eq_right b,ite_eq_right g,ite_eq_right (fun g => by rcases g with g | g | g; exacts [d g,e g,f g])]
    exact is8

private theorem scan_exact (scan : AugmentationScan) :
    AugmentationScan.Insts.CoreCmpPartialEqAugmentationScan.eq scan .UntilFirstR = ok (first scan) ∧
      AugmentationScan.Insts.CoreCmpPartialEqAugmentationScan.eq scan .All = ok (!first scan) := by
  cases scan <;> simp [AugmentationScan.Insts.CoreCmpPartialEqAugmentationScan.eq,first,Discriminant.read_discriminant,AugmentationScan.read_discriminant]

private theorem fields_exact (patch : Bool) (word : Std.Usize) (scan : AugmentationScan) (aug : Slice Std.U8) {flag : Bool} :
    ∀ (n i : Nat) {r : Reader} {s : At} {c : Found} {x : Cie}, i + n = aug.val.length → Reads r s → Same flag c x →
      ∃ out r', letters_loop patch ⟨aug,i⟩ r word scan x = ok (out,r') ∧ Gives (Same flag) (fields patch word.val (first scan) (aug.val.drop i) c s) out := by
  intro n
  induction n with
  | zero =>
    intro i r s c x whole _ holds
    refine ⟨.Ok x,r,?_,by rw [List.drop_eq_nil_of_le (by omega)]; exact holds⟩
    have stop : core.slice.iter.IteratorSliceIter.next ⟨aug,i⟩ = ok (none,⟨aug,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,show ¬ i < aug.val.length by omega]
    rw [letters_loop,loop.eq_def]
    simp only [letters_loop.body,stop,bind_ok,uncurry]
  | succ n ih =>
    intro i r s c x whole reads holds
    have lt : i < aug.val.length := by omega
    have next : core.slice.iter.IteratorSliceIter.next ⟨aug,i⟩ = ok (some aug.val[i],⟨aug,i + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      rfl
    obtain ⟨out,run,is⟩ := field_exact patch aug.val[i] reads word holds
    rw [List.drop_eq_getElem_cons lt,fields]
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,holds',reads'⟩
    · refine ⟨.Err e,r',?_,by rw [y]; exact said⟩
      rw [letters_loop,loop.eq_def]
      simp only [letters_loop.body,next,run,bind_ok,uncurry,stops,raises]
    · have body : letters_loop.body patch word scan ⟨aug,i⟩ r x =
          if aug.val[i] = 82#u8 ∧ first scan = true then ok (.done (.Ok b,r')) else ok (.cont (⟨aug,i + 1⟩,r',b)) := by
        have eq := (scan_exact scan).1
        generalize aug.val[i] = l at run next
        simp only [letters_loop.body,next,run,bind_ok,uncurry,goes,eq]
        by_cases l_ : l = 82#u8 <;> cases first scan <;> simp [l_]
      by_cases last : aug.val[i] = 82#u8 ∧ first scan = true
      · rw [ite_eq_left last] at body
        refine ⟨.Ok b,r',?_,?_⟩
        · rw [letters_loop,loop.eq_def]
          simp only [body,bind_ok]
        · rw [y]
          change Gives _ (if _ then _ else _) _
          rw [ite_eq_left last]
          exact holds'
      · rw [ite_eq_right last] at body
        obtain ⟨out,r'',rest,is⟩ := ih (i + 1) (by omega) reads' holds'
        refine ⟨out,r'',?_,?_⟩
        · rw [← rest,letters_loop,loop.eq_def]
          simp only [body,bind_ok]
          rfl
        · rw [y]
          change Gives _ (if _ then _ else _) _
          rw [ite_eq_right last]
          exact is

private theorem factors_exact {r : Reader} {s : At} (h : Reads r s) (v : Std.U8) :
    ∃ out, augmentation.factors r v = ok out ∧ Agrees (fun _ (_ : Unit) => True) ((factors v s).map fun s => ((),s)) out := by
  unfold augmentation.factors factors
  obtain ⟨out,run,is⟩ := unsigned_exact h
  rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,-,at_⟩
  · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
  simp only [run,bind_ok,uncurry,goes,y]
  obtain ⟨out,run,is⟩ := alignment_exact at_
  rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,-,at_⟩
  · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
  simp only [run,bind_ok,uncurry,goes,y]
  by_cases one : v = 1#u8
  · simp only [one,ite_true]
    obtain ⟨out,run,is⟩ := byte_exact at_
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,-,at_⟩
    · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
    · exact ⟨(.Ok (),r'),by simp only [run,bind_ok,uncurry,goes],by rw [y]; exact ⟨trivial,at_⟩⟩
  · simp only [one,ite_false]
    obtain ⟨out,run,is⟩ := unsigned_exact at_
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,-,at_⟩
    · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
    · exact ⟨(.Ok (),r'),by simp only [run,bind_ok,uncurry,goes],by rw [y]; exact ⟨trivial,at_⟩⟩

private theorem data_exact {r : Reader} {s : At} (h : Reads r s) :
    ∃ out r', augmentation.augmentation_data r = ok (out,r') ∧ Gives (fun s d => Reads d s) (data s) out := by
  unfold augmentation.augmentation_data data
  obtain ⟨out,run,is⟩ := unsigned_exact h
  rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,same,at_⟩
  · exact ⟨.Err e,r',by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
  simp only [run,bind_ok,uncurry,goes,y]
  have na : a.toNat = b.val := by rw [same]; rfl
  rw [na]
  obtain ⟨t,conv,low,high⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec b)
  simp only [conv,bind_ok]
  by_cases fits : b.val ≤ Std.Usize.max
  · obtain ⟨n,rfl,isn⟩ := low fits
    obtain ⟨p,here,isp⟩ := position_exact at_
    simp only [core.result.Result.map_err,bind_ok,goes,here]
    rw [← isn]
    obtain ⟨out,run,is⟩ := bytes_exact at_ n
    rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s'',b,r',y,rfl,same,at'⟩
    · exact ⟨.Err e,r',by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
    · refine ⟨.Ok ⟨⟨b,0#usize⟩,p⟩,r',by simp only [run,bind_ok,uncurry,goes,Reader.new,bald_eh_frame_read.bald_binary_read.Cursor.new],?_⟩
      rw [y]
      have short : a.length ≤ s'.rest.length := by
        unfold take at y
        split at y
        · cases y; simp
        · cases y
      refine ⟨by simp,?_,?_,?_⟩
      · change b.val.drop 0 = a; rw [List.drop_zero]; exact same
      · change p.val + 0 = s'.off; exact isp
      · change s'.off + a.length ≤ _; have := at_.2.2.2; omega
  · obtain ⟨e,fail,is⟩ := fail_exact at_ .Truncated
    rw [high (by omega)]
    refine ⟨.Err e,r',?_,?_⟩
    · simp only [core.result.Result.map_err,augmentation_data.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorCieError.call_once,fail,bind_ok,
        bind_tc_ok,stops,raises]
    · have := at_.2.2.2
      rw [take,ite_eq_right (by omega)]
      exact is

/-- What follows the version: the letters and, in GNU's version 4, the sizes. -/
private def tail (word : Nat) (v : Std.U8) (sized : Bool) (s : At) : Step (Std.U8 × Bytes) :=
  match letters s with
  | .error f => .error f
  | .ok (aug,s) =>
    if sized then
      match take 2 s with
      | .error f => .error f
      | .ok (sizes,s) => if sizes.map (·.val) = [word,0] then .ok ((v,aug),s) else .error ⟨.UnsupportedVersion v,s.off⟩
    else .ok ((v,aug),s)

def Both (a : Std.U8 × Bytes) (b : Std.U8 × Slice Std.U8) : Prop := b.1 = a.1 ∧ b.2.val = a.2

private theorem tail_exact {r : Reader} {s : At} (h : Reads r s) (word : Std.Usize) (v : Std.U8) (sized : Bool) :
    ∃ out, (do
      let (r3, r4) ← Reader.skip_cstr r
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        if sized
        then
          let (r5, r6) ← Reader.bytes r4 2#usize
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let i ← Slice.index_usize val2 0#usize
            let i1 ← lift (core.convert.num.FromUsizeU8.from i)
            if i1 != word
            then
              let ce ← Reader.fail r6 (CieErrorKind.UnsupportedVersion v)
              ok (core.result.Result.Err ce, r6)
            else
              let i2 ← Slice.index_usize val2 1#usize
              if i2 != 0#u8
              then
                let ce ← Reader.fail r6 (CieErrorKind.UnsupportedVersion v)
                ok (core.result.Result.Err ce, r6)
              else ok (core.result.Result.Ok (v, val1), r6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Std.U8 × (Slice Std.U8))
              (core.convert.FromSame CieError) residual
            ok (r7, r6)
        else ok (core.result.Result.Ok (v, val1), r4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual (Std.U8 × (Slice Std.U8))
          (core.convert.FromSame CieError) residual
        ok (r5, r4)) = ok out ∧ Agrees Both (tail word.val v sized s) out := by
  unfold tail
  obtain ⟨out,run,is⟩ := letters_exact h
  rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨a,s',b,r',y,rfl,same,at_⟩
  · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
  simp only [run,bind_ok,uncurry,goes,y]
  cases sized with
  | false => exact ⟨(.Ok (v,b),r'),rfl,⟨rfl,same⟩,at_⟩
  | true =>
    simp only [ite_true]
    obtain ⟨out,run,is⟩ := bytes_exact at_ 2#usize
    have two : (2#usize : Std.Usize).val = 2 := by simp
    rw [two] at is
    rcases is.split with ⟨f,e,r'',y',rfl,said⟩ | ⟨p,s'',q,r'',y',rfl,same',at'⟩
    · exact ⟨(.Err e,r''),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y']; exact said⟩
    simp only [run,bind_ok,uncurry,goes,y']
    have len : p.length = 2 := by
      unfold take at y'
      split at y'
      · cases y'; simp; omega
      · cases y'
    obtain ⟨x,z,rfl⟩ := List.length_eq_two.mp len
    have g0 : Slice.index_usize q 0#usize = ok x := by simp [Slice.index_usize,same']
    have g1 : Slice.index_usize q 1#usize = ok z := by simp [Slice.index_usize,same']
    obtain ⟨e,fail,is⟩ := fail_exact at' (.UnsupportedVersion v)
    have wx : (core.convert.num.FromUsizeU8.from x).val = x.val := by simp
    by_cases w : x.val = word.val
    · have w' : (core.convert.num.FromUsizeU8.from x != word) = false := by
        have : core.convert.num.FromUsizeU8.from x = word := UScalar.eq_of_val_eq (by omega)
        simp [this]
      by_cases n : z.val = 0
      · have n' : (z != 0#u8) = false := by
          have : z = 0#u8 := UScalar.eq_of_val_eq (by simp [n])
          simp [this]
        refine ⟨(.Ok (v,b),r''),by simp only [g0,g1,bind_ok,lift,w',n',Bool.false_eq_true,ite_false],?_⟩
        rw [ite_eq_left (by simp [w,n])]
        exact ⟨⟨rfl,same⟩,at'⟩
      · have n' : (z != 0#u8) = true := by
          have : z ≠ 0#u8 := fun h => n (by simp [h])
          simp [this]
        refine ⟨(.Err e,r''),by simp only [g0,g1,bind_ok,lift,w',n',Bool.false_eq_true,ite_false,ite_true,fail],?_⟩
        rw [ite_eq_right (by simp [n])]
        exact is
    · have w' : (core.convert.num.FromUsizeU8.from x != word) = true := by
        have : core.convert.num.FromUsizeU8.from x ≠ word := fun h => w (by rw [← h]; exact wx.symm)
        simp [this]
      refine ⟨(.Err e,r''),by simp only [g0,bind_ok,lift,w',ite_true,fail],?_⟩
      rw [ite_eq_right (by simp [w])]
      exact is

private theorem head_exact (patch : Bool) {r : Reader} {s : At} (h : Reads r s) (word : Std.Usize) (scan : AugmentationScan) :
    ∃ out, version_and_letters patch r word scan = ok out ∧ Agrees Both (head patch word.val (first scan) s) out := by
  unfold version_and_letters head
  obtain ⟨out,run,is⟩ := byte_exact h
  rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨v,s',b,r',y,rfl,rfl,at_⟩
  · exact ⟨(.Err e,r'),by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
  simp only [run,bind_ok,uncurry,goes,y,(scan_exact scan).2]
  obtain ⟨sized,iss⟩ : ∃ z : Bool, z = decide (v = 4#u8 ∧ first scan = false) := ⟨_,rfl⟩
  have four : (if v = 4#u8 then ok (!first scan) else ok false : Result Bool) = ok sized := by
    rw [iss]
    by_cases f : v = 4#u8 <;> cases first scan <;> simp [f]
  have same : (match letters s' with
      | .error f => .error f
      | .ok (aug,s) =>
        if v = 4#u8 ∧ first scan = false then
          match take 2 s with
          | .error f => .error f
          | .ok (sizes,s) => if sizes.map (·.val) = [word.val,0] then .ok ((v,aug),s) else .error ⟨.UnsupportedVersion v,s.off⟩
        else .ok ((v,aug),s) : Step (Std.U8 × Bytes)) = tail word.val v sized s' := by
    unfold tail
    simp only [iss,decide_eq_true_eq]
  obtain ⟨out,run,is⟩ := tail_exact at_ word v sized
  rw [same,four]
  simp only [bind_ok]
  cases patch with
  | true => exact ⟨out,run,by rw [ite_eq_right (by simp)]; exact is⟩
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    split
    · exact ⟨out,by simp only [bind_ok,ite_true]; exact run,by rw [ite_eq_right (fun g => g.2.1 rfl)]; exact is⟩
    · exact ⟨out,by simp only [bind_ok,ite_true]; exact run,by rw [ite_eq_right (fun g => g.2.2.1 rfl)]; exact is⟩
    · rename_i one three
      have one : ¬ v = 1#u8 := one
      have three : ¬ v = 3#u8 := three
      simp only [bind_ok,Bool.false_eq_true,ite_false]
      by_cases z : v = 4#u8 ∧ first scan = false
      · have : sized = true := by rw [iss]; exact decide_eq_true z
        subst this
        exact ⟨out,run,by rw [ite_eq_right (fun g => g.2.2.2 z)]; exact is⟩
      · have : sized = false := by rw [iss]; exact decide_eq_false z
        subst this
        refine ⟨(.Err ⟨8#u32,.UnsupportedVersion v⟩,r'),rfl,?_⟩
        rw [ite_eq_left ⟨by trivial,one,three,z⟩]
        exact ⟨by trivial,by simp⟩

/-- The parser reads what the list reader does, or reports the same error at the same offset. -/
theorem parse_exact (patch : Bool) (l : Slice Std.U8) (word : Std.Usize) (scan : AugmentationScan) :
    ∃ out, parse_cie patch l word scan = ok out ∧
      Gives (fun c x => Holds c.1 x ∧ x.augmented = c.2) (cie patch word.val (first scan) l.val) out := by
  have top := l.property
  have eight : (8#usize : Std.Usize).val = 8 := by simp
  unfold parse_cie cie
  by_cases short : l.val.length < 8
  · have none_ : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) l ⟨8#usize⟩ = ok none := by
      refine ite_eq_right ?_
      change ¬ (8#usize : Std.Usize).val ≤ l.val.length
      omega
    refine ⟨.Err ⟨0#u32,.Truncated⟩,by simp only [none_,bind_ok,core.option.Option.ok_or,stops,raises],?_⟩
    rw [ite_eq_left short]
    exact ⟨rfl,by simp⟩
  obtain ⟨body,get,isb⟩ : ∃ body, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) l ⟨8#usize⟩ = ok (some body) ∧
      body.val = l.val.drop 8 := by
    refine ⟨_,ite_eq_left (show (8#usize : Std.Usize).val ≤ l.val.length by omega),?_⟩
    simp
  have reads : Reads ⟨⟨body,0#usize⟩,8#usize⟩ ⟨l.val.drop 8,8⟩ :=
    ⟨by simp,by change body.val.drop 0 = _; rw [List.drop_zero,isb],by simp,by simp; omega⟩
  rw [ite_eq_right short]
  simp only [get,bind_ok,core.option.Option.ok_or,goes,Reader.new,bald_eh_frame_read.bald_binary_read.Cursor.new]
  obtain ⟨out,run,is⟩ := head_exact patch reads word scan
  rcases is.split with ⟨f,e,r',y,rfl,said⟩ | ⟨⟨v,aug⟩,s,⟨v',letters⟩,r',y,rfl,⟨rfl,same⟩,at_⟩
  · exact ⟨.Err e,by simp only [run,bind_ok,uncurry,stops,raises],by rw [y]; exact said⟩
  have same : letters.val = aug := same
  simp only [run,bind_ok,uncurry,goes,y]
  obtain ⟨out,run,is⟩ := factors_exact at_ v'
  cases fs : factors v' s with
  | error f =>
    rw [fs] at is
    rcases is.split with ⟨f',e,r'',y',rfl,said⟩ | ⟨a,s',b,r'',y',-,-,-⟩
    · cases y'
      exact ⟨.Err e,by simp only [run,bind_ok,uncurry,stops,raises],said⟩
    · cases y'
  | ok s' =>
    rw [fs] at is
    rcases is.split with ⟨f',e,r'',y',-,-⟩ | ⟨a,s'',b,r'',y',rfl,-,at'⟩
    · cases y'
    cases y'
    simp only [run,bind_ok,uncurry,goes]
    have none_ : Cie.Insts.CoreDefaultDefault.default = ok ⟨0#u8,none,none,false⟩ := by
      simp [Cie.Insts.CoreDefaultDefault.default,core.default.DefaultU8.default,core.default.DefaultBool.default]
      rfl
    have zero : augmentation.DW_EH_PE_ABSPTR = 0#u8 := by simp [augmentation.DW_EH_PE_ABSPTR]
    have whole : letters.val.length ≤ Std.Usize.max := letters.property
    -- The fields of the letters from `k` on.
    have finish (k : Std.Usize) (flag : Bool) {r : Reader} {s : At} (le : k.val ≤ letters.val.length) (reads : Reads r s) :
        ∃ t out r', core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) letters ⟨k⟩ = ok t ∧
          augmentation.letters patch t r word scan ⟨0#u8,none,none,flag⟩ = ok (out,r') ∧
          Gives (Same flag) (fields patch word.val (first scan) (aug.drop k.val) {} s) out := by
      obtain ⟨t,cut,tv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨k⟩ letters le)
      have tv : t.val = aug.drop k.val := by rw [← same]; exact tv
      obtain ⟨out,r',run,is⟩ := fields_exact patch word scan t (flag := flag) t.val.length 0 (c := {}) (x := ⟨0#u8,none,none,flag⟩)
        (by omega) reads ⟨⟨rfl,rfl,rfl⟩,rfl⟩
      rw [List.drop_zero,tv] at is
      refine ⟨t,out,r',cut,?_,is⟩
      unfold augmentation.letters
      simpa [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter] using run
    have flagged {flag : Bool} {x : Except Fault Found} {out : core.result.Result Cie CieError} (h : Gives (Same flag) x out) :
        Gives (fun c x => Holds c.1 x ∧ x.augmented = c.2) (x.map (·,flag)) out := by
      cases x <;> cases out <;> exact h
    have start : core.slice.Slice.first letters = ok aug.head? := by rw [core.slice.Slice.first,same]
    simp only [start,bind_ok]
    by_cases z : aug.head? = some 122#u8
    · have sized : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) aug.head? (some 122#u8) = ok true := by
        rw [z]; simp [core.option.PartialEqOption.eq,core.cmp.PartialEqShared,core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq]
      have one : (core.convert.num.FromUsizeBool.from true).val = 1 := by simp [core.convert.num.FromUsizeBool.from]
      rw [ite_eq_left z]
      obtain ⟨out,r3,got,is⟩ := data_exact at'
      cases d : data s' with
      | error f =>
        rw [d] at is
        cases out with
        | Ok _ => exact is.elim
        | Err e => exact ⟨.Err e,by cases patch <;> simp only [sized,got,bind_ok,uncurry,ite_true,Bool.false_eq_true,ite_false,stops,raises],is⟩
      | ok s3 =>
        rw [d] at is
        cases out with
        | Err _ => exact is.elim
        | Ok r4 =>
          have is : Reads r4 s3 := is
          obtain ⟨t,out,r5,cut,go,is⟩ := finish (core.convert.num.FromUsizeBool.from true) true (by
            rw [one,same]
            cases aug with
            | nil => cases z
            | cons _ _ => simp) is
          rw [one] at is
          exact ⟨out,by cases patch <;> simp only [sized,got,bind_ok,uncurry,ite_true,Bool.false_eq_true,ite_false,goes,none_,zero,lift,cut,go],flagged is⟩
    · have sized : core.option.PartialEqOption.eq (core.cmp.PartialEqShared core.cmp.PartialEqU8) aug.head? (some 122#u8) = ok false := by
        cases h : aug.head? with
        | none => simp [core.option.PartialEqOption.eq]
        | some b =>
          rw [h] at z
          have : b ≠ 122#u8 := fun e => z (by rw [e])
          simp [core.option.PartialEqOption.eq,core.cmp.PartialEqShared,core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,this]
      have none' : (core.convert.num.FromUsizeBool.from false).val = 0 := by simp [core.convert.num.FromUsizeBool.from]
      rw [ite_eq_right z]
      obtain ⟨t,out,r5,cut,go,is⟩ := finish (core.convert.num.FromUsizeBool.from false) false (by omega) at'
      rw [none',List.drop_zero] at is
      cases patch with
      | false => exact ⟨out,by simp only [sized,bind_ok,uncurry,Bool.false_eq_true,ite_false,none_,zero,lift,cut,go],flagged is⟩
      | true =>
        cases h : aug.head? with
        | none =>
          rw [h] at sized
          exact ⟨out,by simp only [sized,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,none_,zero,lift,cut,go],flagged is⟩
        | some letter =>
          rw [h] at sized
          obtain ⟨e,fail,is⟩ := fail_exact at' (.UnsupportedAugmentation letter)
          exact ⟨.Err e,by simp only [sized,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,fail],is⟩

/-- One byte that ends its number. -/
private theorem number_one (signed : Bool) (b : Std.U8) (r : Bytes) (o : Nat) (last : b.val < 128) :
    ∃ v, number signed ⟨b :: r,o⟩ = .ok (v,⟨r,o + 1⟩) ∧ (signed = false → v = b.val) := by
  have start : bald_binary_read.Open (b :: r) 0 := ⟨by simp,by simp⟩
  have is := bald_binary_read.decoded_end (signed := signed) start (by simp) (by decide) (by simpa using last)
  have small : b.val % 128 = b.val := Nat.mod_eq_of_lt last
  have one : (b :: r).take (0 + 1) = [b] := rfl
  have n : bald_binary_read.number signed [b] = b.val - if signed = true ∧ 64 ≤ b.val then 128 else 0 := by
    simp [bald_binary_read.number,bald_binary_read.value,small]
  have fits : bald_binary_read.fits signed (bald_binary_read.number signed [b]) := by
    rw [n]
    cases signed <;> simp only [bald_binary_read.fits,Bool.false_eq_true,false_and,true_and,ite_true,ite_false] <;> (try split) <;> omega
  rw [one,ite_eq_left fits] at is
  refine ⟨_,by simp only [number,is]; rfl,fun h => ?_⟩
  rw [n,h]; simp

/-- The scanner's short cut for the common record gives what the parser would. -/
private theorem common (word : Nat) (scan : Bool) (l : Bytes) (a b g e : Std.U8) (rest : Bytes)
    (shape : l.drop 8 = 1#u8 :: 122#u8 :: 82#u8 :: 0#u8 :: a :: b :: g :: 1#u8 :: e :: rest) (ha : a.val < 128) (hb : b.val < 128) :
    cie false word scan l = .ok ({ fde := e },true) := by
  have long : ¬ l.length < 8 := fun h => by rw [List.drop_eq_nil_of_le (by omega)] at shape; cases shape
  obtain ⟨_,n1,_⟩ := number_one false a (b :: g :: 1#u8 :: e :: rest) 12 ha
  obtain ⟨_,n2,_⟩ := number_one true b (g :: 1#u8 :: e :: rest) 13 hb
  obtain ⟨v,n3,is⟩ := number_one false 1#u8 (e :: rest) 15 (by simp)
  have is : v.toNat = 1 := by rw [is rfl]; simp
  unfold cie
  rw [ite_eq_right long,shape]
  have h : head false word scan ⟨1#u8 :: 122#u8 :: 82#u8 :: 0#u8 :: a :: b :: g :: 1#u8 :: e :: rest,8⟩ =
      .ok ((1#u8,[122#u8,82#u8]),⟨a :: b :: g :: 1#u8 :: e :: rest,12⟩) := by
    simp [head,byte,CieReader.letters,List.findIdx_cons]
  have f : factors 1#u8 ⟨a :: b :: g :: 1#u8 :: e :: rest,12⟩ = .ok ⟨1#u8 :: e :: rest,15⟩ := by
    simp only [factors,n1,n2]
    simp [byte,Except.map]
  have d : data ⟨1#u8 :: e :: rest,15⟩ = .ok ⟨[e],16⟩ := by
    simp only [data,n3,is]
    simp [take,Except.map]
  simp only [h,f,d]
  cases scan <;> simp [fields,field,byte,Except.map]

/-- The FDE encoding of a record, for GNU ld and LLD. -/
theorem encoding_exact (l : Slice Std.U8) (word : Std.Usize) (scan : AugmentationScan) :
    ∃ out, fde_encoding l word scan = ok out ∧ Gives (fun c x => x = c.1.fde) (cie false word.val (first scan) l.val) out := by
  have full : ∃ out, parse_cie_full l word scan = ok out ∧ Gives (fun c x => x = c.1.fde) (cie false word.val (first scan) l.val) out := by
    obtain ⟨out,run,is⟩ := parse_exact false l word scan
    unfold parse_cie_full
    cases c : cie false word.val (first scan) l.val with
    | error f =>
      rw [c] at is
      cases out with
      | Ok _ => exact is.elim
      | Err e => exact ⟨.Err e,by simp only [run,bind_ok,core.result.Result.map],is⟩
    | ok p =>
      rw [c] at is
      cases out with
      | Ok x => exact ⟨.Ok x.fde,by simp only [run,bind_ok,core.result.Result.map,bind_tc_ok,
          parse_cie_full.closure.Insts.CoreOpsFunctionFnOnceTupleCieU8.call_once],is.1.1⟩
      | Err e => exact is.elim
  have top := l.property
  have h8 : (8#usize : Std.Usize).val = 8 := by simp
  have h17 : (17#usize : Std.Usize).val = 17 := by simp
  unfold fde_encoding
  by_cases long : 17 ≤ l.val.length
  swap
  · have none_ : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨8#usize,17#usize⟩ = ok none :=
      ite_eq_right (fun h => long (by have : (17#usize : Std.Usize).val ≤ l.val.length := h.2; omega))
    simp only [none_,bind_ok]
    exact full
  obtain ⟨p,get,isp⟩ : ∃ p, core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l ⟨8#usize,17#usize⟩ = ok (some p) ∧
      p.val = (l.val.drop 8).take 9 := by
    refine ⟨_,ite_eq_left ⟨by change (8#usize : Std.Usize).val ≤ (17#usize : Std.Usize).val; omega,
      by change (17#usize : Std.Usize).val ≤ l.val.length; omega⟩,?_⟩
    simp [List.slice]
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,isl⟩ : ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8, (l.val.drop 8).take 9 = [b0,b1,b2,b3,b4,b5,b6,b7,b8] := by
    have len : ((l.val.drop 8).take 9).length = 9 := by simp; omega
    match h : (l.val.drop 8).take 9,len with
    | [b0,b1,b2,b3,b4,b5,b6,b7,b8],_ => exact ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,rfl⟩
  rw [isl] at isp
  have whole : l.val.drop 8 = [b0,b1,b2,b3,b4,b5,b6,b7,b8] ++ (l.val.drop 8).drop 9 := by rw [← isl,List.take_append_drop]
  have starts : ∃ s, core.slice.Slice.starts_with core.cmp.PartialEqU8 p (Array.to_slice (Array.make 4#usize [1#u8,122#u8,82#u8,0#u8])) = ok s ∧
      (s = true → b0 = 1#u8 ∧ b1 = 122#u8 ∧ b2 = 82#u8 ∧ b3 = 0#u8) := by
    refine ⟨_,core.slice.Slice.starts_with_u8 _ _,fun h => ?_⟩
    have four : (Array.to_slice (Array.make 4#usize [1#u8,122#u8,82#u8,0#u8])).val = [1#u8,122#u8,82#u8,0#u8] := by simp [Array.to_slice]
    rw [isp,four] at h
    simp only [List.map_cons,List.map_nil,List.isPrefixOf_cons_cons,List.isPrefixOf_nil_left,Bool.and_true,Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨UScalar.eq_of_val_eq h.1.symm,UScalar.eq_of_val_eq h.2.1.symm,UScalar.eq_of_val_eq h.2.2.1.symm,UScalar.eq_of_val_eq h.2.2.2.symm⟩
  obtain ⟨s,starts,means⟩ := starts
  have g4 : Slice.index_usize p 4#usize = ok b4 := by simp [Slice.index_usize,isp]
  have g5 : Slice.index_usize p 5#usize = ok b5 := by simp [Slice.index_usize,isp]
  have g7 : Slice.index_usize p 7#usize = ok b7 := by simp [Slice.index_usize,isp]
  have g8 : Slice.index_usize p 8#usize = ok b8 := by simp [Slice.index_usize,isp]
  simp only [get,bind_ok,lift,starts,g4,g5,g7,g8]
  cases s with
  | false => exact full
  | true =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := means rfl
    simp only [ite_true]
    split
    · rename_i a
      split
      · rename_i b
        split
        · rename_i c
          subst c
          refine ⟨.Ok b8,rfl,?_⟩
          rw [common word.val (first scan) l.val b4 b5 b6 b8 _ whole ((bald_binary_read.high_bit b4).mp a) ((bald_binary_read.high_bit b5).mp b)]
          rfl
        · exact full
      · exact full
    · exact full

/-- With the same fields, whether or not the personality is kept. -/
private def Like (a b : Found) : Prop := a.fde = b.fde ∧ a.lsda = b.lsda

private theorem field_like (word : Nat) (l : Std.U8) {c c' : Found} (like : Like c c') {s s' : At} {d : Found} (h : field true word l c s = .ok (d,s')) :
    ∃ d', field false word l c' s = .ok (d',s') ∧ Like d d' := by
  unfold field at h ⊢
  split at h
  · rename_i x
    rw [ite_eq_left x]
    cases b : byte s with
    | error f => rw [b] at h; cases h
    | ok p => rw [b] at h; cases h; exact ⟨_,rfl,like.1,rfl⟩
  rename_i x; rw [ite_eq_right x]
  split at h
  · rename_i x
    rw [ite_eq_left x]
    cases b : byte s with
    | error f => rw [b] at h; cases h
    | ok p =>
      rw [b] at h
      simp only at h ⊢
      cases q : pointer true p.1 word p.2 with
      | error f => rw [q] at h; cases h
      | ok t =>
        have : pointer false p.1 word p.2 = .ok t := by
          rw [← q]
          unfold pointer at q ⊢
          by_cases z : p.1.val % 16 = 8
          · simp [z] at q
          · simp [z]
        rw [q] at h
        rw [this]
        cases h
        exact ⟨_,rfl,like⟩
  rename_i x; rw [ite_eq_right x]
  split at h
  · rename_i x
    rw [ite_eq_left x]
    cases b : byte s with
    | error f => rw [b] at h; cases h
    | ok p => rw [b] at h; cases h; exact ⟨_,rfl,rfl,like.2⟩
  rename_i x; rw [ite_eq_right x]
  split at h
  · rename_i x
    rw [ite_eq_left x]
    cases h
    exact ⟨_,rfl,like⟩
  · cases h

private theorem fields_like (word : Nat) (ls : List Std.U8) : ∀ {c c' : Found} (_ : Like c c') {s : At} {d : Found}, fields true word false ls c s = .ok d →
    ∃ d', fields false word false ls c' s = .ok d' ∧ Like d d' := by
  induction ls with
  | nil => intro c c' like s d h; cases h; exact ⟨_,rfl,like⟩
  | cons l ls ih =>
    intro c c' like s d h
    unfold fields at h ⊢
    cases f : field true word l c s with
    | error _ => rw [f] at h; cases h
    | ok p =>
      obtain ⟨e,s'⟩ := p
      obtain ⟨e',go,like'⟩ := field_like word l like f
      rw [f] at h
      rw [go]
      simp only [Bool.false_eq_true,and_false,ite_false] at h ⊢
      exact ih like' h

/-- The patch's reader and the scanner agree on every version that the scanner knows. -/
theorem replacement_agrees (l : Slice Std.U8) (x : Cie) (run : replacement_cie l = ok (.Ok x))
    (known : l.val[8]? = some 1#u8 ∨ l.val[8]? = some 3#u8 ∨ l.val[8]? = some 4#u8) : fde_encoding l 8#usize .All = ok (.Ok x.fde) := by
  obtain ⟨out,run',is⟩ := parse_exact true l 8#usize .All
  have : out = .Ok x := by
    unfold replacement_cie at run
    rw [run'] at run
    simpa using run
  subst this
  obtain ⟨out,go,is'⟩ := encoding_exact l 8#usize .All
  rw [go]
  suffices same : ∀ c, cie true (8#usize : Std.Usize).val false l.val = .ok c → ∃ c', cie false (8#usize : Std.Usize).val false l.val = .ok c' ∧ c'.1.fde = c.1.fde by
    change Gives _ (cie true _ false _) _ at is
    change Gives _ (cie false _ false _) _ at is'
    cases c : cie true (8#usize : Std.Usize).val false l.val with
    | error f => rw [c] at is; exact is.elim
    | ok c1 =>
      obtain ⟨c2,run2,same⟩ := same c1 c
      rw [c] at is
      rw [run2] at is'
      cases out with
      | Err _ => exact is'.elim
      | Ok y =>
        have a : x.fde = c1.1.fde := is.1.1
        have b : y = c2.1.fde := is'
        rw [b,same,a]
  intro c h
  unfold cie at h ⊢
  split at h
  · cases h
  rename_i long
  rw [ite_eq_right long]
  have heads : head false (8#usize : Std.Usize).val false ⟨l.val.drop 8,8⟩ = head true (8#usize : Std.Usize).val false ⟨l.val.drop 8,8⟩ := by
    unfold head
    cases b : byte ⟨l.val.drop 8,8⟩ with
    | error f => rfl
    | ok p =>
      have v : some p.1 = l.val[8]? := by
        rw [← List.head?_drop]
        unfold byte at b
        split at b
        · cases b
        · rename_i e
          cases b
          have e : l.val.drop 8 = _ := e
          rw [e]; rfl
      rw [← v] at known
      simp only [Option.some.injEq] at known
      simp only
      rw [ite_eq_right (fun g => by rcases known with k | k | k; exacts [g.2.1 k,g.2.2.1 k,g.2.2.2 ⟨k,by trivial⟩]),ite_eq_right (by simp)]
  rw [heads]
  cases a : head true (8#usize : Std.Usize).val false ⟨l.val.drop 8,8⟩ with
  | error f => rw [a] at h; cases h
  | ok p =>
    obtain ⟨⟨v,aug⟩,s⟩ := p
    rw [a] at h
    simp only at h ⊢
    cases f : factors v s with
    | error f' => rw [f] at h; cases h
    | ok s =>
      rw [f] at h
      simp only at h ⊢
      split at h
      · rename_i z
        rw [ite_eq_left z]
        cases d : data s with
        | error f' => rw [d] at h; cases h
        | ok s =>
          rw [d] at h
          simp only at h ⊢
          cases r : fields true (8#usize : Std.Usize).val false (aug.drop 1) {} s with
          | error f' => rw [r] at h; cases h
          | ok c1 =>
            obtain ⟨c2,go,like⟩ := fields_like _ _ ⟨rfl,rfl⟩ r
            rw [r] at h; cases h
            exact ⟨_,by rw [go]; rfl,like.1.symm⟩
      · rename_i z
        rw [ite_eq_right z]
        cases aug with
        | nil => simp only [List.head?_nil] at h ⊢; cases h; exact ⟨_,rfl,rfl⟩
        | cons b bs => simp only [List.head?_cons] at h; cases h

/-- A whole LEB128 number. -/
def Leb (signed : Bool) (ds : Bytes) : Prop := ∃ n, bald_binary_read.decoded signed ds = (.number n,ds.length)

private theorem number_whole {signed : Bool} {ds : Bytes} (h : Leb signed ds) (r : Bytes) (o : Nat) :
    ∃ n, number signed ⟨ds ++ r,o⟩ = .ok (n,⟨r,o + ds.length⟩) := by
  obtain ⟨n,h⟩ := h
  suffices same : bald_binary_read.decoded signed (ds ++ r) = (.number n,ds.length) from
    ⟨n,by simp only [number,same]; rw [List.drop_left]⟩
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

/-- In version 4 the sizes of an address and of a segment selector come before the alignment factors. LLD refuses the version. GNU ld
refuses other sizes than the target's. -/
theorem version_four (l : Slice Std.U8) (word : Std.Usize) (pre code align register rest : Bytes) (x y e : Std.U8)
    (shape : l.val = pre ++ 4#u8 :: 122#u8 :: 82#u8 :: 0#u8 :: x :: y :: (code ++ (align ++ (register ++ 1#u8 :: e :: rest))))
    (eight : pre.length = 8) (c : Leb false code) (d : Leb true align) (r : Leb false register) :
    (∃ f, fde_encoding l word .UntilFirstR = ok (.Err f) ∧ Reports f ⟨.UnsupportedVersion 4#u8,8⟩) ∧
      if x.val = word.val ∧ y.val = 0 then fde_encoding l word .All = ok (.Ok e)
      else ∃ f, fde_encoding l word .All = ok (.Err f) ∧ Reports f ⟨.UnsupportedVersion 4#u8,14⟩ := by
  have long : ¬ l.val.length < 8 := by rw [shape]; simp; omega
  have body : l.val.drop 8 = 4#u8 :: 122#u8 :: 82#u8 :: 0#u8 :: x :: y :: (code ++ (align ++ (register ++ 1#u8 :: e :: rest))) := by
    rw [shape,← eight,List.drop_left]
  constructor
  · obtain ⟨out,run,is⟩ := encoding_exact l word .UntilFirstR
    have spec : cie false word.val true l.val = .error ⟨.UnsupportedVersion 4#u8,8⟩ := by
      unfold cie
      rw [ite_eq_right long,body]
      simp [head,byte]
    change Gives _ (cie false word.val true l.val) out at is
    rw [spec] at is
    cases out with
    | Ok _ => exact is.elim
    | Err f => exact ⟨f,run,is⟩
  · obtain ⟨out,run,is⟩ := encoding_exact l word .All
    change Gives _ (cie false word.val false l.val) out at is
    have h : head false word.val false ⟨l.val.drop 8,8⟩ = if x.val = word.val ∧ y.val = 0
        then .ok ((4#u8,[122#u8,82#u8]),⟨code ++ (align ++ (register ++ 1#u8 :: e :: rest)),14⟩) else .error ⟨.UnsupportedVersion 4#u8,14⟩ := by
      rw [body]
      simp [head,byte,CieReader.letters,List.findIdx_cons,take]
    split
    · rename_i fine
      have spec : cie false word.val false l.val = .ok ({ fde := e },true) := by
        obtain ⟨_,n1⟩ := number_whole c (align ++ (register ++ 1#u8 :: e :: rest)) 14
        obtain ⟨_,n2⟩ := number_whole d (register ++ 1#u8 :: e :: rest) (14 + code.length)
        obtain ⟨_,n3⟩ := number_whole r (1#u8 :: e :: rest) (14 + code.length + align.length)
        obtain ⟨v,n4,isv⟩ := number_one false 1#u8 (e :: rest) (14 + code.length + align.length + register.length) (by simp)
        have isv : v.toNat = 1 := by rw [isv rfl]; simp
        unfold cie
        rw [ite_eq_right long,h,ite_eq_left fine]
        simp only [factors,n1,n2,n3,ite_eq_right (show ¬ (4#u8 : Std.U8) = 1#u8 by decide),Except.map,data,n4,isv]
        simp [take,fields,field,byte,Except.map]
      rw [spec] at is
      cases out with
      | Ok v => have is : v = e := is; rw [run,is]
      | Err _ => exact is.elim
    · rename_i wrong
      have spec : cie false word.val false l.val = .error ⟨.UnsupportedVersion 4#u8,14⟩ := by
        unfold cie
        rw [ite_eq_right long,h,ite_eq_right wrong]
      rw [spec] at is
      cases out with
      | Ok _ => exact is.elim
      | Err f => exact ⟨f,run,is⟩

#print axioms parse_exact
#print axioms encoding_exact
#print axioms replacement_agrees
#print axioms version_four
end CieRead
