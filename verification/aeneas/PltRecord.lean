import PltUnwind
import LeFields
import LinkReferenceDynamicPltCfa

/-! The unwind record that Bald makes for its own x86-64 PLT, in every kind of output that has one. By `described`, its bytes are the header of GNU as,
unless an input has that one, the distance to the header, and the instructions for this kind of PLT. By `relocated`, it then leads to the PLT and
has its size, if both fit in 32 bits. By `settled`, they do once the layout has settled. By `decoded`, these are the instructions of `SystemLinkPltFrames`, which proves that they find the caller from everywhere in the PLT.
Left out: a PLT that a script places at an address that is no multiple of 16 (`bias`), and the PLT with IBT that follows LLD. -/
open Aeneas Aeneas.Std Result
open bald_plt_unwind bald_plt_unwind_types
namespace PltRecord

/-- Both translations of an operation that does not overflow. -/
theorem either {α : Type} {m : Result α} {w x : α} (run : m = ok x) (wrap : w = x) : m = ok x ∧ lift w = ok x := ⟨run,by rw [wrap]; rfl⟩

/-- The plan with other bytes. -/
def fill (p : Plan) (a : Array Std.U8 128#usize) : Plan :=
  .mk p.next p.offset p.section p.span p.code_offset a p.len p.wide p.x64 p.big p.cie p.fde p.phase p.mask p.bias

/-- Bytes replaced at a position. -/
theorem store (p : Plan) (at_ n : Std.Usize) (s : Slice Std.U8) (size : s.val.length = n.val) (room : at_.val+n.val ≤ 128) :
    ∃ m a back r, at_+n = ok m ∧ Std.Usize.wrapping_add at_ n = m ∧
      core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) p.bytes
        {start := at_, «end» := m} = ok (a,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 a s = ok s ∧ back s = r ∧ r.val = p.bytes.val.setSlice! at_.val s.val ∧
      m.val = at_.val+n.val := by
  have top := Std.Usize.max_def
  obtain ⟨m,add,wadd,is⟩ := Straight.plusSize at_ n (by scalar_tac)
  obtain ⟨⟨a,back⟩,cut,_,len,put⟩ := Straight.result (Array.index_mut_SliceIndexRangeUsizeSlice.step p.bytes ⟨at_,m⟩
    (by change at_.val ≤ m.val; omega) (by change m.val ≤ 128; omega))
  have len : a.val.length = m.val-at_.val := len
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 a s (by
    change a.val.length = s.val.length; omega))
  subst same
  exact ⟨m,a,back,_,add,wadd,cut,copy,rfl,put _,is⟩

theorem emit_exact (p : Plan) (at_ : Std.Usize) (s : Slice Std.U8) (room : at_.val+s.val.length ≤ 128) :
    ∃ n a, x86.emit p at_ s = ok (n,fill p a) ∧ n.val = at_.val+s.val.length ∧ a.val = p.bytes.val.setSlice! at_.val s.val := by
  have same : (Slice.len s).val = s.val.length := by simp
  obtain ⟨m,c,back,r,add,wadd,cut,copy,put,is,more⟩ := store p at_ (Slice.len s) s same.symm (by omega)
  refine ⟨m,r,?_,by omega,is⟩
  have both := either add wadd
  simp only [x86.emit,both,bind_ok,cut,uncurry_apply_pair,copy,put]
  rfl

theorem word_exact (p : Plan) (at_ : Std.Usize) (v : Std.U32) (room : at_.val+4 ≤ 128) :
    ∃ a, x86.word p at_ v = ok (fill p a) ∧ a.val = p.bytes.val.setSlice! at_.val (LeFields.bytes v).val := by
  obtain ⟨m,c,back,r,add,wadd,cut,copy,put,is,_⟩ := store p at_ 4#usize (LeFields.bytes v) (LeFields.bytes_length v) room
  refine ⟨r,?_,is⟩
  have both := And.intro add wadd
  simp only [x86.word,both,bind_ok,lift,cut,uncurry_apply_pair]
  unfold LeFields.bytes at copy put
  simp only [copy,bind_ok,put]
  rfl

/-- The instructions for the entries of a PLT. -/
def ops (e : x86.Entries) : List Std.U8 :=
  if e.split && !e.header then [] else
    if e.ibt && !e.split then [0x46#u8,0x0e#u8,16#u8,0x46#u8,0x0e#u8,24#u8,0x54#u8,0x0e#u8,8#u8] else
      [0x0e#u8,16#u8,0x46#u8,0x0e#u8,24#u8,0x4a#u8,0x0f#u8,11#u8,0x77#u8,8#u8,0x80#u8,0#u8,0x3f#u8,0x1a#u8,if e.split then 0x39#u8 else 0x3b#u8,
        0x2a#u8,0x33#u8,0x24#u8,0x22#u8]

/-- The header of GNU as, with distances of 32 or 64 bits. -/
def header (wide : Bool) : List Std.U8 :=
  [20#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,0#u8,1#u8,0x7a#u8,0x52#u8,0#u8,1#u8,0x78#u8,16#u8,1#u8,if wide then 0x1c#u8 else 0x1b#u8,
    0x0c#u8,7#u8,8#u8,0x90#u8,1#u8,0#u8,0#u8]

/-- Two pieces one after the other. -/
theorem join (l a b : List Std.U8) (n : Nat) (room : n+a.length+b.length ≤ l.length) :
    (l.setSlice! n a).setSlice! (n+a.length) b = l.setSlice! n (a ++ b) := by
  apply List.ext_getElem?
  intro i
  simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take,List.length_drop]
  grind

/-- Three pieces, as `rules` appends them. The mask is set after the first. -/
theorem pieces (p : Plan) (at_ : Std.Usize) (a b c : Slice Std.U8) (mask : Std.U8) (room : at_.val+a.val.length+b.val.length+c.val.length ≤ 128) :
    ∃ n₁ n₂ n₃ x y z, x86.emit p at_ a = ok (n₁,fill p x) ∧
      x86.emit (.mk p.next p.offset p.section p.span p.code_offset x p.len p.wide p.x64 p.big p.cie p.fde p.phase mask p.bias) n₁ b =
        ok (n₂,.mk p.next p.offset p.section p.span p.code_offset y p.len p.wide p.x64 p.big p.cie p.fde p.phase mask p.bias) ∧
      x86.emit (.mk p.next p.offset p.section p.span p.code_offset y p.len p.wide p.x64 p.big p.cie p.fde p.phase mask p.bias) n₂ c =
        ok (n₃,.mk p.next p.offset p.section p.span p.code_offset z p.len p.wide p.x64 p.big p.cie p.fde p.phase mask p.bias) ∧
      n₃.val = at_.val+(a.val ++ b.val ++ c.val).length ∧ z.val = p.bytes.val.setSlice! at_.val (a.val ++ b.val ++ c.val) := by
  obtain ⟨n₁,x,one,at₁,is₁⟩ := emit_exact p at_ a (by omega)
  obtain ⟨n₂,y,two,at₂,is₂⟩ := emit_exact
    (.mk p.next p.offset p.section p.span p.code_offset x p.len p.wide p.x64 p.big p.cie p.fde p.phase mask p.bias) n₁ b (by omega)
  obtain ⟨n₃,z,three,at₃,is₃⟩ := emit_exact
    (.mk p.next p.offset p.section p.span p.code_offset y p.len p.wide p.x64 p.big p.cie p.fde p.phase mask p.bias) n₂ c (by omega)
  have whole : p.bytes.val.length = 128 := p.bytes.property
  refine ⟨n₁,n₂,n₃,x,y,z,one,two,three,by simp only [List.length_append]; omega,?_⟩
  rw [is₃]
  change y.val.setSlice! n₂.val c.val = _
  rw [is₂]
  change (x.val.setSlice! n₁.val b.val).setSlice! n₂.val c.val = _
  rw [is₁,at₁,join _ _ _ _ (by omega),show n₂.val = at_.val+(a.val ++ b.val).length by simp only [List.length_append]; omega,
    join _ _ _ _ (by simp only [List.length_append]; omega)]

theorem rules_exact (p : Plan) (at_ : Std.Usize) (e : x86.Entries) (x64 : p.x64 = true) (plain : e.bias = false) (room : at_.val+19 ≤ 128) :
    ∃ n a m, x86.rules p at_ e = ok (n,.mk p.next p.offset p.section p.span p.code_offset a p.len p.wide p.x64 p.big p.cie p.fde p.phase m p.bias) ∧
      n.val = at_.val+(ops e).length ∧ a.val = p.bytes.val.setSlice! at_.val (ops e) := by
  obtain ⟨split,head,ibt,bias⟩ := e
  obtain ⟨next,offset,section_,span,code,bytes,len,wide,x64_,big,cie,fde,phase,mask,bias_⟩ := p
  change x64_ = true at x64
  change bias = false at plain
  subst plain x64
  have two := And.intro (show (2#u8 * 8#u8 : Result Std.U8) = ok 16#u8 from rfl) (show Std.U8.wrapping_mul 2#u8 8#u8 = 16#u8 from rfl)
  have three := And.intro (show (3#u8 * 8#u8 : Result Std.U8) = ok 24#u8 from rfl) (show Std.U8.wrapping_mul 3#u8 8#u8 = 24#u8 from rfl)
  have stack := And.intro (show (112#u8 + 7#u8 : Result Std.U8) = ok 0x77#u8 from rfl) (show Std.U8.wrapping_add 112#u8 7#u8 = 0x77#u8 from rfl)
  have code_ := And.intro (show (112#u8 + 16#u8 : Result Std.U8) = ok 0x80#u8 from rfl) (show Std.U8.wrapping_add 112#u8 16#u8 = 0x80#u8 from rfl)
  have low := And.intro (show (48#u8 + 15#u8 : Result Std.U8) = ok 0x3f#u8 from rfl) (show Std.U8.wrapping_add 48#u8 15#u8 = 0x3f#u8 from rfl)
  have late := And.intro (show (48#u8 + 11#u8 : Result Std.U8) = ok 0x3b#u8 from rfl) (show Std.U8.wrapping_add 48#u8 11#u8 = 0x3b#u8 from rfl)
  have early := And.intro (show (48#u8 + 9#u8 : Result Std.U8) = ok 0x39#u8 from rfl) (show Std.U8.wrapping_add 48#u8 9#u8 = 0x39#u8 from rfl)
  let parts := fun (cut : Std.U8) => pieces (.mk next offset section_ span code bytes len wide true big cie fde phase mask bias_) at_
    (Array.to_slice (Array.make 6#usize [14#u8,16#u8,70#u8,14#u8,24#u8,74#u8])) (Array.to_slice (Array.make 6#usize [15#u8,11#u8,0x77#u8,8#u8,0x80#u8,0#u8]))
    (Array.to_slice (Array.make 7#usize [0x3f#u8,26#u8,cut,42#u8,51#u8,36#u8,34#u8])) 15#u8 (by change at_.val+6+6+7 ≤ 128; omega)
  cases split <;> cases head <;> cases ibt
  case true.false.false | true.false.true => 
    refine ⟨at_,bytes,mask,?_,by simp [ops],by simp [ops,List.setSlice!]⟩
    simp only [x86.rules,Plan.x64,ite_true,ite_false,Bool.false_eq_true,bind_ok]
    rfl
  case false.false.true | false.true.true =>
    obtain ⟨n,a,run,more,is⟩ := emit_exact (.mk next offset section_ span code bytes len wide true big cie fde phase mask bias_) at_
      (Array.to_slice (Array.make 9#usize [70#u8,14#u8,16#u8,70#u8,14#u8,24#u8,84#u8,14#u8,8#u8])) (by change at_.val+9 ≤ 128; omega)
    refine ⟨n,a,mask,?_,more,is⟩
    simp only [x86.rules,Plan.x64,ite_true,ite_false,Bool.false_eq_true,bind_ok,lift]
    exact run
  case false.false.false | false.true.false =>
    obtain ⟨n₁,n₂,n₃,x,y,z,one,two_,three_,more,is⟩ := parts 0x3b#u8
    refine ⟨n₃,z,15#u8,?_,more,is⟩
    simp only [x86.rules,Plan.x64,ite_true,ite_false,Bool.false_eq_true,bind_ok,lift,uncurry_apply_pair,two,three,stack,code_,low,late,one]
    refine (Straight.pass two_ _).trans ?_
    exact three_
  case true.true.false | true.true.true =>
    obtain ⟨n₁,n₂,n₃,x,y,z,one,two_,three_,more,is⟩ := parts 0x39#u8
    refine ⟨n₃,z,15#u8,?_,more,is⟩
    simp only [x86.rules,Plan.x64,ite_true,ite_false,Bool.false_eq_true,bind_ok,lift,uncurry_apply_pair,two,three,stack,code_,low,early,one]
    refine (Straight.pass two_ _).trans ?_
    exact three_

/-- How long the record is: its size counts in steps of 8 bytes if its distances have 64 bits. -/
def rounded (wide : Bool) (n : Nat) : Nat := UScalar.roundUp n (if wide then 8 else 4)

/-- The header, if no input has one. -/
def front (own wide : Bool) : List Std.U8 := if own then header wide else []

theorem front_length (own wide : Bool) : (front own wide).length = if own then 24 else 0 := by cases own <;> cases wide <;> rfl

/-- Where the instructions start. -/
def rulesAt (own wide : Bool) : Nat := (front own wide).length+(if wide then 25 else 17)

/-- The bytes of the record, before it has an address. -/
def made (own wide : Bool) (e : x86.Entries) (len back : List Std.U8) : List Std.U8 :=
  let size := rounded wide (rulesAt own wide+(ops e).length)
  front own wide ++ len ++ back ++ List.replicate (if wide then 17 else 9) 0#u8 ++ ops e ++ List.replicate (size-(rulesAt own wide+(ops e).length)) 0#u8

private theorem usize (n : Nat) (h : n < 2^32) : n ≤ Std.Usize.max := by
  have := Std.Usize.max_def
  scalar_tac

theorem standard_exact (wide : Bool) : ∃ a, x86.standard true wide = ok a ∧ a.val = header wide := by
  have word := And.intro (show (128#u8 - 8#u8 : Result Std.U8) = ok 0x78#u8 from rfl) (show lift (Std.U8.wrapping_sub 128#u8 8#u8) = ok 0x78#u8 from rfl)
  have saved := And.intro (show (128#u8 + 16#u8 : Result Std.U8) = ok 0x90#u8 from rfl) (show lift (Std.U8.wrapping_add 128#u8 16#u8) = ok 0x90#u8 from rfl)
  cases wide
  case' false => refine ⟨Array.make 24#usize (header false) rfl,?_,rfl⟩
  case' true => refine ⟨Array.make 24#usize (header true) rfl,?_,rfl⟩
  all_goals
    simp only [x86.standard,ite_true,ite_false,Bool.false_eq_true,bind_ok,uncurry_apply_pair,word,saved]
    rfl

theorem distance_exact (offset cie : Std.U64) (fde : Std.Usize) (small : fde.val ≤ 24) (short : offset.val+28 < 2^32) (before : cie.val ≤ offset.val) :
    ∃ d : Std.U64, x86.distance offset fde cie = ok (some d) ∧ d.val = offset.val+fde.val+4-cie.val := by
  have size : (UScalar.cast .U64 fde).val = fde.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by change fde.val < 2^64; omega)
  obtain ⟨i,add,wadd,is⟩ := Straight.plus64 (UScalar.cast .U64 fde) 4#u64 (by rw [size]; scalar_tac)
  have is : i.val = fde.val+4 := by rw [is,size]; rfl
  have both := And.intro add wadd
  have sum := U64.checked_add_bv_spec offset i
  cases add_ : U64.checked_add offset i with
  | none => rw [add_] at sum; simp only at sum; scalar_tac
  | some v =>
    rw [add_] at sum
    have left := U64.checked_sub_bv_spec v cie
    cases sub_ : U64.checked_sub v cie with
    | none => rw [sub_] at left; simp only at left sum; omega
    | some d =>
      rw [sub_] at left
      simp only at left sum
      refine ⟨d,?_,by omega⟩
      simp only [x86.distance,lift,bind_ok,both,add_]
      simp only [core.option.Try.branch,bind_ok,sub_]

theorem next_exact (n d : Std.Usize) (pos : 0 < d.val) (room : UScalar.roundUp n.val d.val < 2^32) :
    ∃ m, core.num.Usize.next_multiple_of n d = ok m ∧ m.val = UScalar.roundUp n.val d.val := by
  have spec := UScalar.checked_next_multiple_of_spec n d
  unfold core.num.Usize.next_multiple_of UScalar.next_multiple_of
  cases h : UScalar.checked_next_multiple_of n d with
  | some m => rw [h] at spec; exact ⟨m,rfl,spec.2⟩
  | none =>
    rw [h] at spec
    have := usize (2^32-1) (by decide)
    simp only at spec
    have big : UScalar.max .Usize = Std.Usize.max := by simp only [UScalar.max_def,Std.Usize.max_def,Std.Usize.numBits]
    omega

private theorem assembled (own wide : Bool) (e : x86.Entries) (l₀ l₁ l₂ l₃ b₀ b₁ b₂ b₃ : Std.U8) :
    ((((((List.replicate 128 0#u8).setSlice! 0 (front own wide)).setSlice! ((front own wide).length+4) [b₀,b₁,b₂,b₃]).setSlice! (rulesAt own wide) (ops e)).setSlice!
      (front own wide).length [l₀,l₁,l₂,l₃]).take (rounded wide (rulesAt own wide+(ops e).length))) = made own wide e [l₀,l₁,l₂,l₃] [b₀,b₁,b₂,b₃] := by
  obtain ⟨a,b,c,d⟩ := e
  cases own <;> cases wide <;> cases a <;> cases b <;> cases c <;>
    simp [made,front,header,rulesAt,rounded,UScalar.roundUp,ops,List.setSlice!,List.replicate]

open LinkReference.Frames LinkReference.Dynamic.Compare.Unwind in
/-- The unwinder reads these instructions, up to the end of the record. -/
theorem decoded (own wide : Bool) (e : x86.Entries) (gnu : e.ibt = false ∨ e.split = true) :
    let n := rulesAt own wide+(ops e).length
    Cfa.decode ((ops e ++ List.replicate (rounded wide n-n) 0#u8).map (·.val)) = if e.split && !e.header then some [] else Cfa.program (pltRulesFor e.split) := by
  obtain ⟨split,head,ibt,bias⟩ := e
  cases split <;> cases ibt <;> simp only [Bool.false_eq_true,or_false,or_true,reduceCtorEq] at gnu
  all_goals cases own <;> cases wide <;> cases head <;> cases bias <;> decide

-- The translation without overflow checks has fewer binds.
set_option linter.unusedSimpArgs false in
/-- **The bytes of a record for the PLT.** -/
theorem described (p : Plan) (cie : Option Std.U64) (e : x86.Entries) (x64 : p.x64 = true) (plain : e.bias = false)
    (blank : p.bytes.val = List.replicate 128 0#u8) (short : p.offset.val+28 < 2^32) (before : ∀ c ∈ cie, c.val ≤ p.offset.val) :
    let own := cie.isNone
    let size := rounded p.wide (rulesAt own p.wide+(ops e).length)
    ∃ a len' start mask, ∃ len back : Std.U32,
      x86.describe p cie e = ok (.Ok (),.mk p.next p.offset p.section p.span p.code_offset a len' p.wide p.x64 p.big (cie.getD p.offset) start p.phase mask p.bias) ∧
      start.val = (front own p.wide).length ∧ len'.val = size ∧ len.val = size-start.val-4 ∧ back.val = p.offset.val+start.val+4-(cie.getD p.offset).val ∧
      a.val.take size = made own p.wide e (LeFields.bytes len).val (LeFields.bytes back).val := by
  intro own size
  have few : (ops e).length ≤ 19 := by obtain ⟨a,b,c,d⟩ := e; cases a <;> cases b <;> cases c <;> cases d <;> decide
  -- The header, if the record needs its own.
  obtain ⟨a₁,start,head,at₁,is₁⟩ : ∃ (a₁ : Std.Array Std.U8 128#usize) (start : Std.U8),
      (match cie with
        | none => (do
          let i ← lift (UScalar.cast .U8 x86.CIE_SIZE)
          let cie ← x86.standard p.x64 p.wide
          let s ← lift (Array.to_slice cie)
          let (_,plan2) ← x86.emit (.mk p.next p.offset p.section p.span p.code_offset p.bytes p.len p.wide p.x64 p.big p.offset i p.phase p.mask p.bias) 0#usize s
          ok plan2)
        | some cie => ok (.mk p.next p.offset p.section p.span p.code_offset p.bytes p.len p.wide p.x64 p.big cie 0#u8 p.phase p.mask p.bias)) =
        ok (.mk p.next p.offset p.section p.span p.code_offset a₁ p.len p.wide p.x64 p.big (cie.getD p.offset) start p.phase p.mask p.bias) ∧
      start.val = (front own p.wide).length ∧ a₁.val = p.bytes.val.setSlice! 0 (front own p.wide) := by
    cases cie with
    | some c => exact ⟨p.bytes,0#u8,rfl,rfl,by simp [own,front,List.setSlice!]⟩
    | none =>
      obtain ⟨h,std,is⟩ := standard_exact p.wide
      have tos : h.to_slice.val = h.val := by simp
      have long_ : h.to_slice.val.length = 24 := by rw [tos,h.property]; rfl
      obtain ⟨n,a,run,_,put⟩ := emit_exact (.mk p.next p.offset p.section p.span p.code_offset p.bytes p.len p.wide p.x64 p.big p.offset
        (UScalar.cast .U8 x86.CIE_SIZE) p.phase p.mask p.bias) 0#usize h.to_slice (by rw [long_]; decide)
      refine ⟨a,UScalar.cast .U8 x86.CIE_SIZE,?_,?_,?_⟩
      · simp only [lift,bind_ok,x64,std]
        rw [x64] at run
        refine (Straight.pass run _).trans ?_
        rfl
      · rw [front_length,UScalar.cast_val_eq]; unfold x86.CIE_SIZE; rfl
      · rw [put,tos,is]; rfl
  have top := usize (128) (by decide)
  have small : start.val ≤ 24 := by rw [at₁,front_length]; split <;> decide
  have same : (core.convert.num.FromUsizeU8.from start).val = start.val := by simp
  have cie_ : (cie.getD p.offset).val ≤ p.offset.val := by
    cases cie with
    | none => exact Nat.le_refl _
    | some c => exact before c rfl
  obtain ⟨d,away,dis⟩ := distance_exact p.offset (cie.getD p.offset) (core.convert.num.FromUsizeU8.from start) (by omega) short cie_
  generalize from_ : core.convert.num.FromUsizeU8.from start = fde at same away dis
  obtain ⟨i,add₁,wadd₁,val₁⟩ := Straight.plusSize fde 4#usize (by change fde.val+4 ≤ _; omega)
  obtain ⟨j,add₂,wadd₂,val₂⟩ := Straight.plusSize fde 8#usize (by change fde.val+8 ≤ _; omega)
  change i.val = fde.val+4 at val₁
  change j.val = fde.val+8 at val₂
  obtain ⟨width,pick,widths⟩ : ∃ w : Std.Usize, (if p.wide = true then ok 8#usize else ok 4#usize : Result Std.Usize) = ok w ∧ w.val = if p.wide then 8 else 4 := by
    cases p.wide <;> exact ⟨_,rfl,rfl⟩
  have wide_ : width.val ≤ 8 := by rw [widths]; split <;> decide
  obtain ⟨k,mul,wmul,val₃⟩ := Straight.timesSize 2#usize width (by change 2*width.val ≤ _; omega)
  change k.val = 2*width.val at val₃
  obtain ⟨l,add₄,wadd₄,val₄⟩ := Straight.plusSize j k (by omega)
  obtain ⟨at_,add₅,wadd₅,val₅⟩ := Straight.plusSize l 1#usize (by change l.val+1 ≤ _; omega)
  change at_.val = l.val+1 at val₅
  obtain ⟨a₂,run₂,is₂⟩ := word_exact (.mk p.next p.offset p.section p.span p.code_offset a₁ p.len p.wide p.x64 p.big (cie.getD p.offset) start p.phase
    p.mask p.bias) i (UScalar.cast .U32 d) (by omega)
  obtain ⟨n,a₃,m,run₃,val₆,is₃⟩ := rules_exact (.mk p.next p.offset p.section p.span p.code_offset a₂ p.len p.wide p.x64 p.big (cie.getD p.offset) start
    p.phase p.mask p.bias) at_ e x64 plain (by omega)
  change n.val = at_.val+(ops e).length at val₆
  obtain ⟨unit,pick₂,units⟩ : ∃ u : Std.Usize, (if p.x64 = true then if p.wide = true then ok 8#usize else ok 4#usize else ok 4#usize : Result Std.Usize) = ok u ∧
      u.val = if p.wide then 8 else 4 := by
    rw [x64]; cases p.wide <;> exact ⟨_,rfl,rfl⟩
  have units_ : 4 ≤ unit.val ∧ unit.val ≤ 8 := by rw [units]; split <;> decide
  have start_ : at_.val = rulesAt own p.wide := by
    rw [rulesAt,← at₁,← same,val₅,val₄,val₂,val₃,widths]; cases p.wide <;> simp
  have size_ : UScalar.roundUp n.val unit.val = size := by rw [val₆,start_,units]; rfl
  have round := UScalar.roundUp_spec n.val unit.val (by omega)
  have room : size ≤ 80 := by
    rw [← size_]
    refine round.2.2 80 ?_ (by omega)
    rw [units]; cases p.wide <;> decide
  obtain ⟨L,next_,valL⟩ := next_exact n unit (by omega) (by omega)
  rw [size_] at valL
  have least : n.val ≤ size := by rw [← size_]; exact round.1
  obtain ⟨r,sub₁,wsub₁,val₇⟩ := Straight.minusSize L fde (by omega)
  obtain ⟨t,sub₂,wsub₂,val₈⟩ := Straight.minusSize r 4#usize (by change 4 ≤ r.val; omega)
  change t.val = r.val-4 at val₈
  obtain ⟨a₄,run₄,is₄⟩ := word_exact (.mk p.next p.offset p.section p.span p.code_offset a₃ p.len p.wide p.x64 p.big (cie.getD p.offset) start
    p.phase m p.bias) fde (UScalar.cast .U32 t) (by omega)
  refine ⟨a₄,UScalar.cast .U8 L,start,m,UScalar.cast .U32 t,UScalar.cast .U32 d,?_,at₁,?_,?_,?_,?_⟩
  · have b₁ := And.intro add₁ wadd₁
    have b₂ := And.intro add₂ wadd₂
    have b₃ := And.intro mul wmul
    have b₄ := And.intro add₄ wadd₄
    have b₅ := And.intro add₅ wadd₅
    have b₆ := And.intro sub₁ wsub₁
    have b₇ := And.intro sub₂ wsub₂
    unfold x86.describe
    refine (Straight.pass head _).trans ?_
    simp only [lift,bind_ok,Plan.fde,Plan.offset,Plan.cie,from_]
    refine (Straight.pass away _).trans ?_
    simp only [b₁,b₂,bind_ok]
    refine (Straight.pass run₂ _).trans ?_
    refine (Straight.pass pick _).trans ?_
    simp only [b₃,b₄,b₅,bind_ok]
    refine (Straight.pass run₃ _).trans ?_
    refine (Straight.pass pick₂ _).trans ?_
    refine (Straight.pass next_ _).trans ?_
    simp only [b₆,b₇,bind_ok]
    exact Straight.pass run₄ _
  · rw [UScalar.cast_val_eq,valL]; exact Nat.mod_eq_of_lt (by change size < 2^8; omega)
  · rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by change t.val < 2^32; omega)]; omega
  · rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (by change d.val < 2^32; omega)]; omega
  · have four : ∀ v : Std.U32, ∃ a b c d, (LeFields.bytes v).val = [a,b,c,d] := fun v => by
      match h : (LeFields.bytes v).val, LeFields.bytes_length v with
      | [a,b,c,d], _ => exact ⟨a,b,c,d,rfl⟩
    obtain ⟨l₀,l₁,l₂,l₃,lens⟩ := four (UScalar.cast .U32 t)
    obtain ⟨b₀,b₁,b₂,b₃,backs⟩ := four (UScalar.cast .U32 d)
    have all : a₄.val = (((((List.replicate 128 0#u8).setSlice! 0 (front own p.wide)).setSlice! (fde.val+4) [b₀,b₁,b₂,b₃]).setSlice! at_.val (ops e)).setSlice!
        fde.val [l₀,l₁,l₂,l₃]) := by
      rw [is₄]
      change a₃.val.setSlice! _ _ = _
      rw [is₃]
      change (a₂.val.setSlice! _ _).setSlice! _ _ = _
      rw [is₂]
      change ((a₁.val.setSlice! _ _).setSlice! _ _).setSlice! _ _ = _
      rw [is₁,blank,lens,backs,val₁]
    rw [all,lens,backs,start_,same,at₁]
    exact assembled own p.wide e _ _ _ _ _ _ _ _

/-- **The record leads to the PLT.** The distance to its code and the size of the code go where the plan has room for them. The other bytes stay. -/
theorem relocated (p : Plan) (bytes : Slice Std.U8) (record pc : Std.U64) (x64 : p.x64 = true) (narrow : p.wide = false) (little : p.big = false)
    (plain : p.bias = none) (room : p.fde.val+16 ≤ bytes.val.length) (space : record.val+p.fde.val+8 < 2^64) (span : p.span.val < 2^31)
    (reach : -2^31 ≤ (pc.val : Int)-(record.val+p.fde.val+8 : Nat) ∧ (pc.val : Int)-(record.val+p.fde.val+8 : Nat) < 2^31) :
    ∃ r, ∃ away size : Std.U32, x86.relocate bytes p record pc = ok (.Ok (),r) ∧
      r.val = bytes.val.setSlice! (p.fde.val+8) ((LeFields.bytes away).val ++ (LeFields.bytes size).val) ∧ size.val = p.span.val ∧
      away.val = (((pc.val : Int)-(record.val+p.fde.val+8 : Nat)) % 2^32).toNat := by
  have top : bytes.val.length ≤ Std.Usize.max := bytes.property
  have same : (core.convert.num.FromUsizeU8.from p.fde).val = p.fde.val := by simp
  obtain ⟨at_,add₁,wadd₁,val₁⟩ := Straight.plusSize (core.convert.num.FromUsizeU8.from p.fde) 8#usize (by rw [same]; change p.fde.val+8 ≤ _; omega)
  rw [same] at val₁
  change at_.val = p.fde.val+8 at val₁
  have wide_ : (UScalar.cast .U64 at_).val = p.fde.val+8 := by
    rw [UScalar.cast_val_eq,val₁]; exact Nat.mod_eq_of_lt (by change _ < 2^64; omega)
  have place : (core.num.U64.wrapping_add record (UScalar.cast .U64 at_)).val = record.val+p.fde.val+8 := by
    change (record.val+(UScalar.cast .U64 at_).val) % 2^64 = _
    rw [wide_]; omega
  generalize start : core.num.U64.wrapping_add record (UScalar.cast .U64 at_) = from_ at place
  have away_ : (core.num.U64.wrapping_sub pc from_).bv.toInt = (pc.val : Int)-(record.val+p.fde.val+8 : Nat) := by
    have hx : pc.val < 2^64 := pc.bv.isLt
    have hb : from_.val < 2^64 := from_.bv.isLt
    have diff : (core.num.U64.wrapping_sub pc from_).bv.toNat = (2^64-from_.val+pc.val) % 2^64 := by
      change (pc.bv-from_.bv).toNat = _
      rw [BitVec.toNat_sub]; rfl
    rw [BitVec.toInt_eq_toNat_cond,diff]
    split <;> omega
  generalize delta_ : core.num.U64.wrapping_sub pc from_ = delta at away_
  have cast_ : (UScalar.hcast .I64 delta).val = (pc.val : Int)-(record.val+p.fde.val+8 : Nat) := by
    rw [← away_]
    change (delta.bv.setWidth 64).toInt = _
    rw [BitVec.setWidth_eq]
  obtain ⟨v,first⟩ : ∃ v, core.convert.num.TryFromI32I64.try_from (UScalar.hcast .I64 delta) = ok (.Ok v) := by
    unfold core.convert.num.TryFromI32I64.try_from
    rw [dite_eq_left (by rw [cast_]; omega)]
    exact ⟨_,rfl⟩
  obtain ⟨w,second⟩ : ∃ w, I32.Insts.CoreConvertTryFromU64TryFromIntError.try_from p.span = ok (.Ok w) := by
    unfold I32.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    rw [dite_eq_left span]
    exact ⟨_,rfl⟩
  obtain ⟨c,third,spec⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec p.span)
  obtain ⟨size,rfl,size_⟩ := spec.1 (by scalar_tac)
  obtain ⟨m,a,back,r₁,add₂,wadd₂,cut₁,copy₁,put₁,is₁⟩ := LeFields.put bytes at_ (UScalar.cast .U32 delta) (by omega)
  have val₂ : m.val = at_.val+4 := by
    obtain ⟨z,_,wrap,is⟩ := Straight.plusSize at_ 4#usize (by change at_.val+4 ≤ _; omega)
    rw [← wadd₂,wrap]; exact is
  have long₁ : r₁.val.length = bytes.val.length := by rw [is₁,LeFields.set_length]
  obtain ⟨m',a',back',r₂,_,wadd₃,cut₂,copy₂,put₂,is₂⟩ := LeFields.put r₁ m size (by omega)
  obtain ⟨m₂,add₄,wadd₄,val₄⟩ := Straight.plusSize at_ 8#usize (by change at_.val+8 ≤ _; omega)
  obtain rfl : m' = m₂ := by
    obtain ⟨z,_,wrap,is⟩ := Straight.plusSize m 4#usize (by change m.val+4 ≤ _; omega)
    apply UScalar.eq_of_val_eq
    rw [← wadd₃,wrap,is,val₄,val₂]; rfl
  refine ⟨r₂,UScalar.cast .U32 delta,size,?_,?_,size_,?_⟩
  · have b₁ := And.intro add₁ wadd₁
    have b₂ := And.intro add₂ wadd₂
    have b₃ := And.intro add₄ wadd₄
    simp only [x86.relocate,Plan.pc_offset,b₁,lift,bind_ok,start,delta_,narrow,x64,little,plain,Bool.false_eq_true,ite_false,ite_true,first]
    simp only [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,second]
    simp only [third,bind_ok,b₂,b₃]
    unfold LeFields.bytes at copy₁ put₁ copy₂ put₂
    refine (Straight.pass cut₁ _).trans ?_
    refine (Straight.pass copy₁ _).trans ?_
    simp only [put₁]
    refine (Straight.pass cut₂ _).trans ?_
    refine (Straight.pass copy₂ _).trans ?_
    rw [put₂]
  · rw [is₂,is₁]
    have joined := join bytes.val (LeFields.bytes (UScalar.cast .U32 delta)).val (LeFields.bytes size).val at_.val (by
      rw [LeFields.bytes_length,LeFields.bytes_length]; omega)
    rw [LeFields.bytes_length] at joined
    rw [val₁] at joined val₂
    unfold LeFields.set
    rw [val₂,val₁]
    exact joined
  · rw [← away_,UScalar.cast_val_eq]
    have := delta.bv.isLt
    change delta.bv.toNat % 2^32 = _
    rw [BitVec.toInt_eq_toNat_cond]
    split <;> omega
/-- Numbers of 64 bits whose sum fits. -/
theorem sum (a b : Std.U64) (room : a.val+b.val < 2^64) : ∃ z, U64.checked_add a b = some z ∧ z.val = a.val+b.val := by
  have top : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
  have h := Std.U64.checked_add_bv_spec a b
  revert h
  cases U64.checked_add a b with
  | none => intro h; simp at h; omega
  | some z => intro h; exact ⟨z,rfl,by simpa using h.2.1⟩

/-- **The record goes to its place in the file with these bytes**, and the search table gets the PLT's address and that of the FDE. `base` is where the records start in
their section, which is at `file` and at `address`. -/
theorem placed (p : Plan) (base file address code : Std.U64) (x64 : p.x64 = true) (narrow : p.wide = false) (little : p.big = false) (plain : p.bias = none)
    (room : p.fde.val+16 ≤ p.len.val) (fits : p.len.val ≤ 128) (span : p.span.val < 2^31) (files : file.val+base.val+p.offset.val ≤ Std.Usize.max)
    (space : address.val+base.val+p.offset.val+p.fde.val+8 < 2^64)
    (reach : -2^31 ≤ ((core.num.U64.wrapping_add code p.code_offset).val : Int)-(address.val+base.val+p.offset.val+p.fde.val+8 : Nat) ∧
      ((core.num.U64.wrapping_add code p.code_offset).val : Int)-(address.val+base.val+p.offset.val+p.fde.val+8 : Nat) < 2^31) :
    ∃ r, ∃ away size : Std.U32, x86.place p base file address code = ok (.Ok r) ∧ r.at.val = file.val+base.val+p.offset.val ∧
      r.bytes.val.take p.len.val = (p.bytes.val.take p.len.val).setSlice! (p.fde.val+8) ((LeFields.bytes away).val ++ (LeFields.bytes size).val) ∧
      size.val = p.span.val ∧
      away.val = ((((core.num.U64.wrapping_add code p.code_offset).val : Int)-(address.val+base.val+p.offset.val+p.fde.val+8 : Nat)) % 2^32).toNat ∧
      r.row.1 = core.num.U64.wrapping_add code p.code_offset ∧ r.row.2.val = address.val+base.val+p.offset.val+p.fde.val := by
  have top := Std.Usize.max_def
  have most : Std.Usize.max < 2^64 := by have := Std.Usize.bounds_eq; scalar_tac
  obtain ⟨offset,first,offset_⟩ := sum base p.offset (by omega)
  obtain ⟨place_,second,place_is⟩ := sum file offset (by omega)
  obtain ⟨record,third,record_⟩ := sum address offset (by omega)
  obtain ⟨at_,convert,_,at_is⟩ : ∃ at_, core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from place_ = ok (.Ok at_) ∧ True ∧ at_.val = place_.val := by
    obtain ⟨q,run,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec place_)
    obtain ⟨v,rfl,is⟩ := yes (by omega)
    exact ⟨v,run,trivial,is⟩
  have len_ : (core.convert.num.FromUsizeU8.from p.len).val = p.len.val := by simp
  obtain ⟨⟨s,back⟩,cut,bytes_,long_,put⟩ := Straight.result (Array.index_mut_SliceIndexRangeToUsizeSlice p.bytes ⟨core.convert.num.FromUsizeU8.from p.len⟩
    (by change (core.convert.num.FromUsizeU8.from p.len).val ≤ 128; omega))
  simp only [len_] at bytes_ long_
  have front : s.val = p.bytes.val.take p.len.val := by rw [bytes_]; simp [List.slice]
  have long : s.val.length = p.len.val := long_
  obtain ⟨t,away,size,run,is,span_,away_⟩ := relocated p s record (core.num.U64.wrapping_add code p.code_offset) x64 narrow little plain (by omega) (by omega) span
    (by rw [show record.val+p.fde.val+8 = address.val+base.val+p.offset.val+p.fde.val+8 by omega]; exact reach)
  obtain ⟨row,add,wrap,row_⟩ := Straight.plus64 record (core.convert.num.FromU64U8.from p.fde) (by
    have top : Std.U64.max = 2^64-1 := by simp [Std.U64.max,Std.U64.numBits]
    have fde_ : (core.convert.num.FromU64U8.from p.fde).val = p.fde.val := by simp
    omega)
  have more := And.intro add wrap
  have after : t.val.length = p.len.val := by rw [is]; simp [long]
  refine ⟨⟨at_,back t,(core.num.U64.wrapping_add code p.code_offset,row)⟩,away,size,?_,by simp only; omega,?_,span_,?_,rfl,by simp at row_ ⊢; omega⟩
  · simp only [x86.place,lift,bind_ok,first,second,convert,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,third,cut,more]
    refine (Straight.pass run _).trans ?_
    exact bind_ok _ _
  · rw [put,← front,← is]
    have whole : p.bytes.val.length = 128 := by simp
    apply List.ext_getElem?
    intro i
    simp only [List.setSlice!,List.getElem?_append,List.getElem?_take,List.getElem?_drop,List.length_append,List.length_take]
    grind
  · rw [away_,show record.val+p.fde.val+8 = address.val+base.val+p.offset.val+p.fde.val+8 by omega]

/-- **The layout has settled only if `relocated` applies.** Bald lays the image out again until these hints ask for nothing new. For addresses in the lower half,
the distance and the size of the code then fit in 32 bits, and the PLT is aligned as its instructions expect. -/
theorem settled (p : Plan) (frames code : Std.U64) (x64 : p.x64 = true) (narrow : p.wide = false) (h : Hints) (run : Plan.hints p frames code = ok h)
    (same : h.wide = false) (low : (core.num.U64.wrapping_add code p.code_offset).val < 2^63) (space : frames.val+p.offset.val+p.fde.val+8 < 2^63) :
    p.span.val < 2^31 ∧ (h.bias = false → ((core.num.U64.wrapping_add code p.code_offset).val+p.phase.val) % 2^64 &&& p.mask.val = 0) ∧
      -2^31 ≤ ((core.num.U64.wrapping_add code p.code_offset).val : Int)-(frames.val+p.offset.val+p.fde.val+8 : Nat) ∧
      ((core.num.U64.wrapping_add code p.code_offset).val : Int)-(frames.val+p.offset.val+p.fde.val+8 : Nat) < 2^31 := by
  have same_ : (core.convert.num.FromUsizeU8.from p.fde).val = p.fde.val := by simp
  have small : p.fde.val < 256 := p.fde.bv.isLt
  have max_ := usize 1000 (by decide)
  obtain ⟨at_,add₁,wadd₁,val₁⟩ := Straight.plusSize (core.convert.num.FromUsizeU8.from p.fde) 8#usize (by rw [same_]; change p.fde.val+8 ≤ _; omega)
  rw [same_] at val₁
  change at_.val = p.fde.val+8 at val₁
  have b₁ := And.intro add₁ wadd₁
  have wide_ : (UScalar.cast .U64 at_).val = p.fde.val+8 := by
    rw [UScalar.cast_val_eq,val₁]; exact Nat.mod_eq_of_lt (by change _ < 2^64; omega)
  have place : (core.num.U64.wrapping_add (core.num.U64.wrapping_add frames p.offset) (UScalar.cast .U64 at_)).val =
      frames.val+p.offset.val+p.fde.val+8 := by
    change ((frames.val+p.offset.val) % 2^64+(UScalar.cast .U64 at_).val) % 2^64 = _
    rw [wide_]; omega
  simp only [Plan.hints,Plan.pc_offset,lift,bind_ok,b₁,narrow,x64,Bool.false_eq_true,ite_false,ite_true] at run
  generalize core.num.U64.wrapping_add (core.num.U64.wrapping_add frames p.offset) (UScalar.cast .U64 at_) = from_ at place run
  generalize core.num.U64.wrapping_add code p.code_offset = to_ at low run ⊢
  have far : (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val = (to_.val : Int)-from_.val := by
    change ((core.num.U64.wrapping_sub to_ from_).bv.setWidth 64).toInt = _
    have diff : (core.num.U64.wrapping_sub to_ from_).bv.toNat = (2^64-from_.val+to_.val) % 2^64 := by
      change (to_.bv-from_.bv).toNat = _
      rw [BitVec.toNat_sub]; rfl
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond,diff]
    split <;> omega
  rw [← place]
  by_cases fits : -2^31 ≤ (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val ∧ (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val < 2^31
  · unfold core.convert.num.TryFromI32I64.try_from at run
    rw [dite_eq_left fits] at run
    simp only [core.result.Result.is_err,bind_ok,Bool.false_eq_true,ite_false] at run
    have most : (IScalar.hcast .U64 core.num.I32.MAX : Std.U64).val = 2^31-1 := by decide
    have halves : ∀ b, h = { wide := decide (p.span > IScalar.hcast .U64 core.num.I32.MAX), bias := b } → p.span.val < 2^31 := fun b is => by
      rw [is] at same
      have := of_decide_eq_false same
      have : p.span.val ≤ (IScalar.hcast .U64 core.num.I32.MAX : Std.U64).val := by scalar_tac
      omega
    split at run
    · have is := (Result.ok_injective run).symm
      refine ⟨halves _ is,fun none_ => ?_,by omega,by omega⟩
      rw [is] at none_; cases none_
    · have is := (Result.ok_injective run).symm
      refine ⟨halves _ is,fun none_ => ?_,by omega,by omega⟩
      rw [is] at none_
      have none_ : (core.num.U64.wrapping_add to_ (core.convert.num.FromU64U8.from p.phase) &&& core.convert.num.FromU64U8.from p.mask) = 0#u64 := by
        simpa using none_
      have zero := congrArg UScalar.val none_
      rw [UScalar.val_and] at zero
      have done_ : (to_.val+p.phase.val) % 2^Std.U64.numBits &&& p.mask.val = 0 := by simpa [Std.U64.size] using zero
      rwa [show Std.U64.numBits = 64 by simp [Std.U64.numBits]] at done_
  · unfold core.convert.num.TryFromI32I64.try_from at run
    rw [dite_eq_right fits] at run
    simp only [core.result.Result.is_err,bind_ok,ite_true] at run
    split at run <;>
    · have is := (Result.ok_injective run).symm
      rw [is] at same; cases same

-- As in `described`.
set_option linter.unusedSimpArgs false in
/-- The other way around: if the distance and the size fit, the hints ask for no wide record. So the layout can settle. -/
theorem hinted (p : Plan) (frames code : Std.U64) (x64 : p.x64 = true) (narrow : p.wide = false) (span : p.span.val < 2^31) (space : frames.val+p.offset.val+p.fde.val+8 < 2^64)
    (reach : -2^31 ≤ ((core.num.U64.wrapping_add code p.code_offset).val : Int)-(frames.val+p.offset.val+p.fde.val+8 : Nat) ∧
      ((core.num.U64.wrapping_add code p.code_offset).val : Int)-(frames.val+p.offset.val+p.fde.val+8 : Nat) < 2^31) : ∃ h, Plan.hints p frames code = ok h ∧ h.wide = false := by
  have same_ : (core.convert.num.FromUsizeU8.from p.fde).val = p.fde.val := by simp
  have small : p.fde.val < 256 := p.fde.bv.isLt
  have max_ := usize 1000 (by decide)
  obtain ⟨at_,add₁,wadd₁,val₁⟩ := Straight.plusSize (core.convert.num.FromUsizeU8.from p.fde) 8#usize (by rw [same_]; change p.fde.val+8 ≤ _; omega)
  rw [same_] at val₁
  change at_.val = p.fde.val+8 at val₁
  have b₁ := And.intro add₁ wadd₁
  have wide_ : (UScalar.cast .U64 at_).val = p.fde.val+8 := by
    rw [UScalar.cast_val_eq,val₁]; exact Nat.mod_eq_of_lt (by change _ < 2^64; omega)
  have place : (core.num.U64.wrapping_add (core.num.U64.wrapping_add frames p.offset) (UScalar.cast .U64 at_)).val =
      frames.val+p.offset.val+p.fde.val+8 := by
    change ((frames.val+p.offset.val) % 2^64+(UScalar.cast .U64 at_).val) % 2^64 = _
    rw [wide_]; omega
  simp only [Plan.hints,Plan.pc_offset,lift,bind_ok,b₁,narrow,x64,Bool.false_eq_true,ite_false,ite_true]
  generalize core.num.U64.wrapping_add (core.num.U64.wrapping_add frames p.offset) (UScalar.cast .U64 at_) = from_ at place ⊢
  generalize core.num.U64.wrapping_add code p.code_offset = to_ at reach ⊢
  have far : (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val = (to_.val : Int)-from_.val := by
    change ((core.num.U64.wrapping_sub to_ from_).bv.setWidth 64).toInt = _
    have diff : (core.num.U64.wrapping_sub to_ from_).bv.toNat = (2^64-from_.val+to_.val) % 2^64 := by
      change (to_.bv-from_.bv).toNat = _
      rw [BitVec.toNat_sub]; rfl
    rw [BitVec.setWidth_eq,BitVec.toInt_eq_toNat_cond,diff]
    have top : to_.val < 2^64 := to_.bv.isLt
    split <;> omega
  have fits : -2^31 ≤ (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val ∧ (UScalar.hcast .I64 (core.num.U64.wrapping_sub to_ from_)).val < 2^31 := by omega
  have most : (IScalar.hcast .U64 core.num.I32.MAX : Std.U64).val = 2^31-1 := by decide
  have small_ : decide (p.span > IScalar.hcast .U64 core.num.I32.MAX) = false := by
    refine decide_eq_false fun big => ?_
    have : (IScalar.hcast .U64 core.num.I32.MAX : Std.U64).val < p.span.val := big
    omega
  unfold core.convert.num.TryFromI32I64.try_from
  rw [dite_eq_left fits]
  simp only [core.result.Result.is_err,bind_ok,Bool.false_eq_true,ite_false,small_]
  split
  · exact ⟨_,rfl,rfl⟩
  · exact ⟨_,rfl,rfl⟩

#print axioms described
#print axioms decoded
#print axioms relocated
#print axioms placed
#print axioms settled
#print axioms hinted
end PltRecord
