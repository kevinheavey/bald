import CrelTables
import ParseReturns

/-! The decoder of compact relocation tables returns for every table, and refuses only a table that the reference refuses. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns LinkBytes
namespace bald_input_parse.bald_elf_crel
open LinkCrel (Cursor Record)
open bald_reloc_records (CompactRela)
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

/-- The end of a read: it stays in the table, and an error means that the reference refuses too. -/
def Ends {α β : Type} (s : Slice Std.U8) (ref : Except String β) (r : core.result.Result α Malformed) (q : Std.Usize) : Prop :=
  q.val ≤ s.val.length ∧ ∀ e, r = .Err e → Fails ref

theorem up_returns {x : Std.U64} {n : Std.U32} (h : n.val < 64) : Returns (x <<< n) := ⟨_,Straight.shlBy x n h⟩
theorem down_returns {x : Std.U64} {n : Std.U32} (h : n.val < 64) : Returns (x >>> n) := ⟨_,Straight.shrBy x n h⟩

theorem passed_on {β ε : Type} {e : ε} : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame ε) (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

/-- The error is passed on. -/
macro "refused" : tactic => `(tactic| (refine Yields.step ⟨_,passed_on⟩ fun _ run => ?_; cases ParseRun.same (passed_on.symm.trans run); try dsimp only))

/-- Room for the next byte. -/
macro "one_more " h:term : tactic => `(tactic| first | exact ParseReturns.value | exact ParseReturns.plus $h)

theorem leb_returns {signed} {s : Slice Std.U8} {pos} (inside : pos.val ≤ s.val.length) : Returns (leb signed s pos) := by
  rw [leb_general]
  have most := s.property
  refine looped (fun a => a.1.val ≤ s.val.length ∧ ∃ i, i < 10 ∧ a.2.2.val = 7*i ∧ a.2.1.val < 2^(7*i)) (fun a => s.val.length - a.1.val) ?_ ?_ _
    ⟨inside,0,by decide,rfl,by show 0 < 2^(7*0); decide⟩
  · rintro ⟨pos,v,sh⟩ ⟨inside,i,lt,shift,small⟩
    dsimp only at inside shift small ⊢
    unfold leb_loop0.body
    refine step ⟨_,rfl⟩ fun o get => ?_
    have get : o = s.val[pos.val]? := by simpa [core.slice.Slice.get,core.slice.index.Usize.get,eq_comm] using get
    subst get
    cases here : s.val[pos.val]? with
    | none => exact ParseReturns.value
    | some byte =>
    have in_ := (List.getElem?_eq_some_iff.mp here).1
    dsimp only
    refine step (by one_more (by scalar_tac)) fun p1 _ => ?_
    refine step ParseReturns.value fun payload _ => ?_
    have tail : Returns (do
        let i ← lift (core.convert.num.FromU64U8.from payload)
        let i1 ← i <<< sh
        ok i1) := step ParseReturns.value fun _ _ => step (by first | exact ParseReturns.value | exact up_returns (by omega)) fun _ _ => ParseReturns.value
    have seven : Returns (sh + 7#u32) := ParseReturns.plus (by rw [shift]; scalar_tac)
    refine ParseReturns.either (fun _ => ?_) fun _ => ?_
    · refine step (by through) fun b _ => ParseReturns.either (fun _ => ParseReturns.value) fun _ => ?_
      refine step ParseReturns.value fun i _ => step (by first | exact ParseReturns.value | exact up_returns (by omega)) fun _ _ => ?_
      refine step ParseReturns.value fun _ _ => step ParseReturns.value fun _ _ => ParseReturns.either (fun _ => ?_) fun _ => ?_
      · refine ParseReturns.either (fun _ => ?_) fun _ => ParseReturns.value
        refine step ParseReturns.value fun _ _ => ParseReturns.either (fun _ => ?_) fun _ => ParseReturns.value
        refine ParseReturns.either (fun less => ?_) fun _ => ParseReturns.value
        have less : sh.val < 63 := less
        refine step (by one_more (by rw [shift]; scalar_tac)) fun n sum => ?_
        have sum := added32 (a := sh) (b := 7#u32) (by rw [shift]; show 7*_+7 < _; omega) (by either sum)
        exact step (by first | exact ParseReturns.value | exact up_returns (by rw [sum,shift]; show 7*_+7 < _; omega)) fun _ _ => step ParseReturns.value fun _ _ => ParseReturns.value
      · refine step (by one_more (by rw [shift]; scalar_tac)) fun _ _ => ParseReturns.either (fun _ => ParseReturns.value) fun _ => ParseReturns.value
    · refine step ParseReturns.value fun i _ => step (by first | exact ParseReturns.value | exact up_returns (by omega)) fun _ _ => ?_
      refine step ParseReturns.value fun _ _ => step ParseReturns.value fun _ _ => ParseReturns.either (fun _ => ?_) fun _ => ?_
      · refine ParseReturns.either (fun _ => ?_) fun _ => ParseReturns.value
        refine step ParseReturns.value fun _ _ => ParseReturns.either (fun _ => ?_) fun _ => ParseReturns.value
        refine ParseReturns.either (fun less => ?_) fun _ => ParseReturns.value
        have less : sh.val < 63 := less
        refine step (by one_more (by rw [shift]; scalar_tac)) fun n sum => ?_
        have sum := added32 (a := sh) (b := 7#u32) (by rw [shift]; show 7*_+7 < _; omega) (by either sum)
        exact step (by first | exact ParseReturns.value | exact up_returns (by rw [sum,shift]; show 7*_+7 < _; omega)) fun _ _ => step ParseReturns.value fun _ _ => ParseReturns.value
      · refine step (by one_more (by rw [shift]; scalar_tac)) fun _ _ => ParseReturns.either (fun _ => ParseReturns.value) fun _ => ParseReturns.value
  · rintro ⟨pos,v,sh⟩ ⟨pos',v',sh'⟩ ⟨inside,i,lt,shift,small⟩ run
    obtain ⟨b,here,big,less,next,sum,shift'⟩ := step_ok lt shift small run
    obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp here
    have in_ := (List.getElem?_eq_some_iff.mp found).1
    have power : 2^(7*(i+1)) = 128 * 2^(7*i) := by rw [Nat.mul_add,Nat.pow_add]; omega
    have part : x.val % 128 * 2^(7*i) ≤ 127 * 2^(7*i) := Nat.mul_le_mul_right _ (by omega)
    dsimp only at *
    exact ⟨⟨by omega,i+1,by omega,shift',by omega⟩,by omega⟩

theorem leb_yields {signed} {s : Slice Std.U8} {pos} (inside : pos.val ≤ s.val.length) :
    Yields (leb signed s pos) fun r => Ends s (LinkCrel.leb (bytes s.val) pos.val signed) r.1 r.2 := by
  obtain ⟨⟨r,q⟩,run⟩ := leb_returns (signed := signed) inside
  refine ⟨_,run,?_⟩
  cases r with
  | Ok w => exact ⟨leb_inside run,nofun⟩
  | Err e => exact ⟨(leb_fails inside run).1,fun _ _ => (leb_fails inside run).2⟩

theorem changed_yields {s : Slice Std.U8} {pos b v} (bits : Nat) (inside : pos.val ≤ s.val.length) :
    Yields (changed s pos b v) fun r => Ends s (LinkCrel.delta (bytes s.val) pos.val v.val bits b) r.1 r.2 := by
  unfold changed LinkCrel.delta
  refine Yields.either (fun yes => ?_) fun _ => Yields.value ⟨inside,nofun⟩
  rw [yes]
  refine Yields.next (leb_yields inside) fun r _ ends => ?_
  obtain ⟨r,q⟩ := r
  cases r with
  | Ok d => known; known; exact Yields.value ⟨ends.1,nofun⟩
  | Err e => known; refused; exact Yields.value ⟨ends.1,fun _ _ => fails_bind (ends.2 e rfl)⟩

theorem advance_yields {s : Slice Std.U8} {pos first flags} (two : flags.val = 2 ∨ flags.val = 3) (inside : pos.val ≤ s.val.length) :
    Yields (advance s pos first flags) fun r => Ends s (if first.val < 128 then pure (0,pos.val) else LinkCrel.leb (bytes s.val) pos.val false) r.1 r.2 := by
  unfold advance
  refine Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => ?_
  refine Yields.step (by first | exact ParseReturns.value | exact down_returns (by omega)) fun low _ => ?_
  refine Yields.step ParseReturns.value fun top high => ?_
  have high : top = 0#u8 ↔ first.val < 128 := by rw [← same high]; exact high_bit first
  refine Yields.either (fun _ => Yields.value ⟨inside,nofun⟩) fun more => ?_
  rw [ite_eq_right (fun e => more (high.mpr e))]
  refine Yields.next (leb_yields inside) fun r _ ends => ?_
  obtain ⟨r,q⟩ := r
  cases r with
  | Ok d =>
    refine Yields.step ⟨_,rfl⟩ fun cf go => ?_
    cases same go
    refine Yields.step (by first | exact ParseReturns.value | exact ParseReturns.minus (by show flags.val ≤ 7; omega)) fun _ _ => ?_
    exact Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => Yields.value ⟨ends.1,nofun⟩
  | Err e => known; refused; exact Yields.value ⟨ends.1,fun _ _ => ends.2 e rfl⟩

theorem symbol_yields {s : Slice Std.U8} {pos first sy mx} (inside : pos.val ≤ s.val.length) :
    Yields (next_symbol s pos first sy mx) fun r => Ends s (LinkCrel.delta (bytes s.val) pos.val sy.val 32 (first.val &&& 1 != 0)) r.1 r.2.1 := by
  unfold next_symbol LinkCrel.delta
  refine Yields.step ParseReturns.value fun i low => ?_
  have flag : (i != 0#u8) = (first.val &&& 1 != 0) := by rw [← same low]; exact bit first _ _ rfl
  rw [← flag]
  refine Yields.either (fun _ => Yields.value ⟨inside,nofun⟩) fun no => ?_
  have : (i != 0#u8) = true := by simpa using no
  rw [this]
  refine Yields.next (leb_yields inside) fun r _ ends => ?_
  obtain ⟨r,q⟩ := r
  cases r with
  | Ok d => known; exact Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => Yields.value ⟨ends.1,nofun⟩
  | Err e => known; refused; exact Yields.value ⟨ends.1,fun _ _ => fails_bind (ends.2 e rfl)⟩

/-- The conversion of a row returns, and `W` holds of its errors. -/
def Talks {T T1 : Type} (conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)) (P : T1 → Prop) (W : Malformed → Prop) : Prop :=
  ∀ c x, P c → Yields (conv.call_mut c x) fun r => ∀ e, r.1 = .Err e → W e

/-- A record that starts at a byte that is there. -/
theorem read_eq {b : ByteArray} {h : Nat} {c : Cursor} {x : UInt8} (there : b[c.pos]? = some x) : LinkCrel.read b h c = (do
    let (hi,pos) ← (if x.toNat < 128 then pure (0,c.pos+1) else LinkCrel.leb b (c.pos+1) false : Except String (Nat × Nat))
    let (symbol,pos) ← LinkCrel.delta b pos c.symbol 32 (x.toNat &&& 1 != 0)
    let (code,pos) ← LinkCrel.delta b pos c.code 32 (x.toNat &&& 2 != 0)
    let (addend,pos) ← LinkCrel.delta b pos c.addend 64 (LinkCrel.explicit h && x.toNat &&& 4 != 0)
    let flags := if LinkCrel.explicit h then 3 else 2
    let units := (c.units + (((x.toNat % 128) >>> flags) + (hi <<< (7-flags)))) % 2^64
    return (⟨(units <<< (h % 4)) % 2^64,symbol,code,addend⟩,⟨pos,units,symbol,code,addend⟩)) := by
  unfold LinkCrel.read
  rw [there]
  dsimp only
  split <;> rfl

set_option maxHeartbeats 1000000 in
open core.mem.maybe_uninit in
/-- One round of the loop returns if there is a slot for its record. -/
theorem record_yields {T T1 : Type} {conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)} {P W} (talks : Talks conv P W)
    {into_back} {s : Slice Std.U8} {addends flags scale} {h : Nat} (form : Form h addends flags scale)
    {l : Slice (MaybeUninit T)} {k : Nat} {back pos c off sy ki ad mx high} (lt : k < l.val.length) (pc : P c) :
    Yields (decode_records_loop.body conv into_back s addends flags scale ⟨l,k⟩ back pos c off sy ki ad mx high) fun y => match y with
      | .cont (_,_,pos',_) => pos'.val ≤ s.val.length
      | .done (r,_) => ∃ e, r = .Err e ∧ (W e ∨ Fails (LinkCrel.read (bytes s.val) h ⟨pos.val,off.val,sy.val,ki.val,ad.val⟩)) := by
  have most := s.property
  unfold decode_records_loop.body core.slice.iter.IteratorIterMut.next
  simp only [show k < l.len.val from lt,_root_.dite_true]
  known
  refine Yields.step ⟨_,rfl⟩ fun o get => ?_
  have get : o = s.val[pos.val]? := by simpa [core.slice.Slice.get,core.slice.index.Usize.get,eq_comm] using get
  subst get
  cases there : s.val[pos.val]? with
  | none => exact Yields.value ⟨_,rfl,.inr (by unfold LinkCrel.read; rw [byte_there,there]; exact ⟨_,rfl⟩)⟩
  | some first =>
  have in_ := (List.getElem?_eq_some_iff.mp there).1
  rw [read_eq (x := raw first) (by rw [byte_there,there]; rfl)]
  simp only [raw_nat]
  refine Yields.step (by one_more (by scalar_tac)) fun p1 next => ?_
  have next := next_ok rfl in_ (by either next)
  refine Yields.next (advance_yields form.two (by omega)) fun r a1 e1 => ?_
  obtain ⟨r,p2⟩ := r
  rw [next] at e1
  cases r with
  | Err e => known; refused; exact Yields.value ⟨_,rfl,.inr (fails_bind (e1.2 e rfl))⟩
  | Ok v1 =>
  obtain ⟨_,hi,read1,_⟩ := advance_ok form.two a1
  rw [next] at read1
  rw [read1]
  known
  refine Yields.step ParseReturns.value fun off' _ => ?_
  refine Yields.next (symbol_yields e1.1) fun r a2 e2 => ?_
  obtain ⟨r,p3,mx'⟩ := r
  cases r with
  | Err e => 
    known; refused
    refine Yields.value ⟨_,rfl,.inr ?_⟩
    simp only [Bind.bind,Except.bind]
    exact fails_bind (e2.2 e rfl)
  | Ok sy' =>
  have read2 := (symbol_ok a2).2.1
  known
  refine Yields.step ParseReturns.value fun b2 bit2 => ?_
  refine Yields.step ParseReturns.value fun w2 wide2 => ?_
  have w2_ : w2.val = ki.val := by rw [← same wide2]; exact core.convert.num.FromU64U32.from_val_eq _
  have b2_ : (b2 != 0#u8) = (first.val &&& 2 != 0) := by rw [← same bit2]; exact bit first _ _ rfl
  refine Yields.next (changed_yields 32 e2.1) fun r a3 e3 => ?_
  obtain ⟨r,p4⟩ := r
  rw [b2_,w2_] at e3
  cases r with
  | Err e =>
    known; refused
    refine Yields.value ⟨_,rfl,.inr ?_⟩
    simp only [Bind.bind,Except.bind,read2]
    exact fails_bind (e3.2 e rfl)
  | Ok v3 =>
  obtain ⟨_,read3⟩ := changed_ok 32 (by decide) (by rw [w2_]; exact ki.hBounds) a3
  rw [b2_,w2_] at read3
  known
  refine Yields.step ParseReturns.value fun ki' _ => ?_
  refine Yields.next (Q := fun p => p.1 = (LinkCrel.explicit h && first.val &&& 4 != 0)) ?_ fun p _ flag => ?_
  · rw [← form.addends]
    refine Yields.either (fun yes => ?_) fun no => Yields.value (by simp only [Bool.not_eq_true] at no; rw [no]; rfl)
    rw [yes]
    exact Yields.step ParseReturns.value fun b4 bit4 => Yields.value (by dsimp only; rw [← same bit4]; exact bit first _ _ rfl)
  obtain ⟨b,back1⟩ := p
  dsimp only at flag
  subst flag
  refine Yields.next (changed_yields 64 e3.1) fun r a4 e4 => ?_
  obtain ⟨r,p5⟩ := r
  cases r with
  | Err e =>
    known; refused
    refine Yields.value ⟨_,rfl,.inr ?_⟩
    simp only [Bind.bind,Except.bind,read2,read3]
    exact fails_bind (e4.2 e rfl)
  | Ok v4 =>
  known
  refine Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => ?_
  refine Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun w3 _ => ?_
  refine Yields.step (by first | exact ParseReturns.value | exact ⟨_,Straight.shl w3 32#i32 (by decide)⟩) fun _ _ => ?_
  refine Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => Yields.step ParseReturns.value fun _ _ => ?_
  refine Yields.next (talks _ _ pc) fun r _ tells => ?_
  obtain ⟨r,c'⟩ := r
  cases r with
  | Err e => known; refused; exact Yields.value ⟨_,rfl,.inl (tells e rfl)⟩
  | Ok t => known; known; exact Yields.value e4.1

/-- What was written: every slot before `k`, and no other. -/
def Fills {T : Type} (n k : Nat) (back : core.slice.iter.IterMut (core.mem.maybe_uninit.MaybeUninit T) → core.slice.iter.IterMut (core.mem.maybe_uninit.MaybeUninit T)) : Prop :=
  ∀ im, im.slice.val.length = n → (back im).slice.val.length = n ∧ ∀ j : Nat,
    (j < k → ∃ t, (back im).slice.val[j]? = some (some t)) ∧ (k ≤ j → (back im).slice.val[j]? = im.slice.val[j]?)

theorem Fills.next {T : Type} {n k : Nat} {back} {t : T} (seen : Fills n k back) (lt : k < n) :
    Fills n (k+1) fun im => back ⟨im.slice.setAtNat k (some t),im.i⟩ := by
  intro im len
  obtain ⟨size,rest⟩ := seen ⟨im.slice.setAtNat k (some t),im.i⟩ (by simpa [Slice.setAtNat] using len)
  refine ⟨size,fun j => ?_⟩
  obtain ⟨a,b⟩ := rest j
  constructor
  · intro less
    by_cases eq : j = k
    · refine ⟨t,?_⟩
      dsimp only
      rw [b (by omega),eq]
      simp only [Slice.setAtNat,Slice.from_val]
      exact List.getElem?_set_self (by omega)
    · exact a (by omega)
  · intro le
    dsimp only
    rw [b (by omega)]
    simp only [Slice.setAtNat,Slice.from_val]
    exact List.getElem?_set_ne (by omega)

open core.mem.maybe_uninit in
theorem init_returns {T : Type} {o : Slice (MaybeUninit T)} (all : ∀ j < o.val.length, ∃ t, o.val[j]? = some (some t)) :
    Returns (SliceMaybeUninit.assume_init_ref o) := by
  unfold SliceMaybeUninit.assume_init_ref
  refine ParseReturns.either (fun _ => ParseReturns.value) fun no => (no ?_).elim
  rw [List.all_eq_true]
  intro x mem
  obtain ⟨j,here⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨t,is⟩ := all j (List.getElem?_eq_some_iff.mp here).1
  cases here.symm.trans is
  rfl

open core.mem.maybe_uninit in
/-- The loop returns if the buffer has a slot for each record. If it refuses the rows, the conversion refused one, or the reference does not end where the table does. -/
theorem rows_yields {T T1 : Type} {conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)} {P W} (talks : Talks conv P W)
    {Y} (keeps : Keeps conv P Y) {s : Slice Std.U8} {addends flags scale} {h : Nat} (form : Form h addends flags scale) {l : Slice (MaybeUninit T)} :
    ∀ (n k : Nat) back pos c off sy ki ad mx high, l.val.length = k + n → P c → Fills l.val.length k back →
    Yields (decode_records_loop conv (fun it => it.slice) ⟨l,k⟩ back s pos c addends flags scale off sy ki ad mx high) fun r => ∀ e, r.1 = .Err e →
      W e ∨ ∀ acc xs, LinkCrel.many (bytes s.val) h n ⟨pos.val,off.val,sy.val,ki.val,ad.val⟩ acc ≠ .ok (xs,s.val.length) := by
  intro n
  induction n with
  | zero =>
    intro k back pos c off sy ki ad mx high len pc seen
    unfold decode_records_loop
    rw [loop]
    unfold decode_records_loop.body core.slice.iter.IteratorIterMut.next
    simp only [show ¬k < l.len.val from (by show ¬k < l.val.length; omega),_root_.dite_false]
    refine Yields.next (Q := fun y => ∃ r, y = .done r ∧ ∀ e, r.1 = .Err e → pos.val ≠ s.val.length) ?_ fun y _ is => ?_
    · known
      refine Yields.either (fun ends => Yields.value ⟨_,rfl,fun _ _ e => ?_⟩) fun _ => ?_
      · have ends : pos ≠ s.len := by simpa using ends
        exact ends (UScalar.eq_of_val_eq e)
      obtain ⟨size,all⟩ := seen ⟨l,k⟩ rfl
      refine Yields.step (init_returns fun j lt => (all j).1 (by have lt : j < (back ⟨l,k⟩).slice.val.length := lt; omega)) fun rows _ => Yields.value ⟨_,rfl,nofun⟩
    obtain ⟨r,rfl,ends⟩ := is
    exact Yields.value fun e is => .inr fun acc xs run => ends e is (congrArg Prod.snd (Except.ok.inj run))
  | succ n ih =>
    intro k back pos c off sy ki ad mx high len pc seen
    have lt : k < l.val.length := by omega
    unfold decode_records_loop
    rw [loop]
    refine Yields.next (record_yields talks form lt pc) fun y step is => ?_
    obtain ⟨back',pos',c',off',sy',ki',ad',mx',high',rfl,-,-,-,-,-,rec_,x,t,read,-,-,call,rfl⟩ | ⟨res,o,rfl,_⟩ := record_ok form step
    · obtain ⟨r,run,tells⟩ := ih (k+1) _ pos' c' off' sy' ki' ad' mx' high' (by omega) (keeps _ _ _ _ pc call).1 (seen.next lt)
      refine ⟨r,run,fun e is => (tells e is).imp id fun no acc xs all => no (rec_ :: acc) xs ?_⟩
      rw [LinkCrel.many,read] at all
      exact all
    · obtain ⟨e,rfl,is⟩ := is
      refine Yields.value fun e' same_ => ?_
      cases same_
      refine is.imp id fun bad acc xs all => ?_
      rw [LinkCrel.many] at all
      exact (fails_bind bad).never all

theorem few_rows {b : ByteArray} {h : Nat} : ∀ {n c acc xs stop}, LinkCrel.many b h n c acc = .ok (xs,stop) → xs.length = acc.length + n := by
  intro n
  induction n with
  | zero => intro c acc xs stop run; cases run; simp
  | succ n ih =>
    intro c acc xs stop run
    rw [LinkCrel.many] at run
    cases read : LinkCrel.read b h c with
    | error e => rw [read] at run; cases run
    | ok p =>
      rw [read] at run
      have := ih run
      rw [this,List.length_cons]; omega

/-- A table has at least a byte for each row. -/
theorem decode_counts {b : ByteArray} {t} (h : LinkCrel.decode b = .ok t) :
    t.rows.length ≤ b.size ∧ ∃ w start, LinkCrel.leb b 0 false = .ok (w,start) ∧ t.rows.length = w/8 := by
  unfold LinkCrel.decode at h
  cases head : LinkCrel.leb b 0 false with
  | error e => rw [head] at h; cases h
  | ok p =>
  obtain ⟨w,start⟩ := p
  rw [head] at h
  change (do Relr.Elf.need (start+w/8 ≤ b.size) _; let (xs,stop) ← LinkCrel.many b w (w/8) {pos := start} []; Relr.Elf.need (stop == b.size) _; return _) = _ at h
  by_cases room : start+w/8 ≤ b.size
  case neg => simp only [Relr.Elf.need,room] at h; cases h
  simp only [Relr.Elf.need,room] at h
  cases all : LinkCrel.many b w (w/8) {pos := start} [] with
  | error e => rw [all] at h; cases h
  | ok p =>
  obtain ⟨xs,stop⟩ := p
  rw [all] at h
  have := few_rows all
  by_cases ends : stop = b.size
  · simp [ends,Bind.bind,Except.bind,pure,Except.pure] at h
    subst h
    simp only [List.length_nil] at this
    show xs.length ≤ _ ∧ ∃ w' start', _ ∧ xs.length = _
    exact ⟨by omega,w,start,rfl,by omega⟩
  · simp [ends,Bind.bind,Except.bind] at h

/-- The header of a table that is too short for its records. -/
theorem decode_short {b : ByteArray} {h start : Nat} (head : LinkCrel.leb b 0 false = .ok (h,start)) (short : ¬start+h/8 ≤ b.size) : Fails (LinkCrel.decode b) := by
  unfold LinkCrel.decode
  rw [head]
  simp only [Relr.Elf.need,Bind.bind,Except.bind,short]
  exact ⟨_,rfl⟩

theorem decode_long {b : ByteArray} {h start : Nat} (head : LinkCrel.leb b 0 false = .ok (h,start))
    (no : ∀ acc xs, LinkCrel.many b h (h/8) ⟨start,0,0,0,0⟩ acc ≠ .ok (xs,b.size)) : Fails (LinkCrel.decode b) := by
  cases done_ : LinkCrel.decode b with
  | error e => exact ⟨e,rfl⟩
  | ok t =>
  exfalso
  unfold LinkCrel.decode at done_
  rw [head] at done_
  by_cases room : start+h/8 ≤ b.size
  case neg => exact (decode_short head room).never (by unfold LinkCrel.decode; rw [head]; exact done_)
  simp only [Relr.Elf.need,Bind.bind,Except.bind,room] at done_
  have no := no []
  cases all : LinkCrel.many b h (h/8) {pos := start} [] with
  | error e => rw [all] at done_; cases done_
  | ok p =>
  obtain ⟨xs,stop⟩ := p
  rw [all] at done_
  by_cases ends : stop = b.size
  · exact no xs (by rw [← ends]; exact all)
  · simp [ends] at done_

theorem count_returns {c : CrelTable} : Returns (CrelTable.count c) := by
  unfold CrelTable.count
  exact step (by first | exact ParseReturns.value | exact ⟨_,Straight.shr c.header 3#i32 (by decide)⟩) fun _ _ => ParseReturns.value

theorem count_yields {c : CrelTable} (small : c.header.val / 8 ≤ Std.Usize.max) : Yields (CrelTable.count c) fun n => n.val = c.header.val / 8 := by
  obtain ⟨n,run⟩ := count_returns (c := c)
  exact ⟨n,run,sized small run rfl⟩

open core.mem.maybe_uninit in
theorem records_yields {T T1 : Type} {conv : core.ops.function.FnMut T1 bald_elf_abi.Rela (core.result.Result T Malformed)} {P W} (talks : Talks conv P W)
    {Y} (keeps : Keeps conv P Y) {b : Slice Std.U8} {pos : Std.Usize} {header : Std.U64} {buffer : Slice (MaybeUninit T)} {c} (pc : P c)
    (count : buffer.val.length = header.val / 8) (head : LinkCrel.leb (bytes b.val) 0 false = .ok (header.val,pos.val)) :
    Yields (decode_records conv b pos header buffer c) fun r => ∀ e, r.1 = .Err e → W e ∨ Fails (LinkCrel.decode (bytes b.val)) := by
  unfold decode_records
  refine Yields.step ParseReturns.value fun i4 four => ?_
  refine Yields.step (by through) fun flags pick => ?_
  refine Yields.step ParseReturns.value fun i3 three => Yields.step ParseReturns.value fun scale cast => ?_
  have form := header_form four pick three cast
  known
  obtain ⟨r,run,tells⟩ := rows_yields talks keeps form (l := buffer) buffer.val.length 0 (fun im => im) pos c 0#u64 0#u32 0#u32 0#u64 0#u32 0#u64 (by simp) pc
    fun im len => ⟨len,fun j => ⟨by omega,fun _ => rfl⟩⟩
  refine ⟨r,run,fun e is => (tells e is).imp id fun no => decode_long head ?_⟩
  rw [← count,bytes_size]
  exact no

theorem converted {β E : Type} {inst : core.error.Error E} {e : E} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (anyhow.Error.Insts.CoreConvertFrom inst) (.Err e) = ok (.Err ()) := by
  simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,anyhow.Error.Insts.CoreConvertFrom.from]

/-- The error is passed on as an error with a message. -/
macro "reported" : tactic => `(tactic| (refine Yields.step ⟨_,converted⟩ fun _ run => ?_; cases ParseRun.same (converted.symm.trans run); try dsimp only))

theorem header_yields {b : Slice Std.U8} : Yields (CrelTable.impl.header b) fun r =>
    (∀ c, r = .Ok c → c.pos.val ≤ b.val.length) ∧ ∀ e, r = .Err e → Fails (LinkCrel.decode (bytes b.val)) := by
  unfold CrelTable.impl.header
  refine Yields.next (leb_yields (Nat.zero_le _)) fun r read ends => ?_
  obtain ⟨r,p⟩ := r
  cases r with
  | Err e => known; exact ⟨_,converted,nofun,fun _ _ => by unfold LinkCrel.decode; exact fails_bind (ends.2 e rfl)⟩
  | Ok v =>
  known
  refine Yields.step (by first | exact ParseReturns.value | exact ⟨_,Straight.shr v 3#i32 (by decide)⟩) fun i eighth => ?_
  have eighth := eighths (by either eighth)
  refine Yields.step to_usize fun r fits => ?_
  cases r with
  | Ok n => known; known; exact Yields.value ⟨fun c is => by cases is; exact ends.1,nofun⟩
  | Err e =>
    refine Yields.next (Q := fun r => ∃ x, r = .Err x) ⟨_,by simp [core.result.Result.map_err,CrelTable.header.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorError.call_once,bald_error.implementation.integer_context]; rfl,_,rfl⟩ fun r _ is => ?_
    obtain ⟨_,rfl⟩ := is
    known
    refine ⟨_,passed_on,nofun,fun _ _ => decode_short (leb_ok read) fun room => ?_⟩
    rw [bytes_size,← eighth] at room
    have := b.property
    obtain ⟨r,run,fine,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec i)
    obtain ⟨y,rfl,_⟩ := fine (by omega)
    cases same (run.symm.trans fits)

theorem parse_yields {b : Slice Std.U8} : Yields (CrelTable.parse b) fun r => ∀ e, r = .Err e → Fails (LinkCrel.decode (bytes b.val)) := by
  unfold CrelTable.parse
  refine Yields.next header_yields fun r head ends => ?_
  cases r with
  | Err e => known; exact ⟨_,passed_on,fun _ _ => ends.2 e rfl⟩
  | Ok c =>
  known
  obtain ⟨-,small,start⟩ := table_ok head
  have in_ := ends.1 c rfl
  refine Yields.next (count_yields small) fun n _ count => ?_
  refine Yields.next (Q := fun m => m.val = b.val.length - c.pos.val) ?_ fun m _ rest => ?_
  · obtain ⟨z,run,is⟩ := Straight.result (UScalar.sub_spec (x := b.len) (y := c.pos) in_)
    first
      | exact ⟨z,run,is.1⟩
      | (refine ⟨_,rfl,?_⟩
         show (UScalar.wrapping_sub _ _).val = _
         rw [UScalar.wrapping_sub_val_eq,UScalar.size_def]
         have a := b.len.hBounds
         have c' := c.pos.hBounds
         have l : b.len.val = b.val.length := rfl
         rw [l] at a ⊢
         generalize 2^UScalarTy.Usize.numBits = w at *
         rw [show b.val.length + (w - c.pos.val) = b.val.length - c.pos.val + w by omega,Nat.add_mod_right]
         exact Nat.mod_eq_of_lt (by omega))
  refine Yields.either (fun over => ?_) fun _ => Yields.value nofun
  known
  refine Yields.value fun _ _ => decode_short start fun room => ?_
  rw [bytes_size] at room
  have over : m.val < n.val := over
  omega

theorem keeps_full : Keeps (P.Insts.CoreOpsFunctionFnMutTupleTResult bald_elf_abi.Rela Malformed)
    (· = core.result.Result.Ok.constructor Malformed) (fun t x => t = x) := by
  rintro c x t c' rfl call
  peel call with r made
  cases same made
  cases same call
  exact ⟨rfl,rfl⟩

theorem full_yields {b : Slice Std.U8} {c : CrelTable} {buffer} (head : CrelTable.impl.header b = ok (.Ok c)) (room : buffer.val.length = c.header.val / 8) :
    Yields (CrelTable.full c buffer) fun r => ∀ e, r.1 = .Err e → Fails (LinkCrel.decode (bytes b.val)) := by
  obtain ⟨own,small,head⟩ := table_ok head
  unfold CrelTable.full
  refine Yields.next (count_yields small) fun n _ count => ?_
  refine Yields.either (fun no => ?_) fun _ => ?_
  · have no : n ≠ buffer.len := by simpa using no
    exact (no (UScalar.eq_of_val_eq (count.trans room.symm))).elim
  rw [own]
  refine Yields.next (records_yields (W := fun _ => False) ?_ keeps_full rfl room head) fun r _ tells => ?_
  · rintro c x rfl
    show Yields (P.Insts.CoreOpsFunctionFnMutTupleTResult.call_mut (core.result.Result.Ok.constructor Malformed) x) _
    unfold P.Insts.CoreOpsFunctionFnMutTupleTResult.call_mut
    known
    exact Yields.value nofun
  obtain ⟨r,o⟩ := r
  cases r with
  | Err e => known; reported; exact Yields.value fun _ _ => (tells e rfl).resolve_left id
  | Ok rows => known; exact Yields.value nofun

theorem encode_returns {x : bald_elf_abi.Rela} : Returns (CompactRela.encode x) := by
  unfold CompactRela.encode
  have k : (bald_reloc_records.KIND_BITS).val < 32 := by rw [bits]; decide
  obtain ⟨w,sub,sub',w_⟩ := Straight.minus32 32#u32 bald_reloc_records.KIND_BITS (Nat.le_of_lt k)
  have short : w.val < 32 := by rw [w_,bits]; decide
  refine step ParseReturns.value fun kind _ => ?_
  refine step (by first | exact ParseReturns.value | exact ⟨_,Straight.shr x.r_info 32#i32 (by decide)⟩) fun _ _ => step ParseReturns.value fun symbol _ => ?_
  refine step (by first | exact ParseReturns.value | exact ⟨_,Straight.shrBy _ _ k⟩) fun _ _ => ParseReturns.either (fun _ => ParseReturns.value) fun _ => ?_
  refine step (by first | exact ParseReturns.value | exact ⟨w,sub⟩) fun w' is => ?_
  have is : w' = w := by first | exact same (is.symm.trans sub) | exact (same is).symm.trans sub'
  subst is
  refine step (by first | exact ParseReturns.value | exact ⟨_,Straight.shrBy _ _ short⟩) fun _ _ => ParseReturns.either (fun _ => ParseReturns.value) fun _ => ?_
  refine step (by
    obtain ⟨r,run,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec x.r_offset)
    exact ⟨r,run⟩) fun r _ => ?_
  refine step (by cases r <;> exact ⟨_,rfl⟩) fun o _ => ?_
  cases o with
  | none => exact step ⟨_,rfl⟩ fun _ run => by cases same run; exact ParseReturns.residual_option
  | some off =>
  refine step ⟨_,rfl⟩ fun _ run => ?_
  cases same run
  dsimp only
  refine step (by unfold core.convert.num.TryFromI32I64.try_from; split <;> exact ParseReturns.value) fun r _ => ?_
  refine step (by cases r <;> exact ⟨_,rfl⟩) fun o _ => ?_
  cases o with
  | none => exact step ⟨_,rfl⟩ fun _ run => by cases same run; exact ParseReturns.residual_option
  | some add =>
  refine step ⟨_,rfl⟩ fun _ run => ?_
  cases same run
  dsimp only
  exact step (by first | exact ParseReturns.value | exact ⟨_,Straight.shlBy _ _ k⟩) fun _ _ => step ParseReturns.value fun _ _ => ParseReturns.value

theorem keeps_compact : Keeps CrelTable.compact_rows.closure.Insts.CoreOpsFunctionFnMutTupleRelaResultCompactRelaMalformed
    (fun _ => True) (fun c x => CompactRela.decode c = ok x) := by
  intro c x t c' _ call
  refine ⟨trivial,?_⟩
  peel call with e encoded
  peel call with r taken
  cases same call
  cases supplied taken
  obtain ⟨y,full⟩ := expands t
  show CompactRela.decode t = ok x
  rw [full,kept encoded full]

theorem compact_yields {b : Slice Std.U8} {c : CrelTable} {buffer} (head : CrelTable.impl.header b = ok (.Ok c)) (room : buffer.val.length = c.header.val / 8) :
    Yields (CrelTable.compact c buffer) fun r => ∀ e, r.1 = .Err e → Fails (LinkCrel.decode (bytes b.val)) := by
  obtain ⟨own,small,head⟩ := table_ok head
  unfold CrelTable.compact
  refine Yields.next (Q := fun r => ∀ e, r.1 = .Err e → Fails (LinkCrel.decode (bytes b.val))) ?_ fun r _ tells => ?_
  · unfold CrelTable.fill_compact
    refine Yields.next (count_yields small) fun n _ count => ?_
    refine Yields.either (fun no => ?_) fun _ => ?_
    · have no : n ≠ buffer.len := by simpa using no
      exact (no (UScalar.eq_of_val_eq (count.trans room.symm))).elim
    rw [own]
    unfold CrelTable.compact_rows
    refine Yields.next (records_yields (W := (· = .WideRecord)) ?_ keeps_compact trivial room head) fun r _ tells => ?_
    · intro c x _
      show Yields (CrelTable.compact_rows.closure.Insts.CoreOpsFunctionFnMutTupleRelaResultCompactRelaMalformed.call_mut c x) _
      unfold CrelTable.compact_rows.closure.Insts.CoreOpsFunctionFnMutTupleRelaResultCompactRelaMalformed.call_mut
      refine Yields.step encode_returns fun o _ => ?_
      cases o with
      | none => known; exact Yields.value fun e is => by cases is; rfl
      | some y => known; exact Yields.value nofun
    obtain ⟨r,o⟩ := r
    cases r with
    | Ok rows => exact Yields.value nofun
    | Err e =>
      have tells := tells e rfl
      cases e <;> first
        | exact Yields.value nofun
        | (known; exact Yields.value fun _ _ => tells.resolve_left nofun)
  obtain ⟨r,o⟩ := r
  cases r with
  | Err e => known; refused; exact Yields.value fun _ _ => tells e rfl
  | Ok v => known; cases v <;> (known; exact Yields.value nofun)

theorem decode_yields {b : Slice Std.U8} {c : CrelTable} (parsed : CrelTable.parse b = ok (.Ok c)) :
    Yields (CrelTable.decode c) fun r => ∀ e, r = .Err e → Fails (LinkCrel.decode (bytes b.val)) := by
  have head := head_of parsed
  have small := (table_ok head).2.1
  unfold CrelTable.decode
  refine Yields.next (count_yields small) fun n _ count => ?_
  unfold uninit_rows
  known; known
  refine Yields.next (full_yields head (by simp [count])) fun r run tells => ?_
  obtain ⟨r,o⟩ := r
  cases r with
  | Err e => known; exact ⟨_,passed_on,fun _ _ => tells e rfl⟩
  | Ok ir =>
  known
  obtain ⟨_,_,_,_,slots,_⟩ := full_ok head run
  refine Yields.step ?_ fun _ _ => Yields.value nofun
  unfold initialized_rows
  refine ParseReturns.either (fun _ => ParseReturns.value) fun no => (no ?_).elim
  simp only [alloc.vec.Vec.val]
  rw [slots]
  simp

#print axioms parse_yields
#print axioms decode_yields

end bald_input_parse.bald_elf_crel

namespace bald_input_parse
open bald_elf_crel bald_reloc_records bald_input_relocations
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
theorem arena_yields {T : Type} {m : Result Std.Usize} {a} {n : Nat} (h : Yields m (·.val = n)) :
    Yields (do let i ← m; bald_input_storage.LinkArena.slice_uninit T a i) fun p => p.1.val.length = n :=
  Yields.next h fun i _ is => ⟨_,rfl,by simp [is]⟩

omit [Calls σ] in
theorem retained_yields {b : Slice Std.U8} {c : CrelTable} {storage} (parsed : CrelTable.parse b = ok (.Ok c)) :
    Yields (decoded.retained (σ := σ) storage c) fun r => ∀ e, r = .Err e → Fails (LinkCrel.decode (bytes b.val)) := by
  have head := head_of parsed
  have small := (bald_elf_crel.table_ok head).2.1
  unfold decoded.retained
  refine Yields.next (Q := fun s => s.val.length = c.header.val / 8) ?_ fun s _ room => ?_
  · exact Yields.next (arena_yields (count_yields small)) fun p _ len => Yields.value len
  refine Yields.next (bald_elf_crel.compact_yields head room) fun r _ tells => ?_
  obtain ⟨r,o⟩ := r
  cases r with
  | Err e => known; exact ⟨_,passed_on,fun _ _ => tells e rfl⟩
  | Ok v =>
  known
  cases v with
  | Complete ir => exact Yields.value nofun
  | NeedsFull =>
  refine Yields.next (Q := fun s => s.val.length = c.header.val / 8) ?_ fun s _ room => ?_
  · exact Yields.next (arena_yields (count_yields small)) fun p _ len => Yields.value len
  refine Yields.next (full_yields head room) fun r _ tells => ?_
  obtain ⟨r,o⟩ := r
  cases r with
  | Err e => known; exact ⟨_,passed_on,fun _ _ => tells e rfl⟩
  | Ok ir => known; exact Yields.value nofun

#print axioms retained_yields

end bald_input_parse
