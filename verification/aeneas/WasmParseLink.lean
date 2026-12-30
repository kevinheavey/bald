import IteratorStream
import WasmParseCustom

/-! What `link` and the steps after it change in an object. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open PartialLoop (bound)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

/-- The symbol that Bald gives the table of functions if the file has none for it. -/
def indirect (i : Std.U32) : Symbol :=
  { kind := 5#u8, flags := 144#u32, index := i, offset := 0#u64, size := 0#u64, alignment := 0#u32, «name» := bald_wasm_types.table_type.INDIRECT }

theorem slice_got {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h
  · simp at h
  · rename_i y e
    cases ok_inj h
    exact e

/-- Import `i` of a table is the table of functions, and has no symbol. -/
def Omits (o : Object) (i : Nat) : Prop :=
  (∃ im, o.tables.val[i]? = some im ∧ im.name = bald_wasm_types.table_type.INDIRECT) ∧ ∀ s ∈ o.symbols.val, s.kind = 5#u8 → s.index.val ≠ i

/-- `v` has the symbols of `o`, and perhaps one for the table of functions after them: only if some other table has a symbol, and this one has none.
`n` is the number of tables that have one. -/
def Extended (o : Object) (n : Nat) (v : alloc.vec.Vec Symbol) : Prop :=
  v = o.symbols ∨ ∃ i idx, v.val = o.symbols.val ++ [indirect i] ∧ n ≠ 0 ∧ Omits o idx ∧ i.val = idx % 2^32

/-- What a search finds passes the test, if the test leaves its state alone. -/
theorem find_true {I T P : Type} {it : core.iter.traits.iterator.Iterator I T} {pred : core.ops.function.FnMut P T Bool} {p : P}
    (still : ∀ x b q, pred.call_mut p x = ok (b,q) → q = p) {i j : I} {x : T}
    (run : core.iter.traits.iterator.Iterator.find.default it pred i p = ok (some x,j)) : pred.call_mut p x = ok (true,p) := by
  unfold core.iter.traits.iterator.Iterator.find.default at run
  refine PartialLoop.returns (fun s : I × P => s.2 = p) (fun r : Option T × I => ∀ x, r.1 = some x → pred.call_mut p x = ok (true,p)) ?_ rfl run x rfl
  rintro ⟨i,q⟩ r rfl step
  obtain ⟨⟨y,i'⟩,-,step⟩ := bound step
  cases y with
  | none => cases ok_inj step; rintro x ⟨⟩
  | some a =>
    obtain ⟨⟨yes,q'⟩,test,step2⟩ := bound step
    obtain rfl := still _ _ _ test
    have step : (if yes = true then ok (.done (some a,i')) else ok (.cont (i',q'))) = ok r := step2
    split at step <;> cases ok_inj step
    · rintro x ⟨⟩
      rw [test,‹yes = true›]
    · rfl

theorem omitted {o : Object} {idx : Std.Usize} {st : parse.check_tables.closure_1}
    (test : parse.check_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared9UsizeBool.call_mut (o.tables,bald_wasm_types.table_type.INDIRECT,o.symbols) idx = ok (true,st)) :
    Omits o idx.val := by
  unfold parse.check_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared9UsizeBool.call_mut at test
  obtain ⟨im,at_,test⟩ := bound test
  obtain ⟨b,same,test⟩ := bound test
  split at test
  swap
  · cases ok_inj test
  rename_i yes
  obtain ⟨b1,any_,test⟩ := bound test
  have none_ : b1 = false := by
    have := (Prod.mk.inj (ok_inj test)).1
    simpa using this
  refine ⟨⟨im,slice_got at_,?_⟩,?_⟩
  · cases ok_inj ((show core.str.traits.PartialEqStr.eq im.name _ = ok (decide _) from rfl).symm.trans same)
    simpa using yes
  · unfold parse.check_tables.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call at any_
    goes any_
    obtain ⟨⟨found,_⟩,search,any_⟩ := bound any_
    cases ok_inj any_
    obtain ⟨j,h⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorSliceIter Symbol)
      parse.check_tables.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared4SymbolBool idx
      (fun s => decide (s.kind = 5#u8 ∧ UScalar.cast .Usize s.index = idx)) (fun s => by
        unfold parse.check_tables.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared4SymbolBool
        unfold parse.check_tables.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared4SymbolBool.call_mut
        by_cases k : s.kind = 5#u8 <;> simp [k,lift]) (IteratorStream.slice (alloc.vec.Vec.deref o.symbols))
    have := (Prod.mk.inj (ok_inj (h.symm.trans search))).1
    rw [none_,List.any_eq_false] at this
    intro s mem kind e
    refine this s (by simpa [alloc.vec.Vec.deref] using mem) (decide_eq_true ⟨kind,UScalar.eq_of_val_eq ?_⟩)
    exact (index_val _).trans e

theorem tables_checked {o o' : Object} {n : Std.Usize} (run : parse.check_tables o n = ok (.Ok (),o')) :
    ∃ v, o' = { o with symbols := v } ∧ Extended o n.val v := by
  unfold parse.check_tables at run
  obtain ⟨⟨v,n1⟩,first,run⟩ := bound run
  have ext : Extended o n.val v := by
    split at first
    · rename_i some_
      obtain ⟨i,-,first⟩ := bound first
      dsimp only at first
      split at first
      · obtain ⟨⟨found,_⟩,search,first⟩ := bound first
        cases found with
        | none => cases ok_inj first; exact .inl rfl
        | some index =>
          have test := find_true (fun x b q h => ?_) search
          · goes first
            obtain ⟨w,push,first⟩ := bound first
            -- Without overflow checks, Aeneas counts the new symbol here.
            first
              | cases ok_inj first
              | goes first; cases ok_inj first
            refine .inr ⟨_,index.val,PartialLoop.pushed _ push,fun zero => ?_,omitted test,UScalar.cast_val_eq .U32 index⟩
            have : n = 0#usize := UScalar.eq_of_val_eq zero
            subst this
            exact absurd some_ (by decide)
          · unfold parse.check_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleShared9UsizeBool.call_mut at h
            obtain ⟨_,-,h⟩ := bound h
            obtain ⟨_,-,h⟩ := bound h
            split at h
            · obtain ⟨_,-,h⟩ := bound h
              cases ok_inj h; rfl
            · cases ok_inj h; rfl
      · cases ok_inj first; exact .inl rfl
    · cases ok_inj first; exact .inl rfl
  refine ⟨v,?_,ext⟩
  obtain ⟨b,-,run⟩ := bound run
  goes run
  split at run
  · iterate 2 obtain ⟨_,-,run⟩ := bound run
    cases ok_inj run
  obtain ⟨b,-,run⟩ := bound run
  goes run
  split at run
  · iterate 6 obtain ⟨_,-,run⟩ := bound run
    cases ok_inj run
  · split at run
    · obtain ⟨_,-,run⟩ := bound run
      obtain ⟨_,-,run⟩ := bound run
      cases ok_inj run; rfl
    · cases ok_inj run; rfl

/-! ## Thread-local variables -/

/-- Whether `s` is a variable in a segment for thread-local ones. -/
def OnThread (data : Slice Part) (s : Symbol) : Prop :=
  s.kind = 1#u8 ∧ s.flags.val.testBit 4 = false ∧ s.flags.val.testBit 9 = false ∧ s.flags.val &&& 3 ≠ 3 ∧ ∃ c, data.val[s.index.val]? = some c ∧ c.tls = true

/-- Bald marks exactly the variables of thread-local segments as thread-local, as wasm-ld does. -/
def Marked256 (data : Slice Part) (s s' : Symbol) : Prop :=
  s' = { s with flags := s.flags ||| 256#u32 } ∧ OnThread data s ∨ s' = s ∧ ¬ OnThread data s

theorem undefined_bit (s : Symbol) : bald_wasm_object.object.Symbol.undefined s = ok (s.flags.val.testBit 4) := by
  unfold bald_wasm_object.object.Symbol.undefined
  exact (Straight.pass rfl _).trans (congrArg ok (bit_ne _ 4 _ rfl))

theorem absolute_bit (s : Symbol) : bald_wasm_object.object.Symbol.absolute s = ok (s.flags.val.testBit 9) := by
  unfold bald_wasm_object.object.Symbol.absolute
  exact (Straight.pass rfl _).trans (congrArg ok (bit_ne _ 9 _ rfl))

theorem mut_end {T : Type} (s : Slice T) (i : Nat) (over : ¬ i < s.val.length) :
    core.slice.iter.IteratorIterMut.next (⟨s,i⟩ : IterMut T) = ok (none,⟨s,i⟩,fun it _ => it) := by
  simp only [core.slice.iter.IteratorIterMut.next,dite_eq_right (show ¬ i < s.len.val from over)]

theorem mut_next {T : Type} (s : Slice T) (i : Nat) (lt : i < s.val.length) :
    core.slice.iter.IteratorIterMut.next (⟨s,i⟩ : IterMut T) = ok (some s.val[i],⟨s,i+1⟩,
      fun it x => match x with | none => it | some x => { it with slice := it.slice.setAtNat i x }) := by
  simp only [core.slice.iter.IteratorIterMut.next,dite_eq_left (show i < s.len.val from lt)]
  rfl

theorem set_front {T : Type} (s s' : Slice T) (i : Nat) (lt : i < s.val.length) (x : T) (l : List T) (is : s'.val = s.val.take (i+1) ++ l) :
    (s'.setAtNat i x).val = s.val.take i ++ x :: l := by
  have : (s'.setAtNat i x).val = s'.val.set i x := Slice.from_val _ _
  rw [this,is,List.set_append_left _ _ (by rw [List.length_take]; omega),List.take_add_one,List.getElem?_eq_getElem lt,Option.toList_some,
    List.set_append_right _ _ (by rw [List.length_take]; omega),List.length_take,Nat.min_eq_left (by omega),Nat.sub_self,List.set_cons_zero,
    List.append_assoc,List.singleton_append]

theorem addressable_loop_ran {data : Slice Part} {tls : Bool} (known : tls = data.val.any (·.tls)) (s : Slice Symbol) : ∀ (n i : Nat) (back : IterMut Symbol → IterMut Symbol) (ad ad' : alloc.vec.Vec Bool)
    (im : IterMut Symbol), i + n = s.val.length → parse.addressable_loop ⟨s,i⟩ back data ad tls = ok (ad',im) →
    ∃ s' : Slice Symbol, im = back ⟨s',s.val.length⟩ ∧ ∃ l, s'.val = s.val.take i ++ l ∧ List.Forall₂ (Marked256 data) (s.val.drop i) l := by
  intro n
  induction n with
  | zero =>
    intro i back ad ad' im left run
    have over : ¬ i < s.val.length := by omega
    have stop : parse.addressable_loop.body data tls ⟨s,i⟩ back ad = ok (.done (ad,back ⟨s,i⟩)) := by
      unfold parse.addressable_loop.body
      exact Straight.pass (mut_end s i over) _
    unfold parse.addressable_loop at run
    rw [loop.eq_def] at run
    have run := (Straight.pass stop _).symm.trans run
    cases ok_inj run
    refine ⟨s,by rw [show i = s.val.length by omega],[],by rw [List.append_nil,List.take_of_length_le (by omega)],?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]; exact .nil
  | succ n ih =>
    intro i back ad ad' im left run
    have lt : i < s.val.length := by omega
    have go_ (x : Symbol) (ad1 : alloc.vec.Vec Bool) (mark : Marked256 data s.val[i] x)
        (run : parse.addressable_loop ⟨s,i+1⟩ (fun im => back { im with slice := im.slice.setAtNat i x }) data ad1 tls = ok (ad',im)) :
        ∃ s' : Slice Symbol, im = back ⟨s',s.val.length⟩ ∧ ∃ l, s'.val = s.val.take i ++ l ∧ List.Forall₂ (Marked256 data) (s.val.drop i) l := by
      obtain ⟨s',is,l,sv,all_⟩ := ih (i+1) _ _ _ _ (by omega) run
      refine ⟨s'.setAtNat i x,is,x :: l,set_front s s' i lt x l sv,?_⟩
      rw [List.drop_eq_getElem_cons lt]
      exact .cons mark all_
    unfold parse.addressable_loop at run go_
    rw [loop.eq_def] at run
    obtain ⟨w,step,run⟩ := bound run
    have step : parse.addressable_loop.body data tls ⟨s,i⟩ back ad = ok w := step
    unfold parse.addressable_loop.body at step
    have step := (Straight.pass (mut_next s i lt) _).symm.trans step
    have step : (if s.val[i].kind = 1#u8 then _ else _) = ok w := step
    by_cases kind : s.val[i].kind = 1#u8
    swap
    · rw [ite_eq_right kind] at step
      cases ok_inj step; exact go_ _ _ (.inr ⟨rfl,fun h => kind h.1⟩) run
    rw [ite_eq_left kind] at step
    obtain ⟨b,e1,step⟩ := bound step
    by_cases u1 : b = true
    · rw [ite_eq_left u1] at step
      cases ok_inj ((undefined_bit _).symm.trans e1)
      cases ok_inj step; exact go_ _ _ (.inr ⟨rfl,fun h => absurd u1 (by rw [h.2.1]; decide)⟩) run
    rw [ite_eq_right u1] at step
    obtain ⟨b1,e2,step⟩ := bound step
    by_cases u2 : b1 = true
    · rw [ite_eq_left u2] at step
      cases ok_inj ((absolute_bit _).symm.trans e2)
      cases ok_inj step; exact go_ _ _ (.inr ⟨rfl,fun h => absurd u2 (by rw [h.2.2.1]; decide)⟩) run
    rw [ite_eq_right u2] at step
    obtain ⟨b2,e4,step⟩ := bound step
    by_cases u3 : b2 = true
    · rw [ite_eq_left u3] at step
      cases ok_inj ((common_ok _).symm.trans e4)
      cases ok_inj step; exact go_ _ _ (.inr ⟨rfl,fun h => h.2.2.2.1 (of_decide_eq_true u3)⟩) run
    rw [ite_eq_right u3] at step
    goes step
    obtain ⟨⟨_,put⟩,-,step⟩ := bound step
    have step : (if tls = true then _ else _) = ok w := step
    by_cases any_ : tls = true
    swap
    · rw [ite_eq_right any_] at step
      cases ok_inj step
      refine go_ _ _ (.inr ⟨rfl,fun h => any_ ?_⟩) run
      obtain ⟨-,-,-,-,c,at_,on⟩ := h
      rw [known]
      exact List.any_eq_true.mpr ⟨c,List.mem_of_getElem? at_,on⟩
    rw [ite_eq_left any_] at step
    goes step
    obtain ⟨c,e3,step⟩ := bound step
    have found : data.val[s.val[i].index.val]? = some c := by
      have : (UScalar.cast .Usize s.val[i].index).val = s.val[i].index.val := index_val _
      rw [← this]
      exact slice_got e3
    by_cases tls_ : c.tls = true
    swap
    · rw [ite_eq_right tls_] at step
      cases ok_inj step
      refine go_ _ _ (.inr ⟨rfl,fun h => tls_ ?_⟩) run
      obtain ⟨-,-,-,-,c',at_,on⟩ := h
      cases found.symm.trans at_
      exact on
    rw [ite_eq_left tls_] at step
    goes step
    cases ok_inj step
    refine go_ _ _ (.inl ⟨rfl,kind,?_,?_,?_,c,found,tls_⟩) run
    · cases ok_inj ((undefined_bit _).symm.trans e1)
      simpa using u1
    · cases ok_inj ((absolute_bit _).symm.trans e2)
      simpa using u2
    · cases ok_inj ((common_ok _).symm.trans e4)
      simpa using u3

theorem addressable_ran {data : Slice Part} {s s' : Slice Symbol} {ad : alloc.vec.Vec Bool} (run : parse.addressable s data = ok (ad,s')) :
    List.Forall₂ (Marked256 data) s.val s'.val := by
  unfold parse.addressable at run
  obtain ⟨_,-,run⟩ := bound run
  obtain ⟨b,none_,run⟩ := bound run
  by_cases e : b = true
  · rw [ite_eq_left e] at run
    cases ok_inj run
    have none_ : data.val = [] := by
      subst e
      simpa [core.slice.Slice.is_empty] using none_
    refine forall₂_self _ fun s _ => .inr ⟨rfl,fun h => ?_⟩
    obtain ⟨-,-,-,-,c,at_,-⟩ := h
    rw [none_] at at_
    cases at_
  rw [ite_eq_right e] at run
  goes run
  obtain ⟨⟨tls,_⟩,any_,run⟩ := bound run
  have known : tls = data.val.any (·.tls) := by
    obtain ⟨j,h⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorSliceIter Part)
      parse.addressable.closure.Insts.CoreOpsFunctionFnMutTupleShared4ChunkBool () (·.tls) (fun _ => rfl) (IteratorStream.slice data)
    exact (Prod.mk.inj (ok_inj (h.symm.trans any_))).1.symm
  goes run
  obtain ⟨⟨ad1,im⟩,ran,run⟩ := bound run
  cases ok_inj run
  obtain ⟨s1,is,l,sv,all_⟩ := addressable_loop_ran known s s.val.length 0 _ _ _ _ (Nat.zero_add _) ran
  subst is
  have : s1.val = l := by simpa using sv
  change List.Forall₂ (Marked256 data) s.val s1.val
  rw [this]
  exact all_

#print axioms tables_checked
#print axioms addressable_ran
end WasmParse
