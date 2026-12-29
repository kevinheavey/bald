import WasmParseSigned
import WasmParseSymbols
import WasmLinkParseRelocs
import Mathlib.Tactic.IntervalCases

/-! One relocation as Bald reads it. -/
open Aeneas Aeneas.Std Result bald_wasm_parse
open LinkBytes (raw)
open WasmLink (SymbolKind)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

abbrev Operand := bald_wasm_reloc_field.Operand
abbrev Record := bald_wasm_input_relocs.input_relocs.ValidatedOperand

/-! ## The table of relocation types -/

theorem known {k : Nat} {r : WasmLink.Rule} (h : WasmLink.rule k = some r) : k < 28 := by
  by_contra big
  unfold WasmLink.rule at h
  split at h <;> first | omega | simp at h

theorem literal {kind : Std.U8} {k : Nat} (h : kind.val = k) : kind = ⟨BitVec.ofNat 8 k⟩ := by
  subst h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr (BitVec.eq_of_toNat_eq (Nat.mod_eq_of_lt kind.bv.isLt).symm)

/-- Prove a fact about each relocation type by evaluating both tables. -/
macro "each_kind" kind:ident h:ident : tactic => `(tactic| (
  have small := known $h
  generalize same : ($kind : Std.U8).val = k at $h:ident small
  have number := literal same
  subst number
  clear same
  interval_cases k <;> (have row := Option.some.inj $h; subst row)))

theorem width_ok {kind : Std.U8} {r : WasmLink.Rule} (h : WasmLink.rule kind.val = some r) :
    ∃ w, bald_wasm_object.object.Reloc.width_for kind = ok w ∧ w.val = r.field.width := by
  each_kind kind h <;> exact ⟨_,(Straight.pass rfl _).trans rfl,rfl⟩

/-- What a relocation record holds and may name. -/
theorem operand_ok {kind : Std.U8} {r : WasmLink.Rule} (h : WasmLink.rule kind.val = some r) :
    ∃ o, bald_wasm_reloc_field.Operand.decode kind = ok (some o) ∧
      bald_wasm_reloc_field.Operand.addend o = ok (if r.adds then if r.field.wide then .Bits64 else .Bits32 else .Absent) ∧
      (r.accepts none = true ↔ o = .Type) ∧ (r.accepts none = true ↔ kind = 6#u8) ∧
      ∀ s, bald_wasm_reloc_field.Operand.accepts o (code s) = ok (r.accepts (some s)) := by
  each_kind kind h <;>
    exact ⟨_,rfl,rfl,⟨fun h => by first | rfl | exact absurd h (by decide),fun h => by first | rfl | cases h⟩,
      ⟨fun h => by first | rfl | exact absurd h (by decide),fun h => by first | rfl | exact absurd h (by decide)⟩,fun s => by cases s <;> rfl⟩

/-- Bald refuses every other type. -/
theorem operand_none {kind : Std.U8} (h : WasmLink.rule kind.val = none) : bald_wasm_reloc_field.Operand.decode kind = ok none := by
  have large : 28 ≤ kind.val := by
    by_contra small
    generalize kind.val = k at h small
    interval_cases k <;> simp [WasmLink.rule] at h
  have top : kind.val < 256 := kind.bv.isLt
  generalize same : kind.val = k at large top
  have number := literal same
  subst number
  clear same h
  interval_cases k <;> rfl

/-! ## The record -/

/-- The kinds of the symbols that a relocation can name. -/
def Kinds (symbols : Slice Symbol) (kinds : List SymbolKind) : Prop := List.Forall₂ (fun s k => s.kind = code k) symbols.val kinds

theorem Kinds.get {symbols kinds} (h : Kinds symbols kinds) (i : Nat) :
    (symbols.val[i]?).map (·.kind) = (kinds[i]?).map code := by
  rcases Nat.lt_or_ge i kinds.length with lt | ge
  · have lt' : i < symbols.val.length := h.length_eq ▸ lt
    rw [List.getElem?_eq_getElem lt,List.getElem?_eq_getElem lt']
    exact congrArg some ((List.forall₂_iff_get.mp h).2 i lt' lt)
  · rw [List.getElem?_eq_none ge,List.getElem?_eq_none (h.length_eq ▸ ge)]; rfl

/-- A record and a relocation of the Lean linker say the same. Its offset counts from the start of the section still. -/
structure Said (v : Record) (f : WasmLink.Fixup) : Prop where
  kind : v.kind.val = f.kind
  offset : v.offset.val = f.offset
  target : f.target = if v.kind = 6#u8 then .type v.index.val else .symbol v.index.val
  addend : v.addend.val = f.addend
  /-- An index has 32 bits. -/
  index : v.index.val < 2^32
  within : v.offset.val < 2^32
  known : (WasmLink.rule f.kind).isSome = true

theorem target_ok {symbols : Slice Symbol} {kinds : List SymbolKind} (same : Kinds symbols kinds) {types i : Std.Usize} {n : Nat} (is : i.val = n)
    {r : WasmLink.Rule} {o : Operand}
    (typed : r.accepts none = true ↔ o = .Type) (names : ∀ s, bald_wasm_reloc_field.Operand.accepts o (code s) = ok (r.accepts (some s))) :
    bald_wasm_input_relocs.input_relocs.check_target o i symbols types =
      ok (if (if r.accepts none then decide (n < types.val) else (kinds[n]?).any fun s => r.accepts (some s)) then .Ok () else .Err ()) := by
  subst is
  obtain ⟨b,eq,is⟩ : ∃ b, bald_wasm_reloc_field.Operand.Insts.CoreCmpPartialEqOperand.eq o .Type = ok b ∧ (b = true ↔ o = .Type) := by
    cases o <;> simp [bald_wasm_reloc_field.Operand.Insts.CoreCmpPartialEqOperand.eq,Discriminant.read_discriminant,
      bald_wasm_reloc_field.Operand.read_discriminant]
  unfold bald_wasm_input_relocs.input_relocs.check_target
  refine (Straight.pass eq _).trans ?_
  by_cases t : o = .Type
  · have a : r.accepts Option.none = true := typed.mpr t
    rw [is.mpr t]
    simp only [ite_true,a]
    refine (Straight.pass (not_ok _) _).trans ?_
    have test : decide (i < types) = decide (i.val < types.val) := rfl
    rw [test]
    by_cases lt : i.val < types.val
    · simp only [lt,decide_true,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
    · simp only [lt,decide_false,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
      exact quit rfl
  · have a : ¬ r.accepts Option.none = true := fun h => t (typed.mp h)
    rw [show b = false by cases b; rfl; exact absurd (is.mp rfl) t]
    simp only [Bool.false_eq_true,ite_false,a]
    have here := same.get i.val
    cases k : kinds[i.val]? with
    | none =>
      rw [k] at here
      have out : symbols.val[i.val]? = Option.none := by simpa using here
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Symbol) symbols i = ok Option.none := by
        have := List.getElem?_eq_none_iff.mp out
        simp [core.slice.Slice.get,core.slice.index.Usize.get,this]
      refine (Straight.pass get _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      exact (passed ()).trans rfl
    | some sk =>
      rw [k] at here
      obtain ⟨x,at_,kind_⟩ := Option.map_eq_some_iff.mp here
      have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Symbol) symbols i = ok (Option.some x) := by
        obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp at_
        simp [core.slice.Slice.get,core.slice.index.Usize.get,lt]
      refine (Straight.pass get _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      refine (Straight.pass rfl _).trans ?_
      dsimp only
      rw [kind_,names sk]
      refine (Straight.pass rfl _).trans ((Straight.pass (not_ok _) _).trans ?_)
      simp only [Option.any_some]
      by_cases yes : r.accepts (Option.some sk) = true
      · simp only [yes,Bool.not_true,Bool.false_eq_true,ite_false,ite_true]
      · simp only [yes,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
        exact quit rfl

theorem addend_reads {o : Operand} {r : WasmLink.Rule}
    (adds : bald_wasm_reloc_field.Operand.addend o = ok (if r.adds then if r.field.wide then .Bits64 else .Bits32 else .Absent)) (s : Reader) :
    Reads s (WasmLink.Parse.addend r) SameI64
      (bald_wasm_input_relocs.input_relocs.read_addend s o) := by
  unfold bald_wasm_input_relocs.input_relocs.read_addend WasmLink.Parse.addend
  refine Does.as ?_ (Straight.pass adds _)
  cases r.adds with
  | false => exact Does.pure ⟨_,rfl,rfl⟩
  | true =>
    simp only [ite_true,WasmLink.Field.bits]
    cases r.field.wide with
    | true => exact i64_reads s
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      refine Does.map (i32_reads s) ?_ ?_
      · rintro _ r' w _ ⟨v,rfl,vw⟩
        exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl),_,rfl,by rw [SameI64,← vw]; simp⟩
      · rintro _ ⟨e,s,rfl⟩
        exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,_,rfl⟩

theorem reloc_reads {symbols : Slice Symbol} {kinds : List SymbolKind} (same : Kinds symbols kinds) (types : Std.Usize) (s : Reader) :
    Reads s (WasmLink.Parse.reloc kinds types.val) Said (bald_wasm_input_relocs.input_relocs.ValidatedOperand.read s symbols types) := by
  unfold bald_wasm_input_relocs.input_relocs.ValidatedOperand.read WasmLink.Parse.reloc
  takes (byte_reads s) with kind s1 k same1 is
  subst is
  rw [byte_val]
  cases row : WasmLink.rule kind.val with
  | none =>
    have stop := operand_none row
    refine Does.fail ⟨_,(Straight.pass stop _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans
      ((Straight.pass (passed ()) _).trans rfl))),_,_,rfl⟩
  | some r =>
    obtain ⟨o,decode,adds,isType,isSix,names⟩ := operand_ok row
    refine Does.as ?_ (Straight.pass decode _)
    refine Does.as ?_ (Straight.pass rfl _)
    refine Does.as ?_ (Straight.pass rfl _)
    dsimp only
    takes (u32_reads s1) with offset s2 n2 same2 is2
    refine Does.as ?_ (Straight.pass rfl _)
    takes (u32_reads s2) with index s3 n3 same3 is3
    simp only [Same] at is2 is3
    subst is2 is3
    refine Does.as ?_ (Straight.pass rfl _)
    have at2 := index_val offset
    have at3 := index_val index
    takes (addend_reads adds s3) with addend s4 n4 same4 is4
    simp only [SameI64] at is4
    subst is4
    refine Does.as ?_ (Straight.pass (target_ok same (types := types) at3 isType names) _)
    generalize test_ : (if r.accepts none then decide (index.val < types.val) else (kinds[index.val]?).any fun s => r.accepts (some s)) = test
    refine Does.check (fun yes => ?_) (fun no => ?_)
    · subst yes
      refine (Does.pure ⟨⟨kind,UScalar.cast .Usize offset,UScalar.cast .Usize index,addend⟩,rfl,?_⟩).as (Straight.pass rfl _)
      refine ⟨rfl,at2,?_,rfl,by rw [at3]; exact index.hBounds,by rw [at2]; exact offset.hBounds,by rw [row]; rfl⟩
      dsimp only
      rw [at3]
      by_cases six : kind = 6#u8
      · rw [ite_eq_left six,ite_eq_left (isSix.mpr six)]
      · rw [ite_eq_right six,ite_eq_right (fun h => six (isSix.mp h))]
    · subst no
      exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed ()) _).trans rfl),_,_,rfl⟩

#print axioms reloc_reads
end WasmParse
