import Dynamic
import LoopRounds
import Straight

/-! A shared library's `.gnu.hash` table finds the definition of a name that a scan of its whole symbol table would choose:
the first strong one with a default version, or else the first weak one. The table only skips symbols. -/
open Aeneas Aeneas.Std Result
open bald_dynamic bald_dynamic.bald_dso_gnu_hash
open bald_dynamic.bald_elf_abi (Sym)
open core.iter.traits.iterator (Iterator)
namespace HashedNames
variable {σ : Type} [Foreign σ] [Calls σ]

/-! # One bucket's chain -/

/-- The hash words from symbol `i` on, up to the first odd one, which ends the chain. -/
def chain : Nat → List Std.U32 → List (Nat × Std.U32)
  | _, [] => []
  | i, v :: vs => (i,v) :: if v &&& 1#u32 = 0#u32 then chain (i+1) vs else []

/-- The symbols of a chain that can have this hash. The low bit does not count, since it marks the end. -/
def matching (hash : Std.U32) (c : List (Nat × Std.U32)) : List Nat :=
  (c.filter fun p => p.2 ||| 1#u32 = hash ||| 1#u32).map (·.1)

theorem get_index {α : Type} (s : Slice α) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) s i = ok s.val[i.val]? := by
  simp [core.slice.Slice.get]

private theorem candidates_none (s : Slice Std.U32) (b : Std.Usize) (hash : Std.U32) :
    Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next ⟨s,b,none,hash⟩ = ok (none,⟨s,b,none,hash⟩) := by
  unfold Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop
  rw [LoopRounds.last (y := (none,none)) rfl]
  simp

set_option linter.unusedSimpArgs false in
private theorem candidates_some (s : Slice Std.U32) (b i : Std.Usize) (hash v : Std.U32) (at_ : b.val ≤ i.val)
    (here : s.val[i.val - b.val]? = some v) (room : i.val + 1 ≤ Std.Usize.max) :
    ∃ n : Std.Usize, n.val = i.val + 1 ∧
      Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop.body s b hash (some i) =
        ok (if v ||| 1#u32 = hash ||| 1#u32 then .done (some i,if v &&& 1#u32 = 0#u32 then some n else none)
          else .cont (if v &&& 1#u32 = 0#u32 then some n else none)) := by
  obtain ⟨d,sub1,sub2,isD⟩ := Straight.minusSize i b at_
  obtain ⟨n,add1,add2,isN⟩ := Straight.plusSize i 1#usize room
  refine ⟨n,isN,?_⟩
  unfold Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop.body
  simp only [sub1,sub2,lift,bind_ok,get_index,isD,here,core.option.Try.branch,add1,add2,core.bool.Bool.then_some,decide_eq_true_eq]
  split <;> rfl

set_option linter.unusedSimpArgs false in
/-- The candidates for a hash are the chain's symbols whose words fit it, in order. -/
theorem chain_exact (s : Slice Std.U32) (b : Std.Usize) (hash : Std.U32) (room : b.val + s.val.length ≤ Std.Usize.max)
    (vs : List Std.U32) (i : Std.Usize) (at_ : b.val ≤ i.val) (rest : s.val.drop (i.val - b.val) = vs) :
    ∃ xs, Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.Yields ⟨s,b,some i,hash⟩ xs ∧
      xs.map UScalar.val = matching hash (chain i.val vs) := by
  induction vs generalizing i with
  | nil =>
    have past : s.val[i.val - b.val]? = none := by
      rw [List.getElem?_eq_none_iff]; exact List.drop_eq_nil_iff.mp rest
    obtain ⟨d,sub1,sub2,isD⟩ := Straight.minusSize i b at_
    refine ⟨[],.nil (t := ⟨s,b,some i,hash⟩) ?_,rfl⟩
    show Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next _ = _
    unfold Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop
    rw [LoopRounds.last (y := (none,some i)) (by
      unfold Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop.body
      simp only [sub1,sub2,lift,bind_ok,get_index,isD,past,core.option.Try.branch,
        core.option.FromResidual.from_residual])]
    simp
  | cons v vs ih =>
    have here : s.val[i.val - b.val]? = some v := by
      have := congrArg (·[0]?) rest
      simpa using this
    have inside : i.val - b.val < s.val.length := (List.getElem?_eq_some_iff.mp here).1
    obtain ⟨n,isN,body⟩ := candidates_some s b i hash v at_ here (by omega)
    have after : ∃ xs, Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.Yields
        ⟨s,b,if v &&& 1#u32 = 0#u32 then some n else none,hash⟩ xs ∧
        xs.map UScalar.val = matching hash (if v &&& 1#u32 = 0#u32 then chain (i.val+1) vs else []) := by
      by_cases more : v &&& 1#u32 = 0#u32
      · rw [ite_eq_left more,ite_eq_left more,← isN]
        refine ih n (by omega) ?_
        rw [isN,show i.val + 1 - b.val = i.val - b.val + 1 by omega,← List.drop_drop,rest]
        rfl
      · rw [ite_eq_right more,ite_eq_right more]
        exact ⟨[],.nil (candidates_none s b hash),rfl⟩
    obtain ⟨xs,yields,are⟩ := after
    by_cases fits : v ||| 1#u32 = hash ||| 1#u32
    · refine ⟨i :: xs,.cons (t := ⟨s,b,if v &&& 1#u32 = 0#u32 then some n else none,hash⟩) ?_ yields,
        by simp [chain,matching,fits] at are ⊢; exact are⟩
      show Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next _ = _
      unfold Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop
      rw [LoopRounds.last (y := (some i,if v &&& 1#u32 = 0#u32 then some n else none)) (by rw [body,ite_eq_left fits])]
      simp
    · refine ⟨xs,yields.same ?_,by simp [chain,matching,fits] at are ⊢; exact are⟩
      show Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next _ = Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next _
      unfold Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.next_loop
      rw [LoopRounds.more (y := if v &&& 1#u32 = 0#u32 then some n else none) (by rw [body,ite_eq_right fits])]

/-! # Names -/

/-- A definition that other files can see. -/
def Eligible (l : Lookup) (i : Nat) (s : Sym) : Prop :=
  l.first_global.val ≤ i ∧ ¬ (l.sparc = true ∧ s.st_info &&& 15#u8 = 13#u8) ∧ s.st_info.val / 16 ≠ 0 ∧
    s.st_other &&& 3#u8 ≠ 1#u8 ∧ s.st_other &&& 3#u8 ≠ 2#u8 ∧ s.st_shndx ≠ 0#u16

/-- The version entry of a symbol, 0 without one. -/
def version (l : Lookup) (i : Nat) : Std.U16 := (l.versym.bind (·.val[i]?)).getD 0#u16

open Classical in
/-- The version entry of symbol `i` if it is a visible definition of `name`, whose string ends there. -/
noncomputable def entry (l : Lookup) (text : List Std.U8) (i : Nat) : Option Std.U16 :=
  match l.syms.val[i]? with
  | none => none
  | some s => if text ≠ [] ∧ (l.strtab.val.drop s.st_name.val).take (text.length+1) = text ++ [0#u8] ∧ Eligible l i s
      then some (version l i) else none

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem binding_exact (s : Sym) : ∃ b, s.binding = ok b ∧ b.val = s.st_info.val / 16 := by
  refine ⟨⟨s.st_info.bv >>> 4⟩,?_,?_⟩
  · unfold bald_elf_abi.Sym.binding
    first
      | exact Straight.shr _ _ (by decide)
      | rfl
  · show (s.st_info.bv >>> 4).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    rfl

private theorem eligible_exact (l : Lookup) (i : Std.Usize) (s : Sym) :
    l.eligible i s = ok (open Classical in decide (Eligible l i.val s)) := by
  obtain ⟨b,run,isB⟩ := binding_exact s
  have zero : b = bald_elf_types.STB_LOCAL ↔ s.st_info.val / 16 = 0 := by
    rw [← isB,bald_elf_types.STB_LOCAL]
    exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  unfold Lookup.eligible
  simp only [run,bald_elf_abi.Sym.sym_type,bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,lift,bind_ok]
  have low (k : Std.U8) : (match k with
      | 1#uscalar => ok true
      | 2#uscalar => ok true
      | _ => ok false : Result Bool) = ok (decide (k = 1#u8 ∨ k = 2#u8)) := by
    split
    · rfl
    · rfl
    · rename_i a b; simp [show k ≠ 1#u8 from a,show k ≠ 2#u8 from b]
  have rest : (if b != bald_elf_types.STB_LOCAL then do
        let c ← (match s.st_other &&& 3#u8 with
          | 1#uscalar => ok true
          | 2#uscalar => ok true
          | _ => ok false : Result Bool)
        if c then ok false else ok (decide ¬ decide (s.st_shndx = 0#u16) = true)
      else ok false) = ok (decide (s.st_info.val / 16 ≠ 0 ∧ s.st_other &&& 3#u8 ≠ 1#u8 ∧ s.st_other &&& 3#u8 ≠ 2#u8 ∧ s.st_shndx ≠ 0#u16)) := by
    by_cases e : s.st_info.val / 16 = 0
    · simp [zero.mpr e,e]
    · rw [ite_eq_left (by simpa using fun h => e (zero.mp h))]
      refine (Straight.pass (low _) _).trans ?_
      by_cases f : s.st_other &&& 3#u8 = 1#u8
      · simp [f]
      · by_cases g : s.st_other &&& 3#u8 = 2#u8
        · simp [g]
        · simp [e,f,g]
  by_cases a : l.first_global.val ≤ i.val
  case neg => simp [a,Eligible]
  rw [ite_eq_left (show i ≥ l.first_global from a)]
  by_cases c : l.sparc = true
  case neg => rw [ite_eq_right c]; exact rest.trans (by simp [Eligible,a,c])
  rw [ite_eq_left c]
  by_cases d : s.st_info &&& 15#u8 = 13#u8
  · simp [d,c,Eligible]
  · rw [ite_eq_right d]; exact rest.trans (by simp [Eligible,a,d])

theorem versym_exact (l : Lookup) (i : Std.Usize) : Lookup.impl.versym l i = ok (version l i.val) := by
  unfold Lookup.impl.versym version
  cases l.versym with
  | none => simp [core.option.Option.and_then,core.option.Option.unwrap_or]
  | some v =>
    simp only [core.option.Option.and_then,Lookup.versym.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU16OptionU16.call_once,
      get_index,bind_ok,core.option.Option.copied,Option.bind_some]
    cases v.val[i.val]? <;> simp [core.option.Option.unwrap_or]

theorem u8_ne (x y : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) x y = ok (decide (x.val ≠ y.val)) := by
  have same : (x.val.map UScalar.val = y.val.map UScalar.val) ↔ x.val = y.val :=
    (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff
  simp only [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,core.slice.cmp.PartialEqSlice.eq_u8]
  by_cases h : x.val = y.val <;> simp [h,same]

private theorem end_ne (x : Option Std.U8) :
    core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption (core.cmp.PartialEqShared core.cmp.PartialEqU8)) x (some 0#u8) =
      ok (decide (x ≠ some 0#u8)) := by
  cases x with
  | none => simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq]
  | some b =>
    by_cases h : b = 0#u8 <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.option.PartialEqOption.eq,h]

private theorem read_exact (tab text : List Std.U8) (at_ : Nat) : (tab.drop at_).take (text.length+1) = text ++ [0#u8] ↔
    at_ + text.length ≤ tab.length ∧ (tab.drop at_).take text.length = text ∧ tab[at_ + text.length]? = some 0#u8 := by
  constructor
  · intro h
    have len := congrArg List.length h
    simp only [List.length_take,List.length_drop,List.length_append,List.length_singleton] at len
    have first := congrArg (List.take text.length) h
    rw [List.take_take,Nat.min_eq_left (Nat.le_succ _),List.take_left'  rfl] at first
    have last := congrArg (·[text.length]?) h
    simp only [List.getElem?_take,List.getElem?_drop,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at last
    exact ⟨by omega,first,by simpa using last⟩
  · rintro ⟨_,first,last⟩
    rw [List.take_add_one,first,List.getElem?_drop,last]; rfl

/-- A name is compared in place: the symbol's string is the name, followed by its NUL. -/
theorem named_exact (l : Lookup) (i : Std.Usize) (text : Slice Std.U8) : l.named i text = ok (entry l text.val i.val) := by
  classical
  unfold Lookup.named entry
  rw [get_index]
  cases l.syms.val[i.val]? with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some s =>
    have wide : (UScalar.cast .Usize s.st_name : Std.Usize).val = s.st_name.val := by simp
    simp only [bind_ok,core.option.Try.branch,lift]
    have top := Std.Usize.checked_add_bv_spec (UScalar.cast .Usize s.st_name) (Slice.len text)
    cases r : Std.Usize.checked_add (UScalar.cast .Usize s.st_name) (Slice.len text) with
    | none =>
      rw [r] at top
      have far : ¬ s.st_name.val + text.val.length ≤ l.strtab.val.length := by
        have := l.strtab.property
        simp at top; scalar_tac
      simp [read_exact,far,core.option.FromResidual.from_residual]
    | some e =>
      rw [r] at top
      have isE : e.val = s.st_name.val + text.val.length := by have := top.2.1; simpa using this
      by_cases blank : text.val = []
      · simp [core.slice.Slice.is_empty,blank]
      have full : core.slice.Slice.is_empty text = ok false := by simp [core.slice.Slice.is_empty,blank]
      simp only [bind_ok,full,Bool.false_eq_true,ite_false]
      by_cases near : s.st_name.val + text.val.length ≤ l.strtab.val.length
      case neg =>
        have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l.strtab
            {start := UScalar.cast .Usize s.st_name, «end» := e} = ok none := by
          have : ¬ (UScalar.cast .Usize s.st_name ≤ e ∧ e.val ≤ l.strtab.length) := fun h => near (by rw [← isE]; exact h.2)
          simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,this,ite_false]
        simp only [get,bind_ok,core.option.FromResidual.from_residual]
        simp [read_exact,near]
      have get : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) l.strtab
          {start := UScalar.cast .Usize s.st_name, «end» := e} =
          ok (some (.from (l.strtab.val.slice (UScalar.cast .Usize s.st_name : Std.Usize).val e.val) (by scalar_tac))) := by
        have : UScalar.cast .Usize s.st_name ≤ e ∧ e.val ≤ l.strtab.length :=
          ⟨by change (UScalar.cast .Usize s.st_name : Std.Usize).val ≤ e.val; rw [wide]; omega,by rw [isE]; exact near⟩
        simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get,this,and_self,ite_true]
      have cut : (Slice.from (l.strtab.val.slice (UScalar.cast .Usize s.st_name : Std.Usize).val e.val) (by scalar_tac) : Slice Std.U8).val =
          (l.strtab.val.drop s.st_name.val).take text.val.length := by
        simp only [Slice.from_val,List.slice,wide,isE]; rw [Nat.add_sub_cancel_left]
      simp only [get,bind_ok,u8_ne,cut]
      by_cases same : (l.strtab.val.drop s.st_name.val).take text.val.length = text.val
      case neg => simp [read_exact,same]
      simp only [same,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,get_index,bind_ok,isE]
      refine (Straight.pass (end_ne _) _).trans ?_
      by_cases stop : l.strtab.val[s.st_name.val + text.val.length]? = some 0#u8
      case neg => simp [read_exact,stop]
      simp only [stop,ne_eq,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false,eligible_exact,bind_ok]
      by_cases visible : Eligible l i.val s
      · simp [core.bool.Bool.then,Lookup.named.closure.Insts.CoreOpsFunctionFnOnceTupleU16.call_once,versym_exact,read_exact,visible,blank,near,same,stop]
      · simp [core.bool.Bool.then,visible]

/-! # The choice between definitions -/

/-- Whether symbol `i` defines `name` with a default version, which is one that is not hidden. -/
noncomputable def default (l : Lookup) (text : List Std.U8) (i : Nat) : Bool :=
  (entry l text i).any fun raw => raw &&& 32768#u16 = 0#u16

/-- Whether symbol `i` is not weak. -/
def strong (l : Lookup) (i : Nat) : Bool := (l.syms.val[i]?).any fun s => s.st_info.val / 16 ≠ 2

/-- The first strong default definition among these symbols, or else the first weak one. -/
noncomputable def choice (l : Lookup) (text : List Std.U8) (xs : List Nat) : Option Nat :=
  ((xs.filter (default l text)).find? (strong l)).or (xs.filter (default l text)).head?

private theorem default_exact (l : Lookup) (text : Slice Std.U8) (i : Std.Usize) {I : Type} (it : Iterator I Std.Usize) :
    core.option.Option.is_some_and (Lookup.default_definition.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool it)
      (entry l text.val i.val) () = ok (default l text.val i.val) := by
  unfold default
  cases entry l text.val i.val <;>
    simp [core.option.Option.is_some_and,lift,bald_elf_types.VERSYM_HIDDEN,
      Lookup.default_definition.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool.call_once]

theorem choice_exact {I : Type} (it : Iterator I Std.Usize) (i : I) (xs : List Std.Usize) (yields : it.Yields i xs)
    (l : Lookup) (text : Slice Std.U8) :
    ∃ r, l.default_definition it i text = ok r ∧ r.map UScalar.val = choice l text.val (xs.map UScalar.val) := by
  unfold Lookup.default_definition Lookup.default_definition_loop
  suffices walk : ∀ weak : Option Std.Usize, ∃ r,
      loop (fun (iter,weak) => Lookup.default_definition_loop.body it l l.versym l.first_global l.sparc l.hash text iter weak) (i,weak) = ok r ∧
        r.map UScalar.val = (((xs.map UScalar.val).filter (default l text.val)).find? (strong l)).or
          ((weak.map UScalar.val).or ((xs.map UScalar.val).filter (default l text.val)).head?) by
    simpa [choice] using walk none
  induction yields with
  | nil stop =>
    intro weak
    exact ⟨weak,LoopRounds.last (by simp [Lookup.default_definition_loop.body,stop]),by simp⟩
  | cons step rest ih =>
    rename_i s t x xs
    intro weak
    have body : Lookup.default_definition_loop.body it l l.versym l.first_global l.sparc l.hash text s weak =
        ok (if default l text.val x.val then if strong l x.val then .done (some x) else .cont (t,weak.or (some x))
          else .cont (t,weak)) := by
      unfold Lookup.default_definition_loop.body
      rw [step]
      simp only [bind_ok]
      refine (Straight.pass (named_exact l x text) _).trans ?_
      refine (Straight.pass (default_exact l text x it) _).trans ?_
      by_cases d : default l text.val x.val
      · rw [ite_eq_left d,ite_eq_left d]
        obtain ⟨y,here⟩ : ∃ y, l.syms.val[x.val]? = some y := by
          unfold default entry at d
          cases h : l.syms.val[x.val]? with
          | none => simp [h] at d
          | some y => exact ⟨y,rfl⟩
        obtain ⟨inside,is⟩ := List.getElem?_eq_some_iff.mp here
        obtain ⟨z,read,isZ⟩ := Straight.result (Slice.index_usize_spec l.syms x inside)
        have isZ : z = y := isZ.trans is
        obtain ⟨b,run,isB⟩ := binding_exact y
        have two : b = bald_elf_types.STB_WEAK ↔ y.st_info.val / 16 = 2 := by
          rw [← isB,bald_elf_types.STB_WEAK]
          exact ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
        rw [read,isZ]
        simp only [bind_ok,run]
        have str : strong l x.val = decide (y.st_info.val / 16 ≠ 2) := by simp [strong,here]
        rw [str]
        by_cases w : y.st_info.val / 16 = 2
        · cases weak <;> simp [two.mpr w,w]
        · simp [w,show ¬ b = bald_elf_types.STB_WEAK from fun h => w (two.mp h)]
      · rw [ite_eq_right d,ite_eq_right d]
    by_cases d : default l text.val x.val
    · by_cases w : strong l x.val
      · exact ⟨some x,LoopRounds.last (body.trans (by rw [ite_eq_left d,ite_eq_left w])),by simp [d,w]⟩
      · obtain ⟨r,run,is⟩ := ih (weak.or (some x))
        refine ⟨r,(LoopRounds.more (body.trans (by rw [ite_eq_left d,ite_eq_right w]))).trans run,?_⟩
        rw [is]
        cases weak <;> simp [d,w]
    · obtain ⟨r,run,is⟩ := ih weak
      refine ⟨r,(LoopRounds.more (body.trans (by rw [ite_eq_right d]))).trans run,?_⟩
      rw [is]; simp [d]

/-! # The table -/

/-- What the reader of a table checks before it is used. -/
structure Table (g : GnuHash) : Prop where
  shift : g.shift.val < 32
  buckets : 0 < g.buckets.val.length ∧ g.buckets.val.length < 2^32
  bloom : match g.bloom with
    | .Wide b => b.val ≠ []
    | .Narrow b => b.val ≠ []
  chains : g.symoffset.val + g.chains.val.length ≤ Std.Usize.max

/-- Whether a filter of `n`-bit words has both bits of a hash. -/
def bits {n : Nat} (words : List (BitVec n)) (shift h : Nat) : Bool :=
  let word := words.getD (h / n % words.length) 0#n
  word.getLsbD (h % n) && word.getLsbD (h / 2^shift % n)

def admits (g : GnuHash) (h : Std.U32) : Bool :=
  match g.bloom with
  | .Wide b => bits (n := 64) (b.val.map (·.bv)) g.shift.val h.val
  | .Narrow b => bits (n := 32) (b.val.map (·.bv)) g.shift.val h.val

private theorem both {n : Nat} (w : BitVec n) (a b : Nat) (ha : a < n) (hb : b < n) :
    w &&& (1#n <<< a ||| 1#n <<< b) = 1#n <<< a ||| 1#n <<< b ↔ (w.getLsbD a && w.getLsbD b) = true := by
  have one (k i : Nat) (hi : i < n) : (1#n <<< k).getLsbD i = decide (i = k) := by
    rw [show 1#n <<< k = BitVec.twoPow n k by simp [BitVec.twoPow],BitVec.getLsbD_twoPow]
    simp only [eq_comm (a := k)]
    by_cases h : i = k <;> simp [h]
    omega
  constructor
  · intro h
    have at_ (k : Nat) (hk : k < n) (own : k = a ∨ k = b) : w.getLsbD k = true := by
      have := congrArg (·.getLsbD k) h
      simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,one _ _ hk] at this
      rcases own with rfl | rfl <;> simpa using this
    simp [at_ a ha (.inl rfl),at_ b hb (.inr rfl)]
  · intro h
    simp only [Bool.and_eq_true] at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,one _ _ hi]
    by_cases x : i = a <;> by_cases y : i = b <;> simp_all

private theorem shl64 (x : Std.U64) (s : Std.U32) (h : s.val < 64) : Std.U64.wrapping_shl x s = ⟨x.bv <<< s.val⟩ := Straight.shlU64By x s h

private theorem shl32 (x : Std.U32) (s : Std.U32) (h : s.val < 32) : Std.U32.wrapping_shl x s = ⟨x.bv <<< s.val⟩ :=
  (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg x.bv.shiftLeft (Nat.mod_eq_of_lt h))

set_option linter.unusedSimpArgs false in
/-- The mask on a power-of-two table and the remainder on other
tables select the same word as the specification. -/
theorem word_index_exact (q : Std.U32) (n : Std.Usize) (pos : 0 < n.val) :
    ∃ k, GnuHash.may_have.word_index q n = ok k ∧ k.val = q.val % n.val := by
  unfold GnuHash.may_have.word_index
  by_cases power : n.val.isPowerOfTwo
  · obtain ⟨m,sub1,sub2,isM⟩ := Straight.minusSize n 1#usize pos
    refine ⟨UScalar.cast .Usize q &&& m,?_,?_⟩
    · simp [core.num.Usize.is_power_of_two,UScalar.is_power_of_two,power,lift,sub1,sub2]
    · obtain ⟨k,isN⟩ := power
      have cast : (UScalar.cast .Usize q : Std.Usize).val = q.val := by simp
      have isM : m.val = n.val - 1 := isM
      rw [UScalar.val_and,cast,isM,isN,Nat.and_two_pow_sub_one_eq_mod]
  · obtain ⟨k,rem,isK⟩ := Straight.result (Std.Usize.rem_spec (UScalar.cast .Usize q) (y := n) (by omega))
    exact ⟨k,by simp [core.num.Usize.is_power_of_two,UScalar.is_power_of_two,power,lift,rem],by simpa using isK⟩

set_option linter.unusedSimpArgs false in
/-- The filter lets a hash through if its word has both bits. -/
theorem admits_exact (g : GnuHash) (t : Table g) (h : Std.U32) : g.may_have h = ok (admits g h) := by
  let v : Std.U32 := ⟨h.bv >>> g.shift.val⟩
  have shr1 : h >>> g.shift = ok v := Straight.shrBy h g.shift t.shift
  have shr2 : Std.U32.wrapping_shr h g.shift = v := Straight.shrU32By h g.shift t.shift
  have isV : v.val = h.val / 2^g.shift.val := by
    show (h.bv >>> g.shift.val).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
  replace t := t.bloom
  unfold GnuHash.may_have admits
  cases e : g.bloom with
  | Wide b =>
    rw [e] at t
    obtain ⟨q,div,isQ⟩ := Straight.result (Std.U32.div_spec h (y := 64#u32) (by decide))
    obtain ⟨r,rem,isR⟩ := Straight.result (Std.U32.rem_spec h (y := 64#u32) (by decide))
    obtain ⟨u,rem2,isU⟩ := Straight.result (Std.U32.rem_spec v (y := 64#u32) (by decide))
    have isR : r.val = h.val % 64 := isR
    have isU : u.val = v.val % 64 := isU
    have some_ : 0 < b.val.length := List.length_pos_iff.mpr t
    obtain ⟨k,rem3,isK⟩ := word_index_exact q (Slice.len b) (by simpa using some_)
    have isK : k.val = h.val / 64 % b.val.length := by rw [isK]; simp [isQ]
    have inside : k.val < b.val.length := by rw [isK]; exact Nat.mod_lt _ some_
    obtain ⟨w,read,isW⟩ := Straight.result (Slice.index_usize_spec b k inside)
    have ltR : r.val < 64 := by rw [isR]; exact Nat.mod_lt _ (by decide)
    have ltU : u.val < 64 := by rw [isU]; exact Nat.mod_lt _ (by decide)
    simp only [div,rem,rem2,rem3,read,shr1,shr2,lift,bind_ok,Straight.shlBy 1#u64 r ltR,Straight.shlBy 1#u64 u ltU,
      shl64 1#u64 r ltR,shl64 1#u64 u ltU]
    have word : (b.val.map (·.bv)).getD (h.val / 64 % (b.val.map (·.bv)).length) 0#64 = w.bv := by
      rw [List.length_map,← isK,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem inside,isW]; rfl
    have whole := both w.bv r.val u.val ltR ltU
    refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_iff,bits,word,← isV,← isR,← isU]
    exact (UScalar.eq_equiv_bv_eq _ _).trans whole
  | Narrow b =>
    rw [e] at t
    obtain ⟨q,div,isQ⟩ := Straight.result (Std.U32.div_spec h (y := 32#u32) (by decide))
    obtain ⟨r,rem,isR⟩ := Straight.result (Std.U32.rem_spec h (y := 32#u32) (by decide))
    obtain ⟨u,rem2,isU⟩ := Straight.result (Std.U32.rem_spec v (y := 32#u32) (by decide))
    have isR : r.val = h.val % 32 := isR
    have isU : u.val = v.val % 32 := isU
    have some_ : 0 < b.val.length := List.length_pos_iff.mpr t
    obtain ⟨k,rem3,isK⟩ := word_index_exact q (Slice.len b) (by simpa using some_)
    have isK : k.val = h.val / 32 % b.val.length := by rw [isK]; simp [isQ]
    have inside : k.val < b.val.length := by rw [isK]; exact Nat.mod_lt _ some_
    obtain ⟨w,read,isW⟩ := Straight.result (Slice.index_usize_spec b k inside)
    have ltR : r.val < 32 := by rw [isR]; exact Nat.mod_lt _ (by decide)
    have ltU : u.val < 32 := by rw [isU]; exact Nat.mod_lt _ (by decide)
    simp only [div,rem,rem2,rem3,read,shr1,shr2,lift,bind_ok,Straight.shlBy 1#u32 r ltR,Straight.shlBy 1#u32 u ltU,
      shl32 1#u32 r ltR,shl32 1#u32 u ltU]
    have word : (b.val.map (·.bv)).getD (h.val / 32 % (b.val.map (·.bv)).length) 0#32 = w.bv := by
      rw [List.length_map,← isK,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem inside,isW]; rfl
    have whole := both w.bv r.val u.val ltR ltU
    refine congrArg ok (Bool.eq_iff_iff.mpr ?_)
    rw [decide_eq_true_iff,bits,word,← isV,← isR,← isU]
    exact (UScalar.eq_equiv_bv_eq _ _).trans whole

/-- The symbols that the table offers for a hash. -/
def found (g : GnuHash) (h : Std.U32) : List Nat :=
  let start := (g.buckets.val.getD (h.val % g.buckets.val.length) 0#u32).val
  if admits g h = true ∧ g.symoffset.val ≤ start ∧ start ≠ 0 then matching h (chain start (g.chains.val.drop (start - g.symoffset.val)))
  else []

/-- Looking through the bucket only on a Bloom hit gives exactly the
symbols in `found`, even when the table includes an empty bucket. -/
theorem found_exact (g : GnuHash) (t : Table g) (h : Std.U32) :
    ∃ c xs, g.bucket h = ok c ∧ Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.Yields c xs ∧
      (if admits g h then xs.map UScalar.val else []) = found g h := by
  have few := t.buckets
  have count : (UScalar.cast .U32 (Slice.len g.buckets)).val = g.buckets.val.length := by simp; exact few.2
  obtain ⟨r,rem,isR⟩ := Straight.result (Std.U32.rem_spec h (y := UScalar.cast .U32 (Slice.len g.buckets)) (by rw [count]; omega))
  rw [count] at isR
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := by simp
  have inside : r.val < g.buckets.val.length := by rw [isR]; exact Nat.mod_lt _ few.1
  obtain ⟨start,read,isStart⟩ := Straight.result (Slice.index_usize_spec g.buckets (UScalar.cast .Usize r) (by rw [wide]; exact inside))
  have isStart : g.buckets.val.getD (h.val % g.buckets.val.length) 0#u32 = start := by
    rw [← isR,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside,isStart]; simp
  have stop : ∃ c xs, (ok ⟨g.chains,UScalar.cast .Usize g.symoffset,none,h⟩ : Result Candidates) = ok c ∧
      Candidates.Insts.CoreIterTraitsIteratorIteratorUsize.Yields c xs ∧ (if admits g h then xs.map UScalar.val else []) = [] :=
    ⟨_,[],rfl,.nil (candidates_none _ _ h),by simp⟩
  unfold GnuHash.bucket found
  simp only [isStart,lift,bind_ok,rem,read]
  by_cases low : g.symoffset.val ≤ start.val
  · by_cases zero : start = 0#u32
    · simpa [zero,core.bool.Bool.then_some] using stop
    · have nonzero : start.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      obtain ⟨xs,yields,are⟩ := chain_exact g.chains (UScalar.cast .Usize g.symoffset) h (by rw [wide]; exact t.chains) _
        (UScalar.cast .Usize start) (by rw [wide,wide]; exact low) rfl
      rw [wide,wide] at are
      refine ⟨_,xs,?_,yields,by simp [are,low,nonzero]⟩
      rw [ite_eq_left (show UScalar.cast .Usize start ≥ UScalar.cast .Usize g.symoffset by
        show (UScalar.cast .Usize g.symoffset : Std.Usize).val ≤ (UScalar.cast .Usize start : Std.Usize).val; rw [wide,wide]; exact low)]
      simp [core.bool.Bool.then_some,zero]
  · have : ¬ UScalar.cast .Usize start ≥ (UScalar.cast .Usize g.symoffset : Std.Usize) := fun h => low (by
      have h : (UScalar.cast .Usize g.symoffset : Std.Usize).val ≤ (UScalar.cast .Usize start : Std.Usize).val := h
      rwa [wide,wide] at h)
    simpa [low,this,core.bool.Bool.then_some] using stop

private theorem chain_from (i : Nat) (vs : List Std.U32) : (∀ p ∈ chain i vs, i ≤ p.1) ∧ (chain i vs).Pairwise fun p q => p.1 < q.1 := by
  induction vs generalizing i with
  | nil => simp [chain]
  | cons v vs ih =>
    obtain ⟨low,sorted⟩ := ih (i+1)
    unfold chain
    split
    · exact ⟨fun p hp => by rcases List.mem_cons.mp hp with rfl | hp; exact Nat.le_refl _; exact Nat.le_of_succ_le (low p hp),
        List.pairwise_cons.mpr ⟨fun p hp => low p hp,sorted⟩⟩
    · simp

theorem found_ascending (g : GnuHash) (h : Std.U32) : (found g h).Pairwise (· < ·) := by
  unfold found
  dsimp only
  split
  · unfold matching
    exact List.pairwise_map.mpr ((chain_from _ _).2.sublist List.filter_sublist)
  · exact .nil

/-! # The answer -/

/-- The name of a definition version. -/
def called (l : Lookup) (n : Nat) : Option (List Std.U8) := (l.versions.val[n]?).join.map (·.val)

/-- Whether symbol `i` defines `text` with the version of this name. -/
noncomputable def versioned (l : Lookup) (text version : List Std.U8) (i : Nat) : Bool :=
  (entry l text i).any fun raw => 1 < raw.val % 2^15 ∧ called l (raw.val % 2^15) = some version

/-- The answer if the symbols `offers` gives for a name were all: the default definition of the name, or for a
name with an `@` the definition of the part before it that has the rest as its version. -/
noncomputable def resolve (l : Lookup) (offers : List Std.U8 → List Nat) (text : List Std.U8) : Option Nat :=
  (choice l text (offers text)).or (
    match text.findIdx? (· == 64#u8) with
    | none => none
    | some at_ => (offers (text.take at_)).find? (versioned l (text.take at_) (text.drop (at_+1))))

theorem name_exact (l : Lookup) (n : Std.U16) : ∃ o, l.version_name n = ok o ∧ o.map (·.val) = called l n.val := by
  unfold Lookup.version_name called
  have wide : (core.convert.num.FromUsizeU16.from n).val = n.val := by
    show (n.bv.setWidth _).toNat = n.bv.toNat
    rw [BitVec.toNat_setWidth]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le n.bv.isLt (Nat.pow_le_pow_right (by decide) ?_))
    rcases System.Platform.numBits_eq with h | h <;> rw [show UScalarTy.Usize.numBits = System.Platform.numBits from rfl,h] <;> decide
  simp only [lift,bind_ok,get_index,core.option.Option.copied,wide]
  cases l.versions.val[n.val]? with
  | none => exact ⟨none,by simp [core.option.OptionOption.flatten],rfl⟩
  | some o => exact ⟨o,by simp [core.option.OptionOption.flatten],by cases o <;> rfl⟩

private theorem version_test (l : Lookup) (base version : Slice Std.U8) (x : Std.Usize) :
    Lookup.find_in_bucket.closure.Insts.CoreOpsFunctionFnMutTupleShared9UsizeBool.call_mut (l,base,version) x =
      ok (versioned l base.val version.val x.val,(l,base,version)) := by
  unfold Lookup.find_in_bucket.closure.Insts.CoreOpsFunctionFnMutTupleShared9UsizeBool.call_mut versioned
  refine (Straight.pass (named_exact l x base) _).trans ?_
  cases entry l base.val x.val with
  | none => exact Straight.pass (x := false) rfl _
  | some raw =>
    have index : (raw &&& ~~~ 32768#u16).val = raw.val % 2^15 := by
      show (raw.bv &&& ~~~ 32768#16).toNat = raw.bv.toNat % 2^15
      have : raw.bv &&& ~~~ 32768#16 = raw.bv &&& 32767#16 := rfl
      rw [this,BitVec.toNat_and,show (32767#16).toNat = 2^15-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    obtain ⟨o,run,is⟩ := name_exact l (raw &&& ~~~ 32768#u16)
    rw [index] at is
    have equal : core.option.PartialEqOption.eq (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8)) o
        (some version) = ok (decide (called l (raw.val % 2^15) = some version.val)) := by
      rw [← is]
      cases o with
      | none => simp [core.option.PartialEqOption.eq]
      | some y =>
        have same : (y.val.map UScalar.val = version.val.map UScalar.val) ↔ y.val = version.val :=
          (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff
        simp only [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqShared.eq,core.slice.cmp.PartialEqSlice.eq_u8]
        by_cases h : y.val = version.val <;> simp [h,same]
    have above : (raw &&& ~~~ 32768#u16) > 1#u16 ↔ 1 < raw.val % 2^15 := by
      rw [← index]; exact Iff.rfl
    have test : Lookup.find_in_bucket.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool.call_once (l,version) raw =
        ok (decide (1 < raw.val % 2^15 ∧ called l (raw.val % 2^15) = some version.val)) := by
      unfold Lookup.find_in_bucket.closure.closure.Insts.CoreOpsFunctionFnOnceTupleU16Bool.call_once
      simp only [bald_elf_types.VERSYM_HIDDEN,bald_elf_types.VER_NDX_GLOBAL,lift,bind_ok]
      show (if raw &&& ~~~ 32768#u16 > 1#u16 then _ else _) = _
      by_cases big : 1 < raw.val % 2^15
      · rw [ite_eq_left (above.mpr big),run]; refine (Straight.pass rfl _).trans (equal.trans (congrArg ok ?_)); rw [Bool.decide_and,decide_eq_true big,Bool.true_and]
      · rw [ite_eq_right (fun h => big (above.mp h)),decide_eq_false (fun h => big h.1)]
    exact Straight.pass test _

private theorem no_literal {l : Lookup} (none_ : 64#u8 ∉ l.strtab.val) {text : List Std.U8}
    (at_ : 64#u8 ∈ text) (xs : List Nat) : choice l text xs = none := by
  have empty (i : Nat) : entry l text i = none := by
    unfold entry
    cases l.syms.val[i]? with
    | none => rfl
    | some s =>
      dsimp only
      refine ite_eq_right ?_
      intro h
      have lit : 64#u8 ∈ (l.strtab.val.drop s.st_name.val).take (text.length + 1) := by
        rw [h.2.1]
        exact List.mem_append_left _ at_
      exact none_ (List.mem_of_mem_drop (List.mem_of_mem_take lit))
  simp [choice,default,empty]

/-- Search exactly one bucket. A separator selects the base-name bucket and
the specified version, including a non-default definition. -/
noncomputable def by_parts (l : Lookup) (offers : List Std.U8 → List Nat) (text : List Std.U8) : Option Nat :=
  match text.findIdx? (· == 64#u8) with
  | none => choice l text (offers text)
  | some at_ => (offers (text.take at_)).find? (versioned l (text.take at_) (text.drop (at_+1)))

theorem parts_resolve (l : Lookup) (none_ : 64#u8 ∉ l.strtab.val) (offers : List Std.U8 → List Nat)
    (text : List Std.U8) : by_parts l offers text = resolve l offers text := by
  unfold by_parts resolve
  cases h : text.findIdx? (· == 64#u8) with
  | none => simp
  | some a =>
    obtain ⟨inside,here,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have here : text[a] = 64#u8 := by simpa using here
    have literal : 64#u8 ∈ text := here ▸ List.getElem_mem inside
    rw [no_literal none_ literal]
    rfl

set_option linter.unusedSimpArgs false in
/-- Each lookup searches the chain for the base name, regardless of table contents. -/
theorem find_exact (l : Lookup) (g : GnuHash) (has : l.hash = some g) (t : Table g) (hash : List Std.U8 → Std.U32)
    (hashes : ∀ s, bald_elf_hash.gnu_hash s = ok (hash s.val)) (text : Slice Std.U8) :
    ∃ r, l.find_hashed text (hash text.val) = ok r ∧ r.map UScalar.val = by_parts l (fun s => found g (hash s)) text.val := by
  unfold Lookup.find_hashed Lookup.parts by_parts
  simp only [memchr_1.memchr.memchr,bind_ok]
  cases where_ : text.val.findIdx? (· == 64#u8) with
  | none =>
    have past : ¬ text.val.findIdx (· == 64#u8) < text.val.length := by
      rw [List.findIdx?_eq_none_iff_findIdx_eq.mp where_]; exact Nat.lt_irrefl _
    obtain ⟨c,xs,start,yields,are⟩ := found_exact g t (hash text.val)
    obtain ⟨r,run,isR⟩ := choice_exact _ c xs yields l text
    refine ⟨if admits g (hash text.val) then r else none,?_,?_⟩
    · cases pass : admits g (hash text.val) <;>
        simp [past,core.option.Option.is_some,Lookup.find_parts,has,core.option.Try.branch,
          admits_exact g t,pass,Lookup.find_in_bucket,start,run]
    · rw [← are]
      cases admits g (hash text.val)
      · rfl
      · exact isR
  | some at_ =>
    obtain ⟨inside,is⟩ := List.findIdx?_eq_some_iff_findIdx_eq.mp where_
    have here : text.val.findIdx (· == 64#u8) < text.val.length := by rw [is]; exact inside
    have cap : text.val.length ≤ Std.Usize.max := by scalar_tac
    rw [dite_eq_left here]
    generalize e : Usize.ofNatCore (text.val.findIdx (· == 64#u8)) _ = k
    have isK : k.val = at_ := by rw [← e,← is]; rfl
    obtain ⟨n,add1,add2,isN⟩ := Straight.plusSize k 1#usize (by rw [isK]; exact Nat.le_trans inside cap)
    have isN : n.val = at_ + 1 := by rw [isN,isK]; rfl
    obtain ⟨base,cut1,isBase⟩ : ∃ base, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) text ⟨k⟩ = ok base ∧
        base.val = text.val.take at_ := by
      refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]; exact ite_eq_left (by
        show k.val ≤ text.val.length; omega),?_⟩
      simp [List.slice,isK]
    obtain ⟨version,cut2,isVersion⟩ : ∃ version, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) text ⟨n⟩ = ok version ∧
        version.val = text.val.drop (at_+1) := by
      refine ⟨_,by simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index]; exact ite_eq_left (by
        show n.val ≤ text.val.length; omega),?_⟩
      simp [isN]
    obtain ⟨c1,ys,start1,yields1,are1⟩ := found_exact g t (hash (text.val.take at_))
    obtain ⟨j,look,_⟩ := yields1.find Lookup.find_in_bucket.closure.Insts.CoreOpsFunctionFnMutTupleShared9UsizeBool (l,base,version)
      (fun x => versioned l base.val version.val x.val) (fun x _ => version_test l base version x)
    refine ⟨if admits g (hash (text.val.take at_)) then ys.find? (fun x => versioned l base.val version.val x.val) else none,?_,?_⟩
    · simp only [bind_ok,cut1,add1,add2,lift,cut2]
      change (do let code ← bald_elf_hash.gnu_hash base
                 l.find_parts base (some version) code) = _
      refine (Straight.pass (hashes base) _).trans ?_
      rw [isBase] at look
      cases pass : admits g (hash (text.val.take at_)) <;>
        simp [isBase,Lookup.find_parts,has,core.option.Try.branch,admits_exact g t,pass,Lookup.find_in_bucket,start1,look]
    · dsimp only
      rw [← are1,isBase,isVersion]
      cases admits g (hash (text.val.take at_))
      · rfl
      · rw [ite_eq_left rfl,ite_eq_left rfl,List.find?_map]; rfl

private theorem filter_all (xs : List Nat) (n : Nat) (p : Nat → Bool) (sorted : xs.Pairwise (· < ·))
    (all : ∀ i, p i = true → i ∈ xs ∧ i < n) : xs.filter p = (List.range n).filter p := by
  have a := sorted.sublist (List.filter_sublist (p := p))
  have b := (List.pairwise_lt_range (n := n)).sublist (List.filter_sublist (p := p))
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ x y => absurd x (Nat.lt_asymm y)) a b ?_
  refine (List.perm_ext_iff_of_nodup (a.imp Nat.ne_of_lt) (b.imp Nat.ne_of_lt)).mpr fun i => ?_
  simp only [List.mem_filter,List.mem_range]
  exact ⟨fun h => ⟨(all i h.2).2,h.2⟩,fun h => ⟨(all i h.2).1,h.2⟩⟩

/-- If each visible definition is in the chain that its name's hash leads to, a lookup by hash gives what a scan of all
symbols gives, for any name, versions and binding. -/
theorem scans_agree (l : Lookup) (g : GnuHash) (hash : List Std.U8 → Std.U32)
    (covers : ∀ text i, entry l text i ≠ none → i ∈ found g (hash text)) (text : List Std.U8) :
    resolve l (fun s => found g (hash s)) text = resolve l (fun _ => List.range l.syms.val.length) text := by
  have inside (text : List Std.U8) (i : Nat) (h : entry l text i ≠ none) : i < l.syms.val.length := by
    by_contra far
    exact h (by unfold entry; rw [List.getElem?_eq_none_iff.mpr (by omega)])
  have same (text : List Std.U8) (p : Nat → Bool) (h : ∀ i, p i = true → entry l text i ≠ none) :
      (found g (hash text)).filter p = (List.range l.syms.val.length).filter p :=
    filter_all _ _ p (found_ascending g _) fun i hi => ⟨covers text i (h i hi),inside text i (h i hi)⟩
  have plain := same text (default l text) fun i hi none_ => by simp [default,none_] at hi
  unfold resolve choice
  rw [plain]
  congr 1
  cases text.findIdx? (· == 64#u8) with
  | none => rfl
  | some at_ =>
    dsimp only
    rw [← List.head?_filter,← List.head?_filter,same (text.take at_) _ fun i hi none_ => by simp [versioned,none_] at hi]

#print axioms chain_exact
#print axioms named_exact
#print axioms choice_exact
#print axioms word_index_exact
#print axioms admits_exact
#print axioms found_exact
#print axioms find_exact
#print axioms scans_agree
end HashedNames
