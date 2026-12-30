import CoffNames
import PeLinkImports

/-! **Bald reads the import records of a library as the Lean linker does.** -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_archive
open Stub (field)
open LinkBytes (bytes raw)
open Relr.Elf (number)
open CoffRecords
open CoffNames (text)
namespace ShortImport
set_option linter.unusedSimpArgs false

private theorem raw_zero (b : Std.U8) : raw b = 0 ↔ b = 0#u8 := by
  constructor
  · intro h
    have : b.bv = 0#8 := congrArg UInt8.toBitVec h
    exact UScalar.eq_of_val_eq (by show b.bv.toNat = _; rw [this]; rfl)
  · rintro rfl; rfl

private theorem raw_inj : Function.Injective raw := by
  intro a b h
  exact UScalar.eq_of_val_eq (congrArg BitVec.toNat (congrArg UInt8.toBitVec h))

private theorem listed (l : List Std.U8) : (bytes l).data.toList = l.map raw := by simp [bytes]

private theorem text_named (l : List Std.U8) : PeLink.named (l.map raw) = text l := by
  unfold PeLink.named text
  congr 1
  have : (bytes l).data = (l.map raw).toArray := by rw [← listed]
  cases h : bytes l with
  | mk d => rw [h] at this; rw [← this]

/-- Where a search for a byte ends. -/
private theorem search {F : Type} (inst : core.ops.function.FnMut F Std.U8 Bool) (state : F) (c : Std.U8) (pure : ∀ b, inst.call_mut state b = ok (decide (b = c),state))
    (t : Slice Std.U8) : (∃ k it, core.slice.iter.IteratorSliceIter.position inst ⟨t,0⟩ state = ok (some k,it) ∧ k.val < t.val.length ∧
        c ∉ t.val.take k.val ∧ t.val = t.val.take k.val ++ c :: t.val.drop (k.val+1)) ∨
      (∃ it, core.slice.iter.IteratorSliceIter.position inst ⟨t,0⟩ state = ok (none,it)) ∧ c ∉ t.val := by
  have run := core.slice.iter.IteratorSliceIter.position_eq inst state (fun b => decide (b = c)) pure t
  by_cases h : t.val.findIdx (fun b => decide (b = c)) < t.val.length
  · rw [dite_eq_left h] at run
    refine .inl ⟨_,_,run,?_⟩
    have at_ := List.findIdx_getElem (w := h)
    simp only [decide_eq_true_eq] at at_
    have kv : (Usize.ofNatCore (t.val.findIdx fun b => decide (b = c)) (by have := t.property; scalar_tac)).val = t.val.findIdx fun b => decide (b = c) := by simp
    rw [kv]
    refine ⟨h,fun mem => ?_,?_⟩
    · obtain ⟨i,lt,is⟩ := List.getElem_of_mem mem
      rw [List.length_take] at lt
      have := List.not_of_lt_findIdx (p := fun b => decide (b = c)) (xs := t.val) (i := i) (by omega)
      rw [List.getElem_take] at is
      simp [is] at this
    · conv => lhs; rw [← List.take_append_drop (t.val.findIdx fun b => decide (b = c)) t.val,List.drop_eq_getElem_cons h,at_]
  · rw [dite_eq_right h] at run
    refine .inr ⟨⟨_,run⟩,fun mem => h ?_⟩
    exact List.findIdx_lt_length_of_exists ⟨c,mem,by simp⟩

/-- Two ways to cut at the first such byte are the same. -/
private theorem same_cut {α : Type} {a r a' r' : List α} {c : α} (no : c ∉ a) (no' : c ∉ a') (e : a ++ c :: r = a' ++ c :: r') : a = a' ∧ r = r' := by
  induction a generalizing a' with
  | nil =>
    cases a' with
    | nil => simp at e; exact ⟨rfl,e⟩
    | cons x a' => simp at e; exact absurd (List.mem_cons.mpr (.inl e.1)) no'
  | cons y a ih =>
    cases a' with
    | nil => simp at e; exact absurd (List.mem_cons.mpr (.inl e.1.symm)) no
    | cons x a' =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨p,q⟩ := ih (fun h => no (List.mem_cons_of_mem _ h)) (fun h => no' (List.mem_cons_of_mem _ h)) e.2
      exact ⟨by rw [e.1,p],q⟩

/-- Bald cuts at the first zero byte, if there is one. -/
theorem cut_exact {t s u : Slice Std.U8} (run : nul_terminated t = ok (some (s,u))) : t.val = s.val ++ 0#u8 :: u.val ∧ 0#u8 ∉ s.val := by
  unfold nul_terminated at run
  rcases search nul_terminated.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () 0#u8 (fun b => rfl) t with ⟨k,it,found,lt,no,parts⟩ | ⟨⟨it,found⟩,_⟩
  · obtain ⟨u',cut,uv⟩ := Stub.head t k (by omega)
    obtain ⟨n,n1,n2,nv⟩ := Straight.plusSize k 1#usize (by have := t.property; simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at nv
    obtain ⟨w,cut',wv⟩ := Stub.tail t n (by omega)
    simp only [core.slice.Slice.iter,found,core.option.Try.branch,core.slice.index.Slice.index,cut,cut',n1,n2,lift,bind_ok,bind_tc_ok,uncurry_apply_pair,
      Result.ok.injEq,Option.some.injEq,Prod.mk.injEq] at run
    rw [← run.1,← run.2,uv,wv,nv]
    exact ⟨parts,no⟩
  · simp [core.slice.Slice.iter,found,core.option.Try.branch,core.option.FromResidual.from_residual] at run

/-- What Bald keeps of a record, and the Lean linker's words for it. -/
structure Same (r : ShortImportRef) (f : PeLink.ImportFile) : Prop where
  machine : PeLink.machineOf r.machine.val = .ok f.machine
  library : f.library = text r.dll.val
  symbol : f.symbol = text r.«name».val
  kind : PeLink.importKind r.import_type.val = .ok f.kind
  source : f.source = if r.name_type.val = 0 then .ordinal r.ordinal_or_hint.val else .named (text r.import_name.val) r.ordinal_or_hint.val

private theorem back {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | _ => simp_all

/-- One step whose result is known. -/
private theorem step {α β : Type} {m : Result α} {a : α} {f : α → Result β} {y : β} (is : m = ok a) (h : (m >>= f) = ok y) : f a = ok y := by
  rwa [is,bind_tc_ok] at h

/-- A condition for an error does not hold. -/
private theorem other {c : Prop} [Decidable c] {α : Type} {a b : Result α} {y : α} (h : (if c then a else b) = ok y) (no : a = ok y → False) : ¬ c ∧ b = ok y := by
  by_cases z : c
  · rw [ite_eq_left z] at h; exact (no h).elim
  · rw [ite_eq_right z] at h; exact ⟨z,h⟩

private theorem chosen {c : Prop} [Decidable c] {α : Type} {a b : Result α} {y : α} (h : (if c then a else b) = ok y) (no : b = ok y → False) : c ∧ a = ok y := by
  by_cases z : c
  · rw [ite_eq_left z] at h; exact ⟨z,h⟩
  · rw [ite_eq_right z] at h; exact (no h).elim

local macro "dead" h:ident : tactic => `(tactic| (exfalso; (repeat (obtain ⟨_,_,$h⟩ := back $h)); (simp at $h:ident)))

private theorem spelled (l : List Std.U8) : (text l).toList = l.map fun b => Char.ofNat b.val := by
  unfold text CoreLink.spell CoreLink.ofLetters
  rw [listed]; simp [raw]

private theorem char_is (b c : Std.U8) : Char.ofNat b.val = Char.ofNat c.val ↔ b = c := by
  constructor
  · intro h
    have h := congrArg Char.toNat h
    have small (x : Std.U8) : (Char.ofNat x.val).toNat = x.val := by
      have : x.val < 256 := by simpa using x.bv.isLt
      rw [Char.toNat_ofNat,ite_eq_left (by unfold Nat.isValidChar; omega)]
    rw [small,small] at h
    exact UScalar.eq_of_val_eq h
  · rintro rfl; rfl

private theorem from_text (l : List Std.U8) : text l = String.ofList (l.map fun b => Char.ofNat b.val) := by rw [← spelled,String.ofList_toList]

/-- What both leave out at the start of a name. -/
private theorem prefix_exact (b : Std.U8) (l : List Std.U8) :
    PeLink.dropPrefix (text (b :: l)) = if b = 63#u8 ∨ b = 64#u8 ∨ b = 95#u8 then text l else text (b :: l) := by
  have q : (Char.ofNat b.val = '?') ↔ b = 63#u8 := char_is b 63#u8
  have a : (Char.ofNat b.val = '@') ↔ b = 64#u8 := char_is b 64#u8
  have u : (Char.ofNat b.val = '_') ↔ b = 95#u8 := char_is b 95#u8
  unfold PeLink.dropPrefix
  rw [spelled,List.map_cons]
  dsimp only
  refine (if_congr ?_ (from_text l).symm rfl)
  simp only [Bool.or_eq_true,beq_iff_eq,q,a,u,or_assoc]

private theorem okay {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

private theorem all_kept {c : Std.U8} : ∀ {l : List Std.U8}, c ∉ l → l = l.takeWhile (· != c)
  | [], _ => rfl
  | b :: l, no => by
    have : (b != c) = true := bne_iff_ne.mpr fun e => no (by rw [e]; exact List.mem_cons_self ..)
    rw [List.takeWhile_cons_of_pos (p := (· != c)) this,← all_kept fun h => no (List.mem_cons_of_mem _ h)]

private theorem name_type (v : Std.U16) (small : v.val < 32) : ∃ high, (v >>> 2#i32) = ok high ∧ U16.wrapping_shr v (IScalar.hcast .U32 2#i32) = high ∧
    (high &&& 7#u16).val = v.val/4 := by
  refine ⟨⟨v.bv >>> 2⟩,Straight.shr v 2#i32 (by decide),?_,?_⟩
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    change v.bv.ushiftRight _ = v.bv.ushiftRight _
    congr 1
  · rw [UScalar.val_and]
    show (v.bv >>> 2).toNat &&& 7 = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,show (7 : Nat) = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by show v.val/4 < 8; omega)

private theorem taken {α : Type} {a b : α} (h : (ok (.Ok a) : Result (core.result.Result α anyhow.Error)) = ok (.Ok b)) : b = a := by simpa using h.symm

local macro "took" h:ident : tactic => `(tactic| (
  rw [taken $h]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩ <;> intro e <;> first | exact absurd e (by decide) | rfl | assumption))

/-- What Bald has read of a record that it accepts. -/
private theorem opened {body : Slice Std.U8} {r : ShortImportRef} (fits : 20+number (bytes body.val) 12 4 ≤ body.val.length)
    (small : number (bytes body.val) 18 2 < 32) (run : parse_short_import_ref body = ok (.Ok r)) :
    ∃ last stripped : Slice Std.U8, field body.val 20 (number (bytes body.val) 12 4) = r.«name».val ++ 0#u8 :: (r.dll.val ++ 0#u8 :: last.val) ∧
      0#u8 ∉ r.«name».val ∧ 0#u8 ∉ r.dll.val ∧ (r.«name».val ≠ [] → PeLink.dropPrefix (text r.«name».val) = text stripped.val) ∧
      r.machine.val = number (bytes body.val) 6 2 ∧ r.import_type.val = number (bytes body.val) 18 2 % 4 ∧ r.name_type.val = number (bytes body.val) 18 2 / 4 ∧
      r.ordinal_or_hint.val = number (bytes body.val) 16 2 ∧
      (r.name_type.val = 1 → r.import_name = r.«name») ∧ (r.name_type.val = 2 → r.import_name = stripped) ∧
      (r.name_type.val = 3 → r.import_name.val = stripped.val.takeWhile (· != 64#u8)) ∧ (r.name_type.val = 4 → ∃ u, nul_terminated last = ok (some (r.import_name,u))) := by
  unfold parse_short_import_ref at run
  obtain ⟨fr,at_,is⟩ := record_at (N := 20#usize) body 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have two (k : Std.Usize) (lt : k.val+2 ≤ 20) : ∃ v, bald_binary_read.FixedRecord.u16_le k fr = ok v ∧ v.val = number (bytes body.val) k.val 2 := by
    obtain ⟨v,run,vv⟩ := u16_at is k (by simpa using lt) (by simp)
    exact ⟨v,run,by rw [vv]; simp⟩
  obtain ⟨v0,r0,e0⟩ := two 0#usize (by simp)
  obtain ⟨v2,r2,e2⟩ := two 2#usize (by simp)
  obtain ⟨v4,r4,e4⟩ := two 4#usize (by simp)
  obtain ⟨v6,r6,e6⟩ := two 6#usize (by simp)
  obtain ⟨v16,r16,e16⟩ := two 16#usize (by simp)
  obtain ⟨v18,r18,e18⟩ := two 18#usize (by simp)
  obtain ⟨v12,r12,e12⟩ := u32_at is 12#usize (by simp) (by simp)
  simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at e0 e2 e4 e6 e16 e18 e12
  have wide : (UScalar.cast .Usize v12 : Std.Usize).val = v12.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v12.bv.isLt (Nat.pow_le_pow_right (by decide) (by have := System.Platform.numBits_eq; simp [UScalarTy.numBits])))
  obtain ⟨names,cut,nv⟩ := slice_at body 20#usize (UScalar.cast .Usize v12) (by rw [wide,e12]; simpa using fits)
  replace run := step at_ run
  replace run := step (a := core.result.Result.Ok fr) rfl run
  replace run := step (a := core.ops.control_flow.ControlFlow.Continue fr) rfl run
  replace run := step r0 run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  replace run := step r2 run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  replace run := step r6 run
  obtain ⟨known,_,run⟩ := back run
  obtain ⟨_,run⟩ := chosen run fun h => by dead h
  replace run := step r12 run
  replace run := step rfl run
  replace run := step r4 run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  replace run := step r16 run
  replace run := step r18 run
  replace run := step cut run
  replace run := step (a := core.result.Result.Ok names) rfl run
  replace run := step (a := core.ops.control_flow.ControlFlow.Continue names) rfl run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  obtain ⟨way,wayv,run⟩ := back run
  obtain ⟨high,highv,run⟩ := back run
  obtain ⟨sort,sortv,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  obtain ⟨_,run⟩ := other run fun h => by dead h
  obtain ⟨low,run⟩ := other run fun h => by dead h
  obtain ⟨o,first,run⟩ := back run
  rcases o with _ | ⟨sym,after⟩
  · replace run := step (a := core.result.Result.Err ()) rfl run
    replace run := step (a := core.ops.control_flow.ControlFlow.Break (core.result.Result.Err ())) rfl run
    dead run
  replace run := step (a := core.result.Result.Ok (sym,after)) rfl run
  replace run := step (a := core.ops.control_flow.ControlFlow.Continue (sym,after)) rfl run
  obtain ⟨o,second,run⟩ := back run
  rcases o with _ | ⟨dll,last⟩
  · replace run := step (a := core.result.Result.Err ()) rfl run
    replace run := step (a := core.ops.control_flow.ControlFlow.Break (core.result.Result.Err ())) rfl run
    dead run
  replace run := step (a := core.result.Result.Ok (dll,last)) rfl run
  replace run := step (a := core.ops.control_flow.ControlFlow.Continue (dll,last)) rfl run
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  obtain ⟨_,_,run⟩ := back run
  obtain ⟨_,run⟩ := other run fun h => by dead h
  obtain ⟨b,letter,run⟩ := back run
  obtain ⟨cutting,cutting_,run⟩ := back run
  obtain ⟨stripped,strip,run⟩ := back run
  clear * - run small e6 e12 e16 e18 wide nv first second letter cutting_ strip wayv highv sortv
  have fin : r.machine = v6 ∧ r.dll = dll ∧ r.«name» = sym ∧ r.import_type = way ∧ r.name_type = sort ∧ r.ordinal_or_hint = v16 ∧
      (sort.val = 1 → r.import_name = sym) ∧ (sort.val = 2 → r.import_name = stripped) ∧ (sort.val = 3 → r.import_name.val = stripped.val.takeWhile (· != 64#u8)) ∧
      (sort.val = 4 → ∃ u, nul_terminated last = ok (some (r.import_name,u))) := by
    clear * - run
    split at run
    · obtain ⟨_,_,run⟩ := back run
      split at run
      · obtain ⟨_,_,run⟩ := back run
        obtain ⟨_,run⟩ := other run fun h => by dead h
        took run
      · took run
    · split at run
      · obtain ⟨_,run⟩ := other run fun h => by dead h
        took run
      · took run
    · split at run
      · obtain ⟨_,_,run⟩ := back run
        obtain ⟨_,run⟩ := other run fun h => by dead h
        took run
      · took run
    · rcases search parse_short_import_ref.closure.Insts.CoreOpsFunctionFnMutTupleShared1U8Bool () 64#u8 (fun b => rfl) stripped with
        ⟨k,it,found,lt,no,parts⟩ | ⟨⟨it,found⟩,no⟩
      · obtain ⟨u,cut,uv⟩ := Stub.head stripped k (by omega)
        have uv : u.val = stripped.val.takeWhile (· != 64#u8) := by
          rw [uv]
          conv => rhs; rw [parts,List.takeWhile_append_of_pos (by intro b hb; exact bne_iff_ne.mpr fun e => no (e ▸ hb))]
          simp
        replace run := step (a := (⟨stripped,0⟩ : core.slice.iter.Iter Std.U8)) rfl run
        replace run := step found run
        replace run := step (a := u) cut run
        split at run
        · obtain ⟨_,_,run⟩ := back run
          obtain ⟨_,run⟩ := other run fun h => by dead h
          took run
        · took run
      · have uv := all_kept no
        replace run := step (a := (⟨stripped,0⟩ : core.slice.iter.Iter Std.U8)) rfl run
        replace run := step found run
        replace run := step (a := stripped) rfl run
        split at run
        · obtain ⟨_,_,run⟩ := back run
          obtain ⟨_,run⟩ := other run fun h => by dead h
          took run
        · took run
    · rename_i n0 n1 n2 n3
      have away (k : Std.U16) (no : sort = k → False) (e : sort.val = k.val) : False := no (UScalar.eq_of_val_eq e)
      have done_ {imp u : Slice Std.U8} (got : nul_terminated last = ok (some (imp,u))) (is : r = ⟨v6,dll,sym,imp,way,sort,v16⟩) :
          r.machine = v6 ∧ r.dll = dll ∧ r.«name» = sym ∧ r.import_type = way ∧ r.name_type = sort ∧ r.ordinal_or_hint = v16 ∧
          (sort.val = 1 → r.import_name = sym) ∧ (sort.val = 2 → r.import_name = stripped) ∧ (sort.val = 3 → r.import_name.val = stripped.val.takeWhile (· != 64#u8)) ∧
          (sort.val = 4 → ∃ u, nul_terminated last = ok (some (r.import_name,u))) := by
        rw [is]
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,fun e => (away _ n1 e).elim,fun e => (away _ n2 e).elim,fun e => (away _ n3 e).elim,fun _ => ⟨u,got⟩⟩
      obtain ⟨o,third,run⟩ := back run
      rcases o with _ | ⟨imp,u⟩
      · replace run := step (a := core.result.Result.Err ()) rfl run
        replace run := step (a := core.ops.control_flow.ControlFlow.Break (core.result.Result.Err ())) rfl run
        dead run
      replace run := step (a := core.result.Result.Ok (imp,u)) rfl run
      replace run := step (a := core.ops.control_flow.ControlFlow.Continue (imp,u)) rfl run
      dsimp only at run
      split at run
      · obtain ⟨_,_,run⟩ := back run
        obtain ⟨_,run⟩ := other run fun h => by dead h
        exact done_ third (taken run)
      · exact done_ third (taken run)
  clear run
  obtain ⟨f1,f2,f3,f4,f5,f6,p1,p2,p3,p4⟩ := fin
  -- The text of both.
  obtain ⟨cut1,none1⟩ := cut_exact first
  obtain ⟨cut2,none2⟩ := cut_exact second
  have wv : way.val = v18.val%4 := by
    have : way = v18 &&& 3#u16 := by simpa [lift] using wayv.symm
    rw [this,UScalar.val_and]
    exact Nat.and_two_pow_sub_one_eq_mod v18.val 2
  have sv : sort.val = v18.val/4 := by
    have h : sort = high &&& 7#u16 := by simpa [lift] using sortv.symm
    obtain ⟨high',h1,h2,h3⟩ := name_type v18 (by rw [e18]; exact small)
    have : high = high' := by simp only [lift,h1,h2,Result.ok.injEq] at highv; exact highv.symm
    rw [h,this,h3]
  have stripped_ : sym.val ≠ [] → PeLink.dropPrefix (text sym.val) = text stripped.val := by
    intro some_
    obtain ⟨b',at_',is⟩ := Straight.result (Slice.index_usize_spec sym 0#usize (by
      by_contra no
      have : sym.val = [] := by cases h : sym.val with | nil => rfl | cons _ _ => simp [h] at no
      exact some_ this))
    have : b' = b := by have := at_'.symm.trans letter; simpa using this
    subst this
    cases h : sym.val with
    | nil => exact absurd h some_
    | cons x l =>
      have : b' = x := by simpa [h] using is
      subst this
      have kinds : cutting = decide (b' = 63#u8 ∨ b' = 64#u8 ∨ b' = 95#u8) := by
        split at cutting_
        · rw [decide_eq_true (.inl rfl)]; exact (okay cutting_).symm
        · rw [decide_eq_true (.inr (.inl rfl))]; exact (okay cutting_).symm
        · rw [decide_eq_true (.inr (.inr rfl))]; exact (okay cutting_).symm
        · rename_i q a u
          have none_ : ¬ (b' = 63#u8 ∨ b' = 64#u8 ∨ b' = 95#u8) := by
            rintro (e | e | e)
            · exact q e
            · exact a e
            · exact u e
          rw [decide_eq_false none_]; simpa using cutting_.symm
      rw [prefix_exact,← h]
      by_cases c : b' = 63#u8 ∨ b' = 64#u8 ∨ b' = 95#u8
      · rw [ite_eq_left c]
        rw [kinds,decide_eq_true c,ite_eq_left rfl] at strip
        obtain ⟨w,run,wv⟩ := Stub.tail sym 1#usize (by rw [h]; simp)
        have : stripped = w := by have := strip.symm.trans run; simpa using this
        rw [this,wv,h]; rfl
      · rw [ite_eq_right c]
        rw [kinds,decide_eq_false c,ite_eq_right (by decide)] at strip
        rw [show stripped = sym by simpa using strip.symm]
  refine ⟨last,stripped,by rw [← e12,← wide,f2,f3]; exact nv.symm.trans (by rw [cut1,cut2]),by rw [f3]; exact none1,by rw [f2]; exact none2,by rw [f3]; exact stripped_,
    by rw [f1,e6],by rw [f4,wv,e18],by rw [f5,sv,e18],by rw [f6,e16],by rw [f5,f3]; exact p1,by rw [f5]; exact p2,by rw [f5]; exact p3,by rw [f5]; exact p4⟩

theorem import_exact {path : String} {body : Slice Std.U8} {r : ShortImportRef} {f : PeLink.ImportFile}
    (run : parse_short_import_ref body = ok (.Ok r)) (lean : PeLink.readImport path (bytes body.val) = .ok f) : Same r f := by
  obtain ⟨machine,small,kind,fits,symbol,library,rest,parts,no,no',some_,some_',hs,hl,source⟩ := PeLink.readImport_ok lean
  have size := LinkBytes.bytes_size body.val
  rw [size] at fits
  obtain ⟨last,stripped,whole',none1,none2,stripped_,f1,f4,f5,f6,p1,p2,p3,p4⟩ := opened fits small run
  have whole : (field body.val 20 (number (bytes body.val) 12 4)).map raw = symbol ++ 0 :: library ++ 0 :: rest := by
    rw [← parts,LinkFields.bytes_extract,listed]
  have zero (l : List Std.U8) (no : 0#u8 ∉ l) : (0 : UInt8) ∉ l.map raw := by
    intro h
    obtain ⟨x,hx,e⟩ := List.mem_map.mp h
    exact no ((raw_zero x).mp e ▸ hx)
  have z : raw 0#u8 = 0 := rfl
  rw [whole',List.map_append,List.map_cons,List.map_append,List.map_cons,z,List.append_assoc,List.cons_append] at whole
  obtain ⟨is1,whole⟩ := same_cut (zero _ none1) no whole
  obtain ⟨is2,is3⟩ := same_cut (zero _ none2) no' whole
  subst is1 is2 is3
  rw [text_named] at hs hl
  have stripped_ := stripped_ fun e => some_ (by rw [e]; rfl)
  refine ⟨by rw [f1]; exact machine,hl,hs,by rw [f4]; exact kind,?_⟩
  rw [f6]
  rw [← f5,text_named] at source
  rcases source with ⟨none_,source⟩ | ⟨some_,export_,_,source,is⟩
  · rw [source,ite_eq_left none_]
  · rw [source,ite_eq_right some_]
    suffices same : export_ = text r.import_name.val by rw [same]
    generalize r.name_type.val = k at is p1 p2 p3 p4 some_
    rcases k with _ | _ | _ | _ | _ | k
    · exact absurd rfl some_
    · rw [← Except.ok.inj is,p1 rfl]
    · rw [← Except.ok.inj is,p2 rfl,stripped_]
    · have same : (fun c : Char => c != '@') ∘ (fun b : Std.U8 => Char.ofNat b.val) = (· != 64#u8) := by
        funext b
        have : (Char.ofNat b.val = '@') ↔ b = 64#u8 := char_is b 64#u8
        rw [Bool.eq_iff_iff]
        simp only [Function.comp,bne_iff_ne,ne_eq,this]
      rw [← Except.ok.inj is,p3 rfl,stripped_,spelled,from_text,List.takeWhile_map,same]
    · obtain ⟨u,third⟩ := p4 rfl
      obtain ⟨cut3,none3⟩ := cut_exact third
      rw [cut3,List.map_append,List.map_cons,z,PeLink.pieces_cons (zero _ none3),text_named] at is
      have more : PeLink.pieces ⟨(u.val.map raw).toArray⟩ ≠ [] := by
        unfold PeLink.pieces
        simp
      rw [ite_eq_left (by
        have := List.length_pos_iff.mpr more
        rw [List.length_cons]; omega)] at is
      exact (Except.ok.inj is).symm
    · cases is

#print axioms cut_exact
#print axioms import_exact
end ShortImport
