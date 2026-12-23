import Straight
import LoopRounds
import RelocScanX8664Classes

/-! The class of each x86-64 relocation type in a position-dependent
executable, which decides how the scan treats it. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64_classes
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Scan.Classes

abbrev Row := Std.Array Std.U8 256#usize

/-- The class of a relocation type. -/
def look (a : Row) (r : Nat) : Nat := ((a.val[r]?).getD 0#u8).val

theorem put (a : Row) (i : Std.Usize) (v : Std.U8) (lt : i.val < 256) :
    ∃ b, Array.update a i v = ok b ∧ ∀ r, look b r = if r = i.val then v.val else look a r := by
  obtain ⟨b,run,is⟩ := Straight.result (Array.update_spec a i v (by simpa using lt))
  refine ⟨b,run,fun r => ?_⟩
  subst is
  have size : a.val.length = 256 := a.property
  by_cases h : r = i.val
  · subst h
    simp [look,size,lt]
  · simp [look,h,List.getElem?_set_ne (Ne.symm h)]

/-- A loop that gives the class `v` to each type in a table. -/
theorem fill (full : Std.Array Std.U32 21#usize) (small : ∀ x ∈ full.val, x.val < 256) (v : Std.U8)
    (body : Row × Std.Usize → Result (ControlFlow (Row × Std.Usize) Row))
    (round : ∀ a b index next x, index.val < 21 → Array.index_usize full index = ok x →
      Array.update a (UScalar.cast .Usize x) v = ok b → index + 1#usize = ok next → Std.Usize.wrapping_add index 1#usize = next →
        body (a,index) = ok (.cont (b,next)))
    (stop : ∀ a index, ¬index.val < 21 → body (a,index) = ok (.done a)) (n : Nat) : ∀ (a : Row) (index : Std.Usize), index.val + n = 21 →
      ∃ b, loop body (a,index) = ok b ∧
        ∀ r, look b r = if r ∈ (full.val.drop index.val).map (·.val) then v.val else look a r := by
  have len : full.val.length = 21 := full.property
  induction n with
  | zero =>
    intro a index at_
    refine ⟨a,LoopRounds.last (stop a index (by omega)),fun r => ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro a index at_
    have lt : index.val < full.val.length := by omega
    obtain ⟨x,read,was⟩ := Straight.result (Array.index_usize_spec full index lt)
    have fits : x.val < 256 := by rw [was]; exact small _ (List.getElem_mem lt)
    have cast : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; rcases this with h | h <;> simp only [UScalarTy.numBits,h] <;> omega)
    obtain ⟨b,wrote,after⟩ := put a (UScalar.cast .Usize x) v (by omega)
    obtain ⟨next,add,add',val⟩ := Straight.plusSize index 1#usize (by change index.val + 1 ≤ _; have := full.property; scalar_tac)
    have val : next.val = index.val + 1 := val
    obtain ⟨out,run,final⟩ := ih b next (by omega)
    refine ⟨out,(LoopRounds.more (round a b index next x (by omega) read wrote add add')).trans run,?_⟩
    intro r
    rw [final,after,cast,val]
    have head : (full.val.drop index.val).map (·.val) = x.val :: (full.val.drop (index.val + 1)).map (·.val) := by
      rw [List.drop_eq_getElem_cons lt,List.map_cons,was]
    simp only [head,List.mem_cons]
    by_cases h : r = x.val <;> by_cases k : r ∈ (full.val.drop (index.val + 1)).map (·.val) <;> simp only [h,k,ite_true,ite_false,true_or,or_true,or_self,ite_self]

/-- What the class says about a type: the bits RC_KNOWN, RC_ABS64 and RC_FULL and the kind. -/
def spec (r : Nat) : Nat :=
  if r ∈ [3,27,28,30,9,41,42,22,19,20,34,35,43,44,45,46,47,48,49,50,51] then 1 + 8   -- GOT slots and TLS
  else if r = 1 then 1 + 2 + 16 * 6                                                -- absolute words
  else if r = 10 ∨ r = 11 then 1 + 16 * 6
  else if r ∈ [2,24,13,15,26,29,25,12,14] then 1 + 16 * 1                          -- direct
  else if r = 4 ∨ r = 31 then 1 + 16 * 3                                           -- calls
  else if r ∈ [21,17,23,18] then 1 + 16 * 4                                        -- offsets in the TLS block
  else if r = 32 ∨ r = 33 then 1 + 16 * 7                                          -- sizes
  else if r = 0 then 1 else 0

private theorem known : RC_KNOWN = ok 1#u8 := by simp only [RC_KNOWN]; rw [Straight.shl _ _ (by decide)]; rfl
private theorem abs64 : RC_ABS64 = ok 2#u8 := by simp only [RC_ABS64]; rw [Straight.shl _ _ (by decide)]; rfl
private theorem pieAbs : RC_PIE_ABS = ok 4#u8 := by simp only [RC_PIE_ABS]; rw [Straight.shl _ _ (by decide)]; rfl
private theorem symbol : RC_SYMBOL = ok 128#u8 := by simp only [RC_SYMBOL]; rw [Straight.shl _ _ (by decide)]; rfl

/-- The place of a kind in the class. -/
private theorem shifted (k v : Std.U8) (h : (⟨k.bv <<< 4⟩ : Std.U8) = v) : k <<< RK_SHIFT = ok v := by
  simp only [RK_SHIFT]
  change UScalar.shiftLeft k 4 = _
  simp only [UScalar.shiftLeft,show 4 < UScalarTy.U8.numBits by decide,ite_true]
  exact congrArg ok h

/-- The same without overflow checks. -/
private theorem shifted' (k v : Std.U8) (h : (⟨k.bv <<< 4⟩ : Std.U8) = v) : Std.U8.wrapping_shl k (UScalar.cast .U32 RK_SHIFT) = v := by
  rw [← h]
  simp only [RK_SHIFT]
  exact (UScalar.eq_equiv_bv_eq _ _).mpr rfl

private theorem everything : RC_FULL = ok 8#u8 := by simp only [RC_FULL]; rw [Straight.shl _ _ (by decide)]; rfl

private theorem step {a : Row} {i : Std.U32} {v : Std.U8} {f : Row → Result Row} {P : Row → Prop} (n : Nat) (is : i.val = n)
    (lt : n < 256) (h : ∀ b : Row, (∀ r, look b r = if r = n then v.val else look a r) → ∃ t, f b = ok t ∧ P t) :
    ∃ t, (Array.update a (UScalar.cast .Usize i) v >>= f) = ok t ∧ P t := by
  have same : (UScalar.cast .Usize i : Std.Usize).val = n := by
    rw [UScalar.cast_val_eq,is]
    exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; rcases this with h | h <;> simp only [UScalarTy.numBits,h] <;> omega)
  obtain ⟨b,run,l⟩ := put a (UScalar.cast .Usize i) v (by omega)
  rw [run]
  rw [same] at l
  simpa only [bind_tc_ok] using h b l

open bald_elf_types in
/-- The number of a relocation type. -/
macro "number" : tactic => `(tactic| (simp only [R_X86_64_NONE,R_X86_64_64,R_X86_64_PC32,R_X86_64_PLT32,R_X86_64_PC64,
  R_X86_64_PC16,R_X86_64_PC8,R_X86_64_GOTPC32,R_X86_64_GOTPC64,R_X86_64_GOTOFF64,R_X86_64_PLTOFF64,R_X86_64_32,R_X86_64_32S,
  R_X86_64_16,R_X86_64_8,R_X86_64_DTPOFF32,R_X86_64_DTPOFF64,R_X86_64_TPOFF32,R_X86_64_TPOFF64,R_X86_64_SIZE32,R_X86_64_SIZE64]; rfl))

open bald_elf_types in
/-- The types that may need a slot or a rewrite. -/
def slots : Std.Array Std.U32 21#usize := Std.Array.make 21#usize [R_X86_64_GOT32,R_X86_64_GOT64,R_X86_64_GOTPCREL64,
  R_X86_64_GOTPLT64,R_X86_64_GOTPCREL,R_X86_64_GOTPCRELX,R_X86_64_REX_GOTPCRELX,R_X86_64_GOTTPOFF,R_X86_64_TLSGD,
  R_X86_64_TLSLD,R_X86_64_GOTPC32_TLSDESC,R_X86_64_TLSDESC_CALL,R_X86_64_CODE_4_GOTPCRELX,R_X86_64_CODE_4_GOTTPOFF,
  R_X86_64_CODE_4_GOTPC32_TLSDESC,R_X86_64_CODE_5_GOTPCRELX,R_X86_64_CODE_5_GOTTPOFF,R_X86_64_CODE_5_GOTPC32_TLSDESC,
  R_X86_64_CODE_6_GOTPCRELX,R_X86_64_CODE_6_GOTTPOFF,R_X86_64_CODE_6_GOTPC32_TLSDESC]

open bald_elf_types in
theorem slot_numbers : slots.val.map (·.val) = [3,27,28,30,9,41,42,22,19,20,34,35,43,44,45,46,47,48,49,50,51] := by
  simp only [slots,Std.Array.make,R_X86_64_GOT32,R_X86_64_GOT64,R_X86_64_GOTPCREL64,
    R_X86_64_GOTPLT64,R_X86_64_GOTPCREL,R_X86_64_GOTPCRELX,R_X86_64_REX_GOTPCRELX,R_X86_64_GOTTPOFF,R_X86_64_TLSGD,
    R_X86_64_TLSLD,R_X86_64_GOTPC32_TLSDESC,R_X86_64_TLSDESC_CALL,R_X86_64_CODE_4_GOTPCRELX,R_X86_64_CODE_4_GOTTPOFF,
    R_X86_64_CODE_4_GOTPC32_TLSDESC,R_X86_64_CODE_5_GOTPCRELX,R_X86_64_CODE_5_GOTTPOFF,R_X86_64_CODE_5_GOTPC32_TLSDESC,
    R_X86_64_CODE_6_GOTPCRELX,R_X86_64_CODE_6_GOTTPOFF,R_X86_64_CODE_6_GOTPC32_TLSDESC]
  rfl

private theorem small : ∀ x ∈ slots.val, x.val < 256 := by
  intro x mem
  have := List.mem_map_of_mem (f := fun x : Std.U32 => x.val) mem
  rw [slot_numbers] at this
  simp only [List.mem_cons,List.not_mem_nil,or_false] at this
  omega

/-- The loop over those types. Overflow checks compute the shift before it. -/
def filling (symbols : Bool) (a : Row) : Result Row := by
  first
  | exact build_rclass_loop 1#u8 0#u8 symbols a slots 0#usize
  | exact build_rclass_loop 1#u8 symbols a slots 0#usize

theorem filled (symbols : Bool) (a : Row) : ∃ t, filling symbols a = ok t ∧
    ∀ r, look t r = if r ∈ slots.val.map (·.val) then (if symbols then 137 else 9) else look a r := by
  have none_ : Std.U8.wrapping_shl RK_NONE (UScalar.cast .U32 RK_SHIFT) = 0#u8 := shifted' _ _ (by simp only [RK_NONE]; rfl)
  obtain ⟨t,run,l⟩ := fill slots small (if symbols then 137#u8 else 9#u8) (by
      first
      | exact fun p => build_rclass_loop.body 1#u8 0#u8 symbols slots p.1 p.2
      | exact fun p => build_rclass_loop.body 1#u8 symbols slots p.1 p.2) (by
    intro a b index next x lt read wrote add add'
    have more : index < Slice.len (Array.to_slice slots) := by simpa [Array.to_slice] using lt
    cases symbols
    · simp only [Bool.false_eq_true,ite_false] at wrote
      simp only [build_rclass_loop.body,lift,bind_ok,bind_tc_ok,more,ite_true,Bool.false_eq_true,ite_false,everything,none_,
        show ((8#u8 ||| 1#u8) ||| 0#u8 ||| 0#u8 : Std.U8) = 9#u8 by decide,read,wrote,add,add']
    · simp only [ite_true] at wrote
      simp only [build_rclass_loop.body,lift,bind_ok,bind_tc_ok,more,ite_true,everything,symbol,none_,
        show ((8#u8 ||| 1#u8) ||| 0#u8 ||| 128#u8 : Std.U8) = 137#u8 by decide,read,wrote,add,add']) (by
    intro a index lt
    have : ¬index < Slice.len (Array.to_slice slots) := by simpa [Array.to_slice] using lt
    simp only [build_rclass_loop.body,lift,bind_ok,bind_tc_ok,this,ite_false]) 21 a 0#usize rfl
  refine ⟨t,run,fun r => ?_⟩
  rw [l r]
  cases symbols <;> rfl

set_option maxRecDepth 8192 in
/-- Without position independence no type has a special case. -/
theorem static_class (symbols absolute : Bool) : ∃ t, build_rclass false false symbols false absolute = ok t ∧
    ∀ r, look t r = spec r + if spec r ≠ 0 ∧ symbols then 128 else 0 := by
  have none_ : RK_NONE <<< RK_SHIFT = ok 0#u8 := shifted _ _ (by simp only [RK_NONE]; rfl)
  have none_' : Std.U8.wrapping_shl RK_NONE (UScalar.cast .U32 RK_SHIFT) = 0#u8 := shifted' _ _ (by simp only [RK_NONE]; rfl)
  have direct : RK_DIRECT <<< RK_SHIFT = ok 16#u8 := shifted _ _ (by simp only [RK_DIRECT]; rfl)
  have direct' : Std.U8.wrapping_shl RK_DIRECT (UScalar.cast .U32 RK_SHIFT) = 16#u8 := shifted' _ _ (by simp only [RK_DIRECT]; rfl)
  have call : RK_PLTCALL <<< RK_SHIFT = ok 48#u8 := shifted _ _ (by simp only [RK_PLTCALL]; rfl)
  have call' : Std.U8.wrapping_shl RK_PLTCALL (UScalar.cast .U32 RK_SHIFT) = 48#u8 := shifted' _ _ (by simp only [RK_PLTCALL]; rfl)
  have tls : RK_TLSERR <<< RK_SHIFT = ok 64#u8 := shifted _ _ (by simp only [RK_TLSERR]; rfl)
  have tls' : Std.U8.wrapping_shl RK_TLSERR (UScalar.cast .U32 RK_SHIFT) = 64#u8 := shifted' _ _ (by simp only [RK_TLSERR]; rfl)
  have word : RK_ABSDIRECT <<< RK_SHIFT = ok 96#u8 := shifted _ _ (by simp only [RK_ABSDIRECT]; rfl)
  have word' : Std.U8.wrapping_shl RK_ABSDIRECT (UScalar.cast .U32 RK_SHIFT) = 96#u8 := shifted' _ _ (by simp only [RK_ABSDIRECT]; rfl)
  have length : RK_SIZE <<< RK_SHIFT = ok 112#u8 := shifted _ _ (by simp only [RK_SIZE]; rfl)
  have length' : Std.U8.wrapping_shl RK_SIZE (UScalar.cast .U32 RK_SHIFT) = 112#u8 := shifted' _ _ (by simp only [RK_SIZE]; rfl)
  have start : ∀ r, look (Array.repeat 256#usize 0#u8) r = 0 := by
    intro r
    change (((List.replicate 256 0#u8)[r]?).getD 0#u8).val = 0
    rw [List.getElem?_replicate]
    split <;> rfl
  unfold build_rclass
  dsimp only
  cases symbols
  · simp only [known,abs64,pieAbs,none_,direct,call,tls,word,length,none_',direct',call',tls',word',length',symbol,Bool.false_eq_true,ite_false,ite_true,Bool.and_false,Bool.false_and,
      false_and,and_false,bind_ok,bind_tc_ok,lift]
    refine step 0 (by number) (by decide) fun _ h0 => ?_
    refine step 1 (by number) (by decide) fun _ h1 => ?_
    refine step 2 (by number) (by decide) fun _ h2 => ?_
    refine step 4 (by number) (by decide) fun _ h4 => ?_
    refine step 24 (by number) (by decide) fun _ h24 => ?_
    refine step 13 (by number) (by decide) fun _ h13 => ?_
    refine step 15 (by number) (by decide) fun _ h15 => ?_
    refine step 26 (by number) (by decide) fun _ h26 => ?_
    refine step 29 (by number) (by decide) fun _ h29 => ?_
    refine step 25 (by number) (by decide) fun _ h25 => ?_
    refine step 31 (by number) (by decide) fun _ h31 => ?_
    refine step 10 (by number) (by decide) fun _ h10 => ?_
    refine step 11 (by number) (by decide) fun _ h11 => ?_
    refine step 12 (by number) (by decide) fun _ h12 => ?_
    refine step 14 (by number) (by decide) fun _ h14 => ?_
    refine step 21 (by number) (by decide) fun _ h21 => ?_
    refine step 17 (by number) (by decide) fun _ h17 => ?_
    refine step 23 (by number) (by decide) fun _ h23 => ?_
    refine step 18 (by number) (by decide) fun _ h18 => ?_
    refine step 32 (by number) (by decide) fun _ h32 => ?_
    refine step 33 (by number) (by decide) fun _ h33 => ?_
    obtain ⟨t,run,l⟩ := filled false _
    refine ⟨t,by unfold filling at run; rw [slots] at run; rw [run]; simp only [bind_ok,bind_tc_ok],fun r => ?_⟩
    rw [l,h33,h32,h18,h23,h17,h21,h14,h12,h11,h10,h31,h25,h29,h26,h15,h13,h24,h4,h2,h1,h0,start]
    simp only [slot_numbers,Bool.false_eq_true,ite_false,ite_true]
    by_cases low : r < 64
    · interval_cases r <;> rfl
    · have ne (k : Nat) (h : k < 64) : ¬r = k := by omega
      unfold spec
      simp only [List.mem_cons,List.not_mem_nil,or_false,ne 0 (by decide),ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
        ne 4 (by decide),ne 9 (by decide),ne 10 (by decide),ne 11 (by decide),ne 12 (by decide),ne 13 (by decide),
        ne 14 (by decide),ne 15 (by decide),ne 17 (by decide),ne 18 (by decide),ne 19 (by decide),ne 20 (by decide),
        ne 21 (by decide),ne 22 (by decide),ne 23 (by decide),ne 24 (by decide),ne 25 (by decide),ne 26 (by decide),
        ne 27 (by decide),ne 28 (by decide),ne 29 (by decide),ne 30 (by decide),ne 31 (by decide),ne 32 (by decide),
        ne 33 (by decide),ne 34 (by decide),ne 35 (by decide),ne 41 (by decide),ne 42 (by decide),ne 43 (by decide),
        ne 44 (by decide),ne 45 (by decide),ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 49 (by decide),
        ne 50 (by decide),ne 51 (by decide),or_self,ite_false,ne_eq,not_true_eq_false,false_and]
  · simp only [known,abs64,pieAbs,none_,direct,call,tls,word,length,none_',direct',call',tls',word',length',symbol,Bool.false_eq_true,ite_false,ite_true,Bool.and_false,Bool.false_and,
      false_and,and_false,bind_ok,bind_tc_ok,lift]
    refine step 0 (by number) (by decide) fun _ h0 => ?_
    refine step 1 (by number) (by decide) fun _ h1 => ?_
    refine step 2 (by number) (by decide) fun _ h2 => ?_
    refine step 4 (by number) (by decide) fun _ h4 => ?_
    refine step 24 (by number) (by decide) fun _ h24 => ?_
    refine step 13 (by number) (by decide) fun _ h13 => ?_
    refine step 15 (by number) (by decide) fun _ h15 => ?_
    refine step 26 (by number) (by decide) fun _ h26 => ?_
    refine step 29 (by number) (by decide) fun _ h29 => ?_
    refine step 25 (by number) (by decide) fun _ h25 => ?_
    refine step 31 (by number) (by decide) fun _ h31 => ?_
    refine step 10 (by number) (by decide) fun _ h10 => ?_
    refine step 11 (by number) (by decide) fun _ h11 => ?_
    refine step 12 (by number) (by decide) fun _ h12 => ?_
    refine step 14 (by number) (by decide) fun _ h14 => ?_
    refine step 21 (by number) (by decide) fun _ h21 => ?_
    refine step 17 (by number) (by decide) fun _ h17 => ?_
    refine step 23 (by number) (by decide) fun _ h23 => ?_
    refine step 18 (by number) (by decide) fun _ h18 => ?_
    refine step 32 (by number) (by decide) fun _ h32 => ?_
    refine step 33 (by number) (by decide) fun _ h33 => ?_
    obtain ⟨t,run,l⟩ := filled true _
    refine ⟨t,by unfold filling at run; rw [slots] at run; rw [run]; simp only [bind_ok,bind_tc_ok],fun r => ?_⟩
    rw [l,h33,h32,h18,h23,h17,h21,h14,h12,h11,h10,h31,h25,h29,h26,h15,h13,h24,h4,h2,h1,h0,start]
    simp only [slot_numbers,Bool.false_eq_true,ite_false,ite_true]
    by_cases low : r < 64
    · interval_cases r <;> rfl
    · have ne (k : Nat) (h : k < 64) : ¬r = k := by omega
      unfold spec
      simp only [List.mem_cons,List.not_mem_nil,or_false,ne 0 (by decide),ne 1 (by decide),ne 2 (by decide),ne 3 (by decide),
        ne 4 (by decide),ne 9 (by decide),ne 10 (by decide),ne 11 (by decide),ne 12 (by decide),ne 13 (by decide),
        ne 14 (by decide),ne 15 (by decide),ne 17 (by decide),ne 18 (by decide),ne 19 (by decide),ne 20 (by decide),
        ne 21 (by decide),ne 22 (by decide),ne 23 (by decide),ne 24 (by decide),ne 25 (by decide),ne 26 (by decide),
        ne 27 (by decide),ne 28 (by decide),ne 29 (by decide),ne 30 (by decide),ne 31 (by decide),ne 32 (by decide),
        ne 33 (by decide),ne 34 (by decide),ne 35 (by decide),ne 41 (by decide),ne 42 (by decide),ne 43 (by decide),
        ne 44 (by decide),ne 45 (by decide),ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 49 (by decide),
        ne 50 (by decide),ne 51 (by decide),or_self,ite_false,ne_eq,not_true_eq_false,false_and]

#print axioms static_class

/-! The table of a link. -/

private theorem go {a : Row} {i : Std.U32} {v : Std.U8} {f : Row → Result Row} (n : Nat) (is : i.val = n) (lt : n < 256)
    (h : ∀ b, ∃ t, f b = ok t) : ∃ t, (Array.update a (UScalar.cast .Usize i) v >>= f) = ok t := by
  obtain ⟨t,run,_⟩ := step (P := fun _ => True) (a := a) (v := v) n is lt (fun b _ => (h b).elim fun t e => ⟨t,e,trivial⟩)
  exact ⟨t,run⟩

private theorem choose_ {α : Type} (c : Bool) (a b : α) : (if c = true then ok a else ok b : Result α) = ok (if c = true then a else b) := by
  cases c <;> rfl

private theorem kind (k : Std.U8) : k <<< RK_SHIFT = ok ⟨k.bv <<< 4⟩ := shifted k _ rfl

private theorem after {α β : Type} {x : Result α} {f : α → Result β} (h : ∃ a, x = ok a) (g : ∀ a, ∃ b, f a = ok b) :
    ∃ b, (x >>= f) = ok b := by
  obtain ⟨a,rfl⟩ := h
  simpa only [bind_ok,bind_tc_ok] using g a

private theorem filling_ (symbols : Bool) (a : Row) : ∃ t, filling symbols a = ok t :=
  (filled symbols a).elim fun t h => ⟨t,h.1⟩

set_option maxRecDepth 8192 in
/-- The table has a class for every combination of options. -/
theorem every_class (pie shared symbols noOverflow absolute : Bool) :
    ∃ t, build_rclass pie shared symbols noOverflow absolute = ok t := by
  unfold build_rclass
  simp only [known,abs64,pieAbs,everything,symbol,kind,choose_,bind_ok,bind_tc_ok,lift]
  refine go 0 (by number) (by decide) fun _ => ?_
  refine go 1 (by number) (by decide) fun _ => ?_
  refine go 2 (by number) (by decide) fun _ => ?_
  refine go 4 (by number) (by decide) fun _ => ?_
  refine go 24 (by number) (by decide) fun _ => ?_
  refine go 13 (by number) (by decide) fun _ => ?_
  refine go 15 (by number) (by decide) fun _ => ?_
  refine go 26 (by number) (by decide) fun _ => ?_
  refine go 29 (by number) (by decide) fun _ => ?_
  refine go 25 (by number) (by decide) fun _ => ?_
  refine go 31 (by number) (by decide) fun _ => ?_
  refine go 10 (by number) (by decide) fun _ => ?_
  refine go 11 (by number) (by decide) fun _ => ?_
  refine go 12 (by number) (by decide) fun _ => ?_
  refine go 14 (by number) (by decide) fun _ => ?_
  refine go 21 (by number) (by decide) fun _ => ?_
  refine go 17 (by number) (by decide) fun _ => ?_
  refine go 23 (by number) (by decide) fun _ => ?_
  refine go 18 (by number) (by decide) fun _ => ?_
  refine go 32 (by number) (by decide) fun _ => ?_
  refine go 33 (by number) (by decide) fun _ => ?_
  have none_ : (⟨RK_NONE.bv <<< 4⟩ : Std.U8) = 0#u8 := by simp only [RK_NONE]; rfl
  have none_' : Std.U8.wrapping_shl RK_NONE (UScalar.cast .U32 RK_SHIFT) = 0#u8 := shifted' _ _ (by simp only [RK_NONE]; rfl)
  try rw [none_]
  try rw [none_']
  refine after (filling_ symbols _) fun a => ?_
  split
  swap
  · exact ⟨_,rfl⟩
  split
  swap
  · exact ⟨_,rfl⟩
  have at_ : (UScalar.cast .Usize bald_elf_types.R_X86_64_32 : Std.Usize).val = 10 := by
    rw [UScalar.cast_val_eq]
    simp only [bald_elf_types.R_X86_64_32]
    exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; rcases this with h | h <;> simp only [UScalarTy.numBits,h] <;> decide)
  obtain ⟨c,rc,_⟩ := Straight.result (Array.index_usize_spec a (UScalar.cast .Usize bald_elf_types.R_X86_64_32) (by rw [at_]; simp))
  refine after ⟨c,rc⟩ fun c => ?_
  refine go 10 (by number) (by decide) fun b => ?_
  have eleven : (UScalar.cast .Usize bald_elf_types.R_X86_64_32S : Std.Usize).val = 11 := by
    rw [UScalar.cast_val_eq]
    simp only [bald_elf_types.R_X86_64_32S]
    exact Nat.mod_eq_of_lt (by have := System.Platform.numBits_eq; rcases this with h | h <;> simp only [UScalarTy.numBits,h] <;> decide)
  obtain ⟨t,rt,_⟩ := put b (UScalar.cast .Usize bald_elf_types.R_X86_64_32S) _ (by rw [eleven]; decide)
  exact ⟨t,rt⟩

/-- The options that belong to a number. -/
def ofNumber (n : Nat) : Result Row :=
  build_rclass (n &&& 16 != 0) (n &&& 8 != 0) (n &&& 4 != 0) (n &&& 2 != 0) (n &&& 1 != 0)

/-- Row `n` of the table has the classes for number `n`. -/
theorem tables_exact : ∃ t, RCLASS = ok t ∧ ∀ n < 32, ∃ row, t.val[n]? = some row ∧ ofNumber n = ok row := by
  suffices go : ∀ k, ∀ (i : Std.Usize) (a : Std.Array Row 32#usize), i.val + k = 32 →
      (∀ n < i.val, ∃ row, a.val[n]? = some row ∧ ofNumber n = ok row) →
        ∃ t, tables_loop false a i = ok t ∧ ∀ n < 32, ∃ row, t.val[n]? = some row ∧ ofNumber n = ok row by
    unfold RCLASS tables
    exact go 32 0#usize _ rfl (fun n h => absurd h (Nat.not_lt_zero n))
  intro k
  induction k with
  | zero =>
    intro i a at_ done_
    have over : ¬i < Slice.len (Array.to_slice a) := by
      have : (Slice.len (Array.to_slice a)).val = 32 := by simp [Array.to_slice]
      change ¬i.val < _; omega
    refine ⟨a,?_,fun n h => done_ n (by omega)⟩
    unfold tables_loop
    refine LoopRounds.last ?_
    simp only [tables_loop.body,over,ite_false,lift,bind_ok,bind_tc_ok]
  | succ k ih =>
    intro i a at_ done_
    have size : (Slice.len (Array.to_slice a)).val = 32 := by simp [Array.to_slice]
    have more : i < Slice.len (Array.to_slice a) := by change i.val < _; omega
    have len : a.val.length = 32 := a.property
    obtain ⟨row,made⟩ := every_class (i.val &&& 16 != 0) (i.val &&& 8 != 0) (i.val &&& 4 != 0) (i.val &&& 2 != 0) (i.val &&& 1 != 0)
    have bit (m : Std.Usize) : (i &&& m != 0#usize) = (i.val &&& m.val != 0) := by
      rw [← UScalar.val_and]
      by_cases h : i &&& m = 0#usize
      · rw [h]; rfl
      · have : ¬(i &&& m).val = 0 := fun e => h (UScalar.eq_of_val_eq e)
        rw [(bne_iff_ne (a := i &&& m)).mpr h,(bne_iff_ne (a := (i &&& m).val)).mpr this]
    obtain ⟨b,wrote,is⟩ := Straight.result (Array.update_spec a i row (by change i.val < a.val.length; omega))
    obtain ⟨j,add,add',vj⟩ := Straight.plusSize i 1#usize (by change i.val + 1 ≤ _; scalar_tac)
    replace vj : j.val = i.val + 1 := vj
    have rows : ∀ n < j.val, ∃ row, b.val[n]? = some row ∧ ofNumber n = ok row := by
      intro n lt
      rw [is]
      by_cases h : n = i.val
      · subst h
        exact ⟨row,by simp [len,show i.val < 32 by omega],made⟩
      · obtain ⟨r,x,y⟩ := done_ n (by omega)
        exact ⟨r,by simp [List.getElem?_set_ne (Ne.symm h),x],y⟩
    obtain ⟨t,run,final⟩ := ih j b (by omega) rows
    refine ⟨t,?_,final⟩
    unfold tables_loop at run ⊢
    refine (LoopRounds.more ?_).trans run
    have made' : build_rclass (i &&& 16#usize != 0#usize) (i &&& 8#usize != 0#usize) (i &&& 4#usize != 0#usize) (i &&& 2#usize != 0#usize)
        (i &&& 1#usize != 0#usize) = ok row := by rw [bit,bit,bit,bit,bit]; exact made
    simp only [tables_loop.body,more,ite_true,made',wrote,add,add',lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

/-- The number of a combination of options. -/
def number_ (pie shared symbols noOverflow absolute : Bool) : Nat :=
  (((((if pie then 16 else 0) + if shared then 8 else 0) + if symbols then 4 else 0) + if noOverflow then 2 else 0) + if absolute then 1 else 0)

theorem numbered : ∀ a b c d e : Bool, number_ a b c d e < 32 ∧ (number_ a b c d e &&& 16 != 0) = a ∧ (number_ a b c d e &&& 8 != 0) = b ∧
    (number_ a b c d e &&& 4 != 0) = c ∧ (number_ a b c d e &&& 2 != 0) = d ∧ (number_ a b c d e &&& 1 != 0) = e := by decide

/-- A link gets the classes for its options. -/
theorem classes_exact (link : Link) (wide : link.x32 = false) : ∃ t, Link.classes link = ok t ∧
    build_rclass link.pie link.shared link.symbols link.no_overflow link.absolute = ok t := by
  obtain ⟨all,run,rows⟩ := tables_exact
  obtain ⟨x32,pie,shared,symbols,over,absolute⟩ := link
  replace wide : x32 = false := wide
  subst wide
  obtain ⟨small,p,s,y,o,a⟩ := numbered pie shared symbols over absolute
  obtain ⟨row,is,made⟩ := rows _ small
  refine ⟨row,?_,?_⟩
  swap
  · rw [← made,ofNumber,p,s,y,o,a]
  have size : all.val.length = 32 := all.property
  have value (c : Bool) (m : Std.Usize) : (if c = true then m else 0#usize : Std.Usize).val = if c = true then m.val else 0 := by cases c <;> rfl
  have most (c : Bool) (m : Nat) : (if c = true then m else 0) ≤ m := by cases c <;> simp
  have h16 := most pie 16; have h8 := most shared 8; have h4 := most symbols 4; have h2 := most over 2; have h1 := most absolute 1
  have v16 : (if pie = true then 16#usize else 0#usize : Std.Usize).val = if pie = true then 16 else 0 := value _ _
  have v8 : (if shared = true then 8#usize else 0#usize : Std.Usize).val = if shared = true then 8 else 0 := value _ _
  have v4 : (if symbols = true then 4#usize else 0#usize : Std.Usize).val = if symbols = true then 4 else 0 := value _ _
  have v2 : (if over = true then 2#usize else 0#usize : Std.Usize).val = if over = true then 2 else 0 := value _ _
  have v1 : (if absolute = true then 1#usize else 0#usize : Std.Usize).val = if absolute = true then 1 else 0 := value _ _
  have plus (x y : Std.Usize) (h : x.val + y.val ≤ 31) : ∃ z, x + y = ok z ∧ Std.Usize.wrapping_add x y = z ∧ z.val = x.val + y.val :=
    Straight.plusSize x y (by scalar_tac)
  obtain ⟨a1,r1,w1,e1⟩ := plus (if pie = true then 16#usize else 0#usize) (if shared = true then 8#usize else 0#usize) (by omega)
  obtain ⟨a2,r2,w2,e2⟩ := plus a1 (if symbols = true then 4#usize else 0#usize) (by omega)
  obtain ⟨a3,r3,w3,e3⟩ := plus a2 (if over = true then 2#usize else 0#usize) (by omega)
  obtain ⟨a4,r4,w4,e4⟩ := plus a3 (if absolute = true then 1#usize else 0#usize) (by omega)
  have at_ : a4.val = number_ pie shared symbols over absolute := by unfold number_; omega
  obtain ⟨x,rx,vx⟩ := Straight.result (Array.index_usize_spec all a4 (by change a4.val < all.val.length; omega))
  have same : x = row := by
    have here := List.getElem?_eq_getElem (l := all.val) (i := a4.val) (by omega)
    rw [← vx] at here
    exact Option.some.inj (here.symm.trans ((congrArg (all.val[·]?) at_).trans is))
  unfold Link.classes
  simp only [Link.classes.closure.Insts.CoreOpsFunctionFnPairBoolUsizeUsize.call,uncurry,Bool.false_eq_true,ite_false,run,choose_,bind_ok,bind_tc_ok,
    lift,r1,w1,r2,w2,r3,w3,r4,w4,rx,same]

#print axioms classes_exact
end Scan.Classes
