import ArgsPeHeader
import PePadding
import WordText
import PeLinkHeadings

/-! lld-link's options about the headers: each does to Bald's settings what it does to those of the Lean linker. -/
open Aeneas Aeneas.Std Result bald_args_pe_header
open PeLink.Meaning (Headings)
open PeLink.Link (fields release inBase)
open WordText (Spells)
namespace PeOptions
set_option linter.unusedSimpArgs false

abbrev Pe := bald_args_pe_header.bald_args_pe.PeArgs
abbrev Errors := bald_args_pe_header.bald_args_state.pe_sizes.SizeErrors

/-! ### Numbers -/

/-- A number that the Lean linker reads is read with C's prefixes by LLVM too. -/
theorem number_same {w : String} {n : Nat} (h : PeLink.Link.number w = .ok n) :
    (∀ c ∈ w.toList, c.toNat < 128) ∧ PePadding.number (w.toList.map Char.toNat) = some n := by
  unfold PeLink.Link.number at h
  dsimp only at h
  split at h
  case h_2 => cases h
  rename_i m found
  cases h
  have ten (cs : List Char) (h : inBase 10 cs = some n) (short : CliDriver.radix (cs.map Char.toNat) = (10,cs.map Char.toNat)) :
      (∀ c ∈ cs, c.toNat < 128) ∧ PePadding.number (cs.map Char.toNat) = some n := by
    obtain ⟨full,small,is⟩ := WordText.inBase_value (by decide) h
    exact ⟨small,by simp [PePadding.number,short,full,is]⟩
  have hex (x : Char) (cs : List Char) (is : x = 'x' ∨ x = 'X') (h : inBase 16 cs = some n) :
      (∀ c ∈ '0' :: x :: cs, c.toNat < 128) ∧ PePadding.number (('0' :: x :: cs).map Char.toNat) = some n := by
    obtain ⟨full,small,val⟩ := WordText.inBase_value (by decide) h
    refine ⟨?_,?_⟩
    · simp only [List.forall_mem_cons]
      exact ⟨by decide,by rcases is with rfl | rfl <;> decide,small⟩
    · have : (CliDriver.radix (('0' :: x :: cs).map Char.toNat)) = (16,cs.map Char.toNat) := by
        rcases is with rfl | rfl <;> simp [CliDriver.radix]
      rw [PePadding.number,this]
      simp [full,val]
  split at found
  · rename_i cs e; rw [e]; exact hex _ cs (.inl rfl) found
  · rename_i cs e; rw [e]; exact hex _ cs (.inr rfl) found
  · rename_i c cs nx nX e
    rw [e]
    obtain ⟨_,small,val⟩ := WordText.inBase_value (by decide) found
    have digit : core.num.radix.digit c.toNat < 8 := by
      rw [List.map_cons,core.num.radix.value] at val
      split at val
      · assumption
      · cases val
    refine ⟨by simp only [List.forall_mem_cons] at small ⊢; exact ⟨by decide,small⟩,?_⟩
    have no (k : Nat) (big : ¬ core.num.radix.digit k < 8) : c.toNat ≠ k := fun e => big (e ▸ digit)
    have : CliDriver.radix (('0' :: c :: cs).map Char.toNat) = (8,(c :: cs).map Char.toNat) := by
      simp [CliDriver.radix,no 120 (by decide),no 88 (by decide),no 98 (by decide),no 66 (by decide),no 111 (by decide)]
    rw [PePadding.number,this]
    simpa using val
  · rename_i a b c
    refine ten _ found ?_
    match e : w.toList with
    | [] => rfl
    | [d] => rfl
    | d :: f :: cs =>
      have : d.toNat ≠ 48 := by
        intro z
        have : d = '0' := Char.toNat_inj.mp z
        exact c f cs (by rw [e,this])
      simp [CliDriver.radix,this]

/-- Bald reads such a number too, if it has 64 bits. -/
theorem number_exact {a : Str} {w : String} {n : Nat} (t : Spells a w) (short : w.toByteArray.size ≤ U32.max) (h : PeLink.Link.number w = .ok n) :
    bald_args_pe_header.bald_args_pe_values.number a = ok (if fits : n < 2^64 then .Ok (UScalar.ofNatCore n fits) else .Err ()) := by
  obtain ⟨small,val⟩ := number_same h
  have lit : a = toStr w short := t.same (WordText.Spells.literal w short)
  have edges : CliNumeric.AsciiEdges a := lit ▸ CliNumeric.ascii_edges w short
  have codes := t.codes small
  by_cases fits : n < 2^64
  · obtain ⟨o,run,is⟩ := PePadding.reads a edges (UScalar.ofNatCore n fits)
    have run : bald_args_pe_header.bald_args_spelling.numbers.llvm_unsigned a 0#u32 = ok o := run
    have := is.mpr (by rw [PePadding.code,codes,val,UScalar.ofNatCore_val_eq])
    subst this
    unfold bald_args_pe_header.bald_args_pe_values.number
    simp only [run,bind_ok,bind_tc_ok,core.option.Option.ok_or_else,dite_eq_left fits]
  · obtain ⟨o,run,_⟩ := PePadding.reads a edges 0#u64
    have none_ : o = none := by
      cases o with
      | none => rfl
      | some m =>
        obtain ⟨o',run',is⟩ := PePadding.reads a edges m
        have e : some m = o' := by simpa using run.symm.trans run'
        subst e
        have := is.mp rfl
        rw [PePadding.code,codes,val] at this
        have := Option.some.inj this
        have : m.val < 2^64 := m.bv.isLt
        omega
    subst none_
    have run : bald_args_pe_header.bald_args_spelling.numbers.llvm_unsigned a 0#u32 = ok none := run
    unfold bald_args_pe_header.bald_args_pe_values.number
    simp only [run,bind_ok,bind_tc_ok,core.option.Option.ok_or_else,dite_eq_right fits]
    refine (Straight.pass (x := ()) ?_ _).trans rfl
    exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))

/-! ### Sizes -/

/-- The parts of a word are not longer. -/
private theorem shorter {w x y : String} {c : Char} (e : w.toList = x.toList ++ c :: y.toList) (short : w.toByteArray.size ≤ U32.max) :
    x.toByteArray.size ≤ U32.max ∧ y.toByteArray.size ≤ U32.max := by
  have size (s : String) : s.toByteArray.size = (s.toList.flatMap String.utf8EncodeChar).length := by
    rw [← WordText.bytes_chars,Array.length_toList]; rfl
  rw [size] at short ⊢
  rw [e,List.flatMap_append,List.length_append,List.flatMap_cons,List.length_append] at short
  rw [size]
  omega

private theorem comma : core.str.pattern.character ',' = [44#u8] := by decide +kernel
private theorem dot : core.str.pattern.character '.' = [46#u8] := by decide +kernel

/-- Neither number is too large for Bald. -/
def Small (p : Nat × Nat) : Prop := p.1 < 2^64 ∧ p.2 < 2^64

instance (p : Nat × Nat) : Decidable (Small p) := inferInstanceAs (Decidable (_ ∧ _))

private theorem empty_ (h) : Slice.val (toStr "" h) = [] := by rw [LiteralText.toStr_val]; rfl

/-- How the translation passes results on. -/
local macro "passes" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
    core.str.Str.is_empty,core.option.Option.unwrap_or,lift,empty_,$xs,*])

theorem sizes_exact {a : Str} {w : String} {p : Nat × Nat} (t : Spells a w) (short : w.toByteArray.size ≤ U32.max)
    (h : PeLink.Link.readSizes (0,0x1000) w = .ok p) :
    ∃ r, bald_args_pe_header.bald_args_pe_values.size_pair a = ok r ∧
      if Small p then ∃ x c, r = .Ok (x,c) ∧ (x.val,(core.option.Option.unwrap_or c 0x1000#u64).val) = p else r = .Err () := by
  unfold PeLink.Link.readSizes at h
  unfold bald_args_pe_header.bald_args_pe_values.size_pair bald_args_pe_header.bald_args_pe_values.numbers
  split at h
  · rename_i x parts
    obtain ⟨n,read,h⟩ := CoreLink.bind_ok.mp h
    cases h
    obtain ⟨no,rfl⟩ := WordText.fields_one parts
    have cut := (WordText.split_once t comma rfl (by decide)).1 no
    have num := number_exact t short read
    by_cases fits : n < 2^64
    · rw [dite_eq_left fits] at num
      refine ⟨.Ok (UScalar.ofNatCore n fits,none),by passes [cut,num],?_⟩
      rw [ite_eq_left (show Small (n,0x1000) from ⟨fits,by show (0x1000 : Nat) < 2^64; decide⟩)]
      exact ⟨_,_,rfl,by simp [core.option.Option.unwrap_or,UScalar.ofNatCore_val_eq]⟩
    · rw [dite_eq_right fits] at num
      exact ⟨.Err (),by passes [cut,num],by rw [ite_eq_right (show ¬Small (n,0x1000) from fun s => fits s.1)]⟩
  · rename_i x y parts
    obtain ⟨n,read1,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨m,read2,h⟩ := CoreLink.bind_ok.mp h
    cases h
    obtain ⟨e,no,_⟩ := WordText.fields_two parts
    obtain ⟨s1,s2⟩ := shorter e short
    obtain ⟨u,v,cut,tu,tv⟩ := (WordText.split_once t comma rfl (by decide)).2 _ _ e no
    rw [String.ofList_toList] at tu tv
    have num1 := number_exact tu s1 read1
    have num2 := number_exact tv s2 read2
    have full : Slice.val v ≠ [] := by
      intro z
      have : y.toByteArray.data.toList = [] := by rw [tv,z]; rfl
      have : y = "" := String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp this))
      subst this
      cases read2
    by_cases f1 : n < 2^64
    · rw [dite_eq_left f1] at num1
      by_cases f2 : m < 2^64
      · rw [dite_eq_left f2] at num2
        refine ⟨.Ok (UScalar.ofNatCore n f1,some (UScalar.ofNatCore m f2)),by passes [cut,num1,num2,full],?_⟩
        rw [ite_eq_left (show Small (n,m) from ⟨f1,f2⟩)]
        exact ⟨_,_,rfl,by simp [core.option.Option.unwrap_or,UScalar.ofNatCore_val_eq]⟩
      · rw [dite_eq_right f2] at num2
        exact ⟨.Err (),by passes [cut,num1,num2,full],by rw [ite_eq_right (show ¬Small (n,m) from fun s => f2 s.2)]⟩
    · rw [dite_eq_right f1] at num1
      exact ⟨.Err (),by passes [cut,num1],by rw [ite_eq_right (show ¬Small (n,m) from fun s => f1 s.1)]⟩
  · cases h

/-! ### Versions -/

open core.num.radix in
private theorem scanned {limit : Nat} {o} {n : Nat} (low : n ≤ limit) : ∀ {bs : List Nat} {a : Nat}, value 10 a bs = some n →
    core.num.decimal.scan limit o a bs = .Ok n
  | [], a, h => by cases h; rfl
  | b :: bs, a, h => by
    rw [value] at h
    split at h
    · rename_i ok_
      have := increasing (by decide) h
      rw [core.num.decimal.scan,ite_eq_left ok_]
      dsimp only
      rw [ite_eq_right (by omega)]
      exact scanned low h
    · cases h

theorem component_exact {a : Str} {w : String} {n : Nat} (t : Spells a w) (h : inBase 10 w.toList = some n) (low : n < 65536) :
    ∃ v : Std.U16, bald_args_pe_header.bald_args_pe_values.version_component a = ok (.Ok v) ∧ v.val = n := by
  obtain ⟨full,small,val⟩ := WordText.inBase_value (by decide) h
  have codes := t.codes small
  obtain ⟨c,cs,e⟩ := List.exists_cons_of_ne_nil full
  rw [e,List.map_cons] at codes val
  have digit : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    rw [core.num.radix.value] at val
    split at val
    · rename_i d
      unfold core.num.radix.digit at d
      split_ifs at d <;> omega
    · cases val
  obtain ⟨b,bs,shape⟩ : ∃ b bs, Slice.val a = b :: bs := by
    cases q : Slice.val a with
    | nil => rw [q] at codes; cases codes
    | cons b bs => exact ⟨b,bs,rfl⟩
  have first : b.val = c.toNat := by rw [shape] at codes; exact (List.cons.inj codes).1
  have lead : core.slice.Slice.first a = ok (some b) := by
    unfold core.slice.Slice.first
    simp [shape]
  have parsed : core.num.decimal.unsigned .U32 a = .Ok ⟨BitVec.ofNat _ n⟩ := by
    unfold core.num.decimal.unsigned
    rw [codes]
    have plain : core.num.decimal.split false (c.toNat :: cs.map Char.toNat) = .Ok (false,c.toNat :: cs.map Char.toNat) := by
      simp [core.num.decimal.split]; omega
    rw [plain]
    dsimp only
    rw [scanned (limit := 2^UScalarTy.U32.numBits-1) (by have : UScalarTy.U32.numBits = 32 := rfl; rw [this]; omega) val]
  refine ⟨UScalar.cast .U16 (⟨BitVec.ofNat _ n⟩ : Std.U32),?_,?_⟩
  · have b1 : 48 ≤ b.val := by rw [first]; exact digit.1
    have b2 : b.val ≤ 57 := by rw [first]; exact digit.2
    have parsed' : core.str.Str.parse core.num.FromStrU32 a = ok (.Ok (⟨BitVec.ofNat _ n⟩ : Std.U32)) := congrArg ok parsed
    have narrow (v : Std.U32) : bald_args_pe_header.bald_args_spelling.numbers.decimal_version.closure.Insts.CoreOpsFunctionFnOnceTupleU32U16.call_once () v =
        ok (UScalar.cast .U16 v) := rfl
    have run : bald_args_pe_header.bald_args_spelling.numbers.decimal_version a = ok (some (UScalar.cast .U16 (⟨BitVec.ofNat _ n⟩ : Std.U32))) := by
      unfold bald_args_pe_header.bald_args_spelling.numbers.decimal_version
      refine (Straight.pass (x := a) rfl _).trans ((Straight.pass lead _).trans ?_)
      simp [b1,b2,parsed',core.result.Result.ok,core.option.Option.map,narrow]
    unfold bald_args_pe_header.bald_args_pe_values.version_component
    simp [run,core.option.Option.ok_or_else]
  · have : UScalarTy.U32.numBits = 32 := rfl
    rw [UScalar.cast_val_eq]
    show (BitVec.ofNat 32 n).toNat % 2^16 = n
    rw [BitVec.toNat_ofNat]
    omega

theorem version_exact {a : Str} {w : String} {p : Nat × Nat} (t : Spells a w) (h : release w = .ok p) :
    ∃ v, bald_args_pe_header.bald_args_pe_values.version_pair a = ok (.Ok v) ∧ (v.1.val,v.2.val) = p := by
  have part {s : String} {n : Nat} (h : (match inBase 10 s.toList with
      | some n => if n < 65536 then .ok n else .error s!"invalid version {s}"
      | none => .error s!"invalid version {s}" : CoreLink.Result Nat) = .ok n) : inBase 10 s.toList = some n ∧ n < 65536 := by
    split at h
    · split at h
      · cases h; exact ⟨by assumption,by assumption⟩
      · cases h
    · cases h
  unfold release at h
  dsimp only at h
  unfold bald_args_pe_header.bald_args_pe_values.version_pair bald_args_pe_header.bald_args_pe_values.version_parts
  split at h
  · rename_i x parts
    obtain ⟨n,read,h⟩ := CoreLink.bind_ok.mp h
    cases h
    obtain ⟨no,rfl⟩ := WordText.fields_one parts
    have cut := (WordText.split_once t dot rfl (by decide)).1 no
    obtain ⟨read,low⟩ := part read
    obtain ⟨v,run,is⟩ := component_exact t read low
    exact ⟨(v,0#u16),by passes [cut,run],by simp [is]⟩
  · rename_i x y parts
    obtain ⟨n,read1,h⟩ := CoreLink.bind_ok.mp h
    obtain ⟨m,read2,h⟩ := CoreLink.bind_ok.mp h
    cases h
    obtain ⟨read1,low1⟩ := part read1
    obtain ⟨read2,low2⟩ := part read2
    obtain ⟨e,no,_⟩ := WordText.fields_two parts
    obtain ⟨u,v,cut,tu,tv⟩ := (WordText.split_once t dot rfl (by decide)).2 _ _ e no
    rw [String.ofList_toList] at tu tv
    obtain ⟨p,run1,is1⟩ := component_exact tu read1 low1
    obtain ⟨q,run2,is2⟩ := component_exact tv read2 low2
    have full : Slice.val v ≠ [] := by
      intro z
      have : y.toByteArray.data.toList = [] := by rw [tv,z]; rfl
      have : y = "" := String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp this))
      subst this
      cases read2
    exact ⟨(p,q),by passes [cut,run1,run2,full],by simp [is1,is2]⟩
  · cases h

/-! ### Names -/

/-- A word in lower case is the text that Rust then compares. -/
private theorem lowered {a : Str} {w lit : String} (t : Spells a w) (h) (e : w.toLower = lit) :
    ∃ s : String, alloc.str.Str.to_ascii_lowercase a = ok s ∧ alloc.string.String.as_str s = ok (toStr lit h) := by
  have valid : (toStr lit h).utf8.IsValidUTF8 := by
    have : (toStr lit h).utf8 = lit.toByteArray := by
      refine ByteArray.ext (Array.toList_inj.mp ?_)
      have := WordText.Spells.literal lit h
      rw [this]; simp [Str.utf8]
    rw [this]; exact lit.isValidUTF8
  exact LiteralText.lowered a lit h valid (t.is_lower h e)

theorem machine_exact {a : Str} {w lit : String} {n : Std.U16} (t : Spells a w) (e : w.toLower = lit)
    (row : (lit,n) ∈ [("x64",0x8664#u16),("amd64",0x8664#u16),("x86",0x14c#u16),("i386",0x14c#u16),("arm64",0xaa64#u16)]) :
    machine a = ok (.Ok n) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  unfold machine
  rcases row with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    obtain ⟨s,r1,r2⟩ := lowered t (by rw [U32.max_eq]; decide +kernel) e <;> simp [r1,r2,LiteralText.toStr_inj]

/-- The subsystems that both linkers know. -/
private theorem subsystem_name {w : String} {n : Nat} (h : PeLink.Link.subsystems.lookup w.toLower = some n) :
    (w.toLower,n) ∈ [("native",1),("windows",2),("console",3),("posix",7)] := by
  have mem : ∀ {xs : List (String × Nat)} {k : String}, xs.lookup k = some n → (k,n) ∈ xs := by
    intro xs k h
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      rw [List.lookup_cons] at h
      split at h
      · rename_i e; cases h; exact List.mem_cons.mpr (.inl (Prod.ext (eq_of_beq e) rfl))
      · exact List.mem_cons_of_mem _ (ih h)
  exact mem h

private theorem chain {α β γ δ : Type} {F : Result α} {G : α → Result β} {T : β → Result γ} {K : γ → Result δ} {r : γ}
    (h : (do let a ← F; let b ← G a; T b) = ok r) : (do let a ← F; let b ← G a; let r ← T b; K r) = K r := by
  cases F <;> simp at h ⊢
  rename_i a
  cases e : G a <;> simp [e] at h ⊢
  simp [h]

theorem subsystem_exact {a : Str} {w : String} {j k : PeLink.Link.Job} (t : Spells a w) (lld : j.bfd = false)
    (h : j.setSubsystem w ',' = .ok k) (usual : j.version = (6,0)) :
    ∃ s v, bald_args_pe_header.bald_args_pe_values.subsystem a = ok (.Ok (s,v)) ∧ s.map (·.val) = k.subsystem ∧
      ((core.option.Option.unwrap_or v (6#u16,0#u16)).1.val,(core.option.Option.unwrap_or v (6#u16,0#u16)).2.val) = k.version := by
  -- The name alone.
  have alone {b : Str} {x : String} {n : Nat} (tb : Spells b x) (h : PeLink.Link.subsystems.lookup x.toLower = some n) (v : Option Str) (o)
      (cut : core.str.Str.split_once core.str.pattern.PatternChar a ',' = ok o)
      (is : core.option.Option.map_or
        bald_args_pe_header.bald_args_pe_values.subsystem.closure.Insts.CoreOpsFunctionFnOnceTuplePairShared1StrShared2StrPairShared3StrOptionShared4Str
        o (a,none) () = ok (b,v)) (u : Option (Std.U16 × Std.U16))
      (rest : (do
        let o1 ← core.option.Option.filter
          bald_args_pe_header.bald_args_pe_values.subsystem.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1StrBool v ()
        let o2 ← core.option.Option.map bald_args_pe_header.P.Insts.CoreOpsFunctionFnOnceTupleShared0StrResultPairU16U16Error o1
          (bald_args_pe_header.bald_args_pe_values.version_pair)
        core.option.OptionResult.transpose o2) = ok (.Ok u)) :
      ∃ s : Std.U16, bald_args_pe_header.bald_args_pe_values.subsystem a = ok (.Ok (some s,u)) ∧ s.val = n := by
    have row := subsystem_name h
    unfold bald_args_pe_header.bald_args_pe_values.subsystem
    simp only [cut,is,bind_ok,bind_tc_ok,uncurry_apply_pair]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
    rcases row with ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ | ⟨e,rfl⟩ <;>
      obtain ⟨low,r1,r2⟩ := lowered tb (by rw [U32.max_eq]; decide +kernel) e
    all_goals
      have r3 : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref low = _ := r2
      simp only [r1,r2,r3,LiteralText.same,bind_ok,bind_tc_ok]
    · refine ⟨1#u16,?_,rfl⟩
      simp [bald_args_pe_header.bald_args_pe.Subsystem.named,LiteralText.toStr_inj]
      exact (chain rest).trans (by passes [])
    · refine ⟨2#u16,?_,rfl⟩
      simp [bald_args_pe_header.bald_args_pe.Subsystem.named,LiteralText.toStr_inj]
      exact (chain rest).trans (by passes [])
    · refine ⟨3#u16,?_,rfl⟩
      simp [bald_args_pe_header.bald_args_pe.Subsystem.named,LiteralText.toStr_inj]
      exact (chain rest).trans (by passes [])
    · refine ⟨7#u16,?_,rfl⟩
      simp [bald_args_pe_header.bald_args_pe.Subsystem.named,LiteralText.toStr_inj]
      exact (chain rest).trans (by passes [])
  unfold PeLink.Link.Job.setSubsystem at h
  cases parts : fields w ',' with
  | nil => simp only [parts] at h; cases h
  | cons x rest =>
    simp only [parts,lld,Bool.false_eq_true,ite_false] at h
    cases known : PeLink.Link.subsystems.lookup x.toLower with
    | none => simp only [known] at h; cases h
    | some n =>
      simp only [known] at h
      split at h
      · cases h
        obtain ⟨no,rfl⟩ := WordText.fields_one parts
        obtain ⟨s,run,is⟩ := alone t known none none ((WordText.split_once t comma rfl (by decide)).1 no) rfl none (by simp [core.option.Option.filter,core.option.Option.map,core.option.OptionResult.transpose])
        exact ⟨some s,none,run,by simp [is],by rw [usual]; rfl⟩
      · rename_i v
        obtain ⟨p,read,h⟩ := CoreLink.bind_ok.mp h
        cases h
        obtain ⟨e,no,_⟩ := WordText.fields_two parts
        obtain ⟨b,c,cut,tb,tc⟩ := (WordText.split_once t comma rfl (by decide)).2 _ _ e no
        rw [String.ofList_toList] at tb tc
        obtain ⟨u,run,is⟩ := version_exact tc read
        have full : Slice.val c ≠ [] := by
          intro z
          have : v.toByteArray.data.toList = [] := by rw [tc,z]; rfl
          have : v = "" := String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp this))
          subst this
          cases read
        obtain ⟨s,run',is'⟩ := alone tb known (some c) _ cut rfl (some u) (by
          simp [core.option.Option.filter,core.option.Option.map,core.str.Str.is_empty,full,run,core.option.OptionResult.transpose,
            bald_args_pe_header.bald_args_pe_values.subsystem.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1StrBool,
            bald_args_pe_header.bald_args_pe_values.subsystem.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2Shared1StrBool.call_once,
            bald_args_pe_header.P.Insts.CoreOpsFunctionFnOnceTupleShared0StrResultPairU16U16Error,
            bald_args_pe_header.P.Insts.CoreOpsFunctionFnOnceTupleShared0StrResultPairU16U16Error.call_once])
        exact ⟨some s,some u,run',by simp [is'],is⟩
      · cases h

/-! ### The options -/

def pair (p : Std.U16 × Std.U16) : Nat × Nat := (p.1.val,p.2.val)

/-- What the parser holds, in plain numbers. -/
def told (pe : Pe) (base : Option Std.U64) : Headings :=
  { machine := pe.machine.map (·.val), subsystem := pe.subsystem.map (·.val), version := pair pe.header.subsystem_version,
    image := pair pe.header.image_version, base := base.map (·.val), stack := (pe.header.stack_reserve.val,pe.header.stack_commit.val),
    heap := (pe.header.heap_reserve.val,pe.header.heap_commit.val), sectionAlign := pe.header.section_alignment.val,
    fileAlign := pe.header.file_alignment.val, fixed := pe.fixed, large := pe.large_address_aware, moves := pe.dynamic_base,
    entropy := pe.header.high_entropy_va, noExecute := pe.header.nx_compat, aware := pe.terminal_server_aware, bind := pe.header.allow_bind,
    isolation := pe.header.allow_isolation, unhandled := pe.no_seh }

/-- A size, or a complaint about one that is too large. The complaint is gone if a later option gives another size. -/
def Sized (error : Option anyhow.Error) (held asked : Nat × Nat) : Prop := if Small asked then error = none ∧ held = asked else error.isSome = true

/-- **Bald's parser holds these settings.** -/
structure Holds (pe : Pe) (base : Option Std.U64) (errors : Errors) (h : Headings) : Prop where
  stack : Sized errors.stack (told pe base).stack h.stack
  heap : Sized errors.heap (told pe base).heap h.heap
  rest : {told pe base with stack := h.stack, heap := h.heap} = h

/-- In the end there is no complaint, or a size is too large. -/
theorem Holds.finished {pe : Pe} {base : Option Std.U64} {errors : Errors} {h : Headings} (is : Holds pe base errors h) (s : Small h.stack)
    (p : Small h.heap) : errors = ⟨none,none⟩ ∧ told pe base = h := by
  obtain ⟨a,b⟩ := errors
  have x := is.stack
  have y := is.heap
  unfold Sized at x y
  rw [ite_eq_left s] at x
  rw [ite_eq_left p] at y
  obtain ⟨rfl,x⟩ := x
  obtain ⟨rfl,y⟩ := y
  refine ⟨rfl,?_⟩
  have r := is.rest
  rw [← x,← y] at r
  exact r

/-- The options that `option` takes, with their names in lower case. -/
def first : List String :=
  ["machine","subsystem","version","base","stack","heap","align","filealign","noseh","fixed","largeaddressaware","dynamicbase","nxcompat"]

/-- The names that `choice` takes. -/
def second : List String := ["highentropyva","tsaware","allowbind","allowisolation"]

theorem all_names : ∀ n ∈ PeLink.Link.headerNames, n ∈ first ∨ n ∈ second := by decide

/-! ### Switches -/

private theorem choice_word {v : String} {on : Bool} (h : PeLink.Link.choice (some v) = some on) : v.toLower = "no" ∧ on = false := by
  unfold PeLink.Link.choice at h
  dsimp only at h
  split at h
  · rename_i e; cases h; exact ⟨eq_of_beq e,rfl⟩
  · cases h

/-- A word of the command line that Bald got. -/
def Given (a : Option Str) (w : Option String) : Prop :=
  match a, w with
  | none, none => True
  | some a, some w => Spells a w ∧ w.toByteArray.size ≤ U32.max
  | _, _ => False

theorem Given.word {a : Option Str} {v : String} (g : Given a (some v)) : ∃ b, a = some b ∧ Spells b v ∧ v.toByteArray.size ≤ U32.max := by
  cases a with
  | none => exact g.elim
  | some b => exact ⟨b,rfl,g⟩

theorem Given.nothing {a : Option Str} (g : Given a none) : a = none := by
  cases a with
  | none => rfl
  | some b => exact g.elim

/-- A literal of the program fits. -/
local macro "little" : tactic => `(tactic| (rw [U32.max_eq]; decide +kernel))

theorem boolean_exact {a : Option Str} {w : Option String} {on : Bool} (g : Given a w) (h : PeLink.Link.choice w = some on) :
    bald_args_pe_header.bald_args_pe_values.boolean a = ok (.Ok on) := by
  unfold bald_args_pe_header.bald_args_pe_values.boolean
  cases w with
  | none =>
    cases g.nothing; cases h
    obtain ⟨s,r1,r2⟩ := lowered (WordText.Spells.literal "yes" (by little)) (by little) (show "yes".toLower = "yes" by decide +kernel)
    simp [core.option.Option.unwrap_or,lift,r1,r2,LiteralText.toStr_inj]
  | some v =>
    obtain ⟨b,rfl,t,_⟩ := g.word
    obtain ⟨e,rfl⟩ := choice_word h
    obtain ⟨s,r1,r2⟩ := lowered t (by little) e
    simp [core.option.Option.unwrap_or,lift,r1,r2,LiteralText.toStr_inj]

theorem flag_exact {a : Option Str} {w : Option String} {on : Bool} (arg : Str) (g : Given a w) (h : PeLink.Link.choice w = some on) :
    flag arg a = ok (.Ok on) := by
  unfold flag
  cases w with
  | none => cases g.nothing; cases h; rfl
  | some v =>
    obtain ⟨b,rfl,t,_⟩ := g.word
    obtain ⟨e,rfl⟩ := choice_word h
    simp [t.ignoring (lit := "no") (by little) (by decide +kernel),e]

/-! ### One option -/

theorem required_exact {b : Str} {v : String} (arg : Str) (t : Spells b v) (full : v ≠ "") : required arg (some b) = ok (.Ok b) := by
  have : Slice.val b ≠ [] := by
    intro z
    have : v.toByteArray.data.toList = [] := by rw [t,z]; rfl
    exact full (String.toByteArray_inj.mp (ByteArray.ext (Array.toList_inj.mp this)))
  simp [required,core.str.Str.is_empty,this]

theorem given_exact (b arg : Str) : given arg (some b) = ok (.Ok b) := rfl

/-- A number without a second part. -/
theorem numbers_exact {b : Str} {v : String} {n : Nat} (t : Spells b v) (short : v.toByteArray.size ≤ U32.max) (h : PeLink.Link.number v = .ok n)
    (fits : n < 2^64) : bald_args_pe_header.bald_args_pe_values.numbers false b = ok (.Ok (UScalar.ofNatCore n fits,none)) := by
  have num := number_exact t short h
  rw [dite_eq_left fits] at num
  have alone := (WordText.split_once t comma rfl (by decide)).1 (WordText.number_comma h)
  unfold bald_args_pe_header.bald_args_pe_values.numbers
  passes [alone,num]

private theorem kept {α : Type} {r : CoreLink.Result α} {b : α} (h : r.toOption = some b) : r = .ok b := by
  cases r <;> cases h; rfl

private theorem ranged {v : String} {k n : Nat} (h : (PeLink.Link.number v).toOption.filter (· < k) = some n) : PeLink.Link.number v = .ok n ∧ n < k := by
  obtain ⟨a,b⟩ := Option.filter_eq_some_iff.mp h
  exact ⟨kept a,by simpa using b⟩

private theorem narrowed {n : Nat} (low : n < 2^32) (fits : n < 2^64) : ∃ u : Std.U32,
    core.convert.num.TryFromU32U64.try_from (UScalar.ofNatCore n fits) = ok (core.result.Result.Ok u) ∧ u.val = n := by
  refine ⟨UScalar.cast .U32 (UScalar.ofNatCore (ty := .U64) n fits),?_,?_⟩
  · simp only [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar]
    rw [ite_eq_left (show (UScalar.ofNatCore (ty := .U64) n fits).val ≤ UScalar.max .U32 by rw [UScalar.ofNatCore_val_eq]; scalar_tac)]
  · rw [UScalar.cast_val_eq,UScalar.ofNatCore_val_eq]
    exact Nat.mod_eq_of_lt low

/-- One of them, once its value is read. -/
local macro "runs" "[" xs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  passes [option,bald_args_pe_header.bald_args_pe_values.switch,bald_args_pe_header.bald_args_pe.PeArgs.note_section_alignment,
    bald_args_pe_header.bald_args_state.pe_sizes.SizeErrors.set_llvm,LiteralText.toStr_inj,$xs,*])

theorem option_exact {pe : Pe} {base : Option Std.U64} {errors : Errors} {h h' : Headings} (holds : Holds pe base errors h) (arg : Str)
    {n : String} (mine : n ∈ first) (fits) {a : Option Str} {w : Option String} (given : Given a w) (does : h.take n w = some h') :
    ∃ pe' base' errors', option (arg,toStr n fits,a) pe base errors = ok (.Ok true,pe',base',errors') ∧ Holds pe' base' errors' h' ∧
      pe'.lld_link = pe.lld_link ∧ pe'.definitions = pe.definitions := by
  have same := holds.rest
  -- The options with a value.
  have valued {v : String} (e : w = some v) : ∃ b, a = some b ∧ Spells b v ∧ v.toByteArray.size ≤ U32.max := by
    subst e; exact given.word
  have full {v : String} {n : Nat} (r : PeLink.Link.number v = .ok n) : v ≠ "" := by rintro rfl; cases r
  simp only [first,List.mem_cons,List.not_mem_nil,or_false] at mine
  rcases mine with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    have go (lit : String) (k : Std.U16) (e : v.toLower = lit)
        (row : (lit,k) ∈ [("x64",0x8664#u16),("amd64",0x8664#u16),("x86",0x14c#u16),("i386",0x14c#u16),("arm64",0xaa64#u16)])
        (is : {h with machine := some k.val} = h') : ∃ pe' base' errors',
        option (arg,toStr "machine" fits,some b) pe base errors = ok (.Ok true,pe',base',errors') ∧ Holds pe' base' errors' h' ∧
          pe'.lld_link = pe.lld_link ∧ pe'.definitions = pe.definitions := by
      have r := machine_exact t e row
      have q := required_exact arg t (by
        rintro rfl
        rw [show "".toLower = "" by decide +kernel] at e
        subst e
        simp at row)
      subst is
      exact ⟨{pe with machine := some k},base,errors,by runs [q,r],
        ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with machine := some k.val}) same⟩,rfl,rfl⟩
    split at does <;> cases does
    all_goals rename_i e
    · exact go _ 0x8664#u16 e (by decide) rfl
    · exact go _ 0x8664#u16 e (by decide) rfl
    · exact go _ 0x14c#u16 e (by decide) rfl
    · exact go _ 0x14c#u16 e (by decide) rfl
    · exact go _ 0xaa64#u16 e (by decide) rfl
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨j,r,rfl⟩ := does
    obtain ⟨s,u,run,is,ver⟩ := subsystem_exact t (by rfl) (kept r) (by rfl)
    have q := required_exact arg t (by
      rintro rfl
      have : (({PeLink.Link.Style.microsoft.job with} : PeLink.Link.Job).setSubsystem "" ',').toOption.isSome = false := by decide +kernel
      rw [r] at this
      cases this)
    refine ⟨{pe with subsystem := s, header := {pe.header with subsystem_version := core.option.Option.unwrap_or u (6#u16,0#u16)}},base,errors,
      by runs [q,run],⟨holds.stack,holds.heap,?_⟩,rfl,rfl⟩
    rw [← is,← ver]
    exact congrArg (fun h : Headings => {h with subsystem := s.map UScalar.val, version := pair (core.option.Option.unwrap_or u (6#u16,0#u16))}) same
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨p,r,rfl⟩ := does
    have q := required_exact arg t (by rintro rfl; cases kept r)
    obtain ⟨u,run,rfl⟩ := version_exact t (kept r)
    exact ⟨{pe with header := {pe.header with image_version := u}},base,errors,by runs [q,run],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with image := pair u}) same⟩,rfl,rfl⟩
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨m,r,rfl⟩ := does
    obtain ⟨r,low⟩ := ranged r
    have q := required_exact arg t (full r)
    have run := numbers_exact t short r low
    exact ⟨pe,some (UScalar.ofNatCore m low),errors,by runs [q,run],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with base := some m}) same⟩,rfl,rfl⟩
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨p,r,rfl⟩ := does
    obtain ⟨o,run,is⟩ := sizes_exact t short (kept r)
    split at is
    · rename_i small
      obtain ⟨x,c,rfl,rfl⟩ := is
      exact ⟨{pe with header := {pe.header with stack_reserve := x, stack_commit := core.option.Option.unwrap_or c 0x1000#u64}},base,
        ⟨none,errors.heap⟩,by runs [given_exact,run],⟨by unfold Sized; rw [ite_eq_left small]; exact ⟨rfl,rfl⟩,holds.heap,
          congrArg (fun h : Headings => {h with stack := (x.val,(core.option.Option.unwrap_or c 0x1000#u64).val)}) same⟩,rfl,rfl⟩
    · rename_i large
      subst is
      exact ⟨pe,base,⟨some (),errors.heap⟩,by runs [given_exact,run],⟨by unfold Sized; rw [ite_eq_right large]; rfl,holds.heap,
        congrArg (fun h : Headings => {h with stack := p}) same⟩,rfl,rfl⟩
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨p,r,rfl⟩ := does
    obtain ⟨o,run,is⟩ := sizes_exact t short (kept r)
    split at is
    · rename_i small
      obtain ⟨x,c,rfl,rfl⟩ := is
      exact ⟨{pe with header := {pe.header with heap_reserve := x, heap_commit := core.option.Option.unwrap_or c 0x1000#u64}},base,
        ⟨errors.stack,none⟩,by runs [given_exact,run],⟨holds.stack,by unfold Sized; rw [ite_eq_left small]; exact ⟨rfl,rfl⟩,
          congrArg (fun h : Headings => {h with heap := (x.val,(core.option.Option.unwrap_or c 0x1000#u64).val)}) same⟩,rfl,rfl⟩
    · rename_i large
      subst is
      exact ⟨pe,base,⟨errors.stack,some ()⟩,by runs [given_exact,run],⟨holds.stack,by unfold Sized; rw [ite_eq_right large]; rfl,
        congrArg (fun h : Headings => {h with heap := p}) same⟩,rfl,rfl⟩
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨m,r,rfl⟩ := does
    obtain ⟨r,low⟩ := ranged r
    have q := required_exact arg t (full r)
    have run := numbers_exact t short r (by omega)
    obtain ⟨u,c,is⟩ := narrowed low (by omega)
    subst is
    exact ⟨{pe with header := {pe.header with section_alignment := u}, warning_flags := pe.warning_flags ||| 4#u8},base,errors,by runs [q,run,c],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with sectionAlign := u.val}) same⟩,rfl,rfl⟩
  · obtain ⟨v,rfl⟩ : ∃ v, w = some v := by
      cases w with
      | none => cases (show (none : Option Headings) = some h' from does)
      | some v => exact ⟨v,rfl⟩
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨b,rfl,t,short⟩ := valued rfl
    obtain ⟨m,r,rfl⟩ := does
    obtain ⟨r,low⟩ := ranged r
    have q := required_exact arg t (full r)
    have run := numbers_exact t short r (by omega)
    obtain ⟨u,c,is⟩ := narrowed low (by omega)
    subst is
    exact ⟨{pe with header := {pe.header with file_alignment := u}},base,errors,by runs [q,run,c],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with fileAlign := u.val}) same⟩,rfl,rfl⟩
  · obtain rfl : w = none := by
      cases w with
      | none => rfl
      | some v => cases (show (none : Option Headings) = some h' from does)
    cases does
    cases given.nothing
    exact ⟨{pe with no_seh := true},base,errors,by runs [],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with unhandled := true}) same⟩,rfl,rfl⟩
  all_goals
    simp only [Headings.take,Option.map_eq_some_iff] at does
    obtain ⟨on,c,rfl⟩ := does
    have f := boolean_exact given c
  · exact ⟨{pe with fixed := on},base,errors,by runs [f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with fixed := on}) same⟩,rfl,rfl⟩
  · exact ⟨{pe with large_address_aware := some on},base,errors,by runs [f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with large := some on}) same⟩,rfl,rfl⟩
  · exact ⟨{pe with dynamic_base := some on},base,errors,by runs [f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with moves := some on}) same⟩,rfl,rfl⟩
  · exact ⟨{pe with header := {pe.header with nx_compat := on}},base,errors,by runs [f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with noExecute := on}) same⟩,rfl,rfl⟩

theorem choice_exact {pe : Pe} {base : Option Std.U64} {errors : Errors} {h h' : Headings} (holds : Holds pe base errors h) (arg : Str)
    {n : String} (mine : n ∈ second) (fits) {a : Option Str} {w : Option String} (given : Given a w) (does : h.take n w = some h') :
    ∃ pe', choice (arg,toStr n fits,a) pe = ok (.Ok true,pe') ∧ Holds pe' base errors h' ∧
      pe'.lld_link = pe.lld_link ∧ pe'.definitions = pe.definitions := by
  simp only [second,List.mem_cons,List.not_mem_nil,or_false] at mine
  have same := holds.rest
  rcases mine with rfl | rfl | rfl | rfl <;> simp only [Headings.take,Option.map_eq_some_iff] at does <;> obtain ⟨on,c,rfl⟩ := does <;>
    have f := flag_exact arg given c
  · exact ⟨{pe with header := {pe.header with high_entropy_va := on}},
      by passes [choice,bald_args_pe_header.bald_args_pe.HeaderArgs.choice,LiteralText.toStr_inj,f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with entropy := on}) same⟩,rfl,rfl⟩
  · exact ⟨{pe with terminal_server_aware := some on},
      by passes [choice,bald_args_pe_header.bald_args_pe.HeaderArgs.choice,LiteralText.toStr_inj,f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with aware := some on}) same⟩,rfl,rfl⟩
  · exact ⟨{pe with header := {pe.header with allow_bind := on}},
      by passes [choice,bald_args_pe_header.bald_args_pe.HeaderArgs.choice,LiteralText.toStr_inj,f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with bind := on}) same⟩,rfl,rfl⟩
  · exact ⟨{pe with header := {pe.header with allow_isolation := on}},
      by passes [choice,bald_args_pe_header.bald_args_pe.HeaderArgs.choice,LiteralText.toStr_inj,f],
      ⟨holds.stack,holds.heap,congrArg (fun h : Headings => {h with isolation := on}) same⟩,rfl,rfl⟩

/-! ### A whole command -/

/-- One option about the headers, as the parser got it: the argument, its name in lower case and its value. -/
structure Word where
  arg : Str
  key : String
  short : key.toByteArray.size ≤ U32.max
  value : Option Str

/-- The parser gives each of them to the function that knows it. -/
def step (s : Pe × Option Std.U64 × Errors) (w : Word) : Result (Pe × Option Std.U64 × Errors) :=
  if w.key ∈ first then
    option (w.arg,toStr w.key w.short,w.value) s.1 s.2.1 s.2.2 >>= fun r => match r.1 with
      | .Ok true => ok r.2
      | _ => fail .panic
  else
    choice (w.arg,toStr w.key w.short,w.value) s.1 >>= fun r => match r.1 with
      | .Ok true => ok (r.2,s.2)
      | _ => fail .panic

/-- The state `s` of the parser holds `h`. -/
def Has (s : Pe × Option Std.U64 × Errors) (h : Headings) : Prop := Holds s.1 s.2.1 s.2.2 h

private theorem step_exact {s : Pe × Option Std.U64 × Errors} {w : Word} {v : Option String} {h i : Headings} (holds : Has s h)
    (mine : w.key ∈ PeLink.Link.headerNames) (given : Given w.value v) (one : h.take w.key v = some i) :
    ∃ t, step s w = ok t ∧ Has t i ∧ t.1.lld_link = s.1.lld_link ∧ t.1.definitions = s.1.definitions := by
  unfold step
  by_cases f : w.key ∈ first
  · obtain ⟨pe,base,errors,run,holds,a,b⟩ := option_exact holds w.arg f w.short given one
    refine ⟨(pe,base,errors),?_,holds,a,b⟩
    rw [ite_eq_left f,run,bind_tc_ok]
  · obtain ⟨pe,run,holds,a,b⟩ := choice_exact holds w.arg ((all_names _ mine).resolve_left f) w.short given one
    refine ⟨(pe,s.2),?_,holds,a,b⟩
    rw [ite_eq_right f,run,bind_tc_ok]

/-- **All of them, one after another.** `values` are the values as the Lean linker has them. -/
theorem command_exact {words : List Word} {values : List (Option String)}
    (are : List.Forall₂ (fun w v => w.key ∈ PeLink.Link.headerNames ∧ Given w.value v) words values) :
    ∀ {s : Pe × Option Std.U64 × Errors} {h h' : Headings}, Has s h →
      (words.zip values).foldlM (fun (h : Headings) x => h.take x.1.key x.2) h = some h' →
      ∃ t, words.foldlM step s = ok t ∧ Has t h' ∧ t.1.lld_link = s.1.lld_link ∧ t.1.definitions = s.1.definitions := by
  induction are with
  | nil => intro s h h' holds does; cases does; exact ⟨s,rfl,holds,rfl,rfl⟩
  | cons one more ih =>
    intro s h h' holds does
    rw [List.zip_cons_cons,List.foldlM_cons] at does
    obtain ⟨i,now,does⟩ := Option.bind_eq_some_iff.mp does
    obtain ⟨t,run,holds,a,b⟩ := step_exact holds one.1 one.2 now
    obtain ⟨u,run',holds,c,d⟩ := ih holds does
    exact ⟨u,by rw [List.foldlM_cons,run,bind_tc_ok]; exact run',holds,c.trans a,d.trans b⟩

/-- Every state of the parser without a complaint holds some settings, so this says something about each command. -/
theorem Holds.start (pe : Pe) (base : Option Std.U64) : Holds pe base ⟨none,none⟩ (told pe base) where
  stack := by unfold Sized; rw [ite_eq_left ⟨pe.header.stack_reserve.bv.isLt,pe.header.stack_commit.bv.isLt⟩]; exact ⟨rfl,rfl⟩
  heap := by unfold Sized; rw [ite_eq_left ⟨pe.header.heap_reserve.bv.isLt,pe.header.heap_commit.bv.isLt⟩]; exact ⟨rfl,rfl⟩
  rest := rfl

def example_words : List Word := [
  ⟨toStr "/machine:x64","machine",by rw [U32.max_eq]; decide +kernel,some (toStr "x64")⟩,
  ⟨toStr "/stack:0x200000","stack",by rw [U32.max_eq]; decide +kernel,some (toStr "0x200000")⟩,
  ⟨toStr "/fixed","fixed",by rw [U32.max_eq]; decide +kernel,none⟩]

/-- `/machine:x64 /stack:0x200000 /fixed` -/
theorem command_example (pe : Pe) : ∃ t : Pe × Option Std.U64 × Errors,
    let pe : Pe := {pe with header := {pe.header with
      stack_reserve := 0x100000#u64, stack_commit := 0x1000#u64, heap_reserve := 0x100000#u64, heap_commit := 0x1000#u64}}
    example_words.foldlM step (pe,none,⟨none,none⟩) = ok t ∧
      Has t {told pe none with machine := some 0x8664, stack := (0x200000,0x1000), fixed := true} := by
  let pe : Pe := {pe with header := {pe.header with
    stack_reserve := 0x100000#u64, stack_commit := 0x1000#u64, heap_reserve := 0x100000#u64, heap_commit := 0x1000#u64}}
  have start : Has (pe,none,⟨none,none⟩) (told pe none) := by
    have small : Small (0x100000,0x1000) := by unfold Small; decide
    refine ⟨?_,?_,rfl⟩ <;> exact (ite_eq_left small).mpr ⟨rfl,rfl⟩
  obtain ⟨t,run,has,_⟩ := command_exact (words := example_words) (values := [some "x64",some "0x200000",none]) (by
    unfold example_words
    exact .cons ⟨by decide +kernel,WordText.Spells.literal _ _,by rw [U32.max_eq]; decide +kernel⟩ (.cons ⟨by decide +kernel,WordText.Spells.literal _ _,by rw [U32.max_eq]; decide +kernel⟩
      (.cons ⟨by decide +kernel,trivial⟩ .nil))) start (h' := {told pe none with machine := some 0x8664, stack := (0x200000,0x1000), fixed := true}) (by
        have one (h : Headings) : h.take "machine" (some "x64") = some {h with machine := some 0x8664} := by
          have low : "x64".toLower = "x64" := by decide +kernel
          simp [PeLink.Meaning.Headings.take,low]
        have two (h : Headings) : h.take "stack" (some "0x200000") = some {h with stack := (0x200000,0x1000)} := by
          have size : (PeLink.Link.readSizes (0,0x1000) "0x200000").toOption = some (0x200000,0x1000) := by decide +kernel
          simp only [PeLink.Meaning.Headings.take,size,Option.map_some]
        have three (h : Headings) : h.take "fixed" none = some {h with fixed := true} := rfl
        simp only [example_words,List.zip_cons_cons,List.zip_nil_right,List.foldlM_cons,List.foldlM_nil,one,two,three,Option.bind_eq_bind,Option.bind_some]
        rfl)
  exact ⟨t,run,has⟩

#print axioms option_exact
#print axioms choice_exact
#print axioms command_exact
#print axioms command_example
end PeOptions
