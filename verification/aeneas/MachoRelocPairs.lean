import Straight
import LoopRounds
import IteratorStream
import MachoReloc
import MachoRelocRows

/-! The iterator over a section's relocations joins records as the reference's
`fold` does. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_read bald_macho_read.pairs
open core.iter.traits.iterator
open MachoLink.Reloc (Record Numbering fold ADDEND subtractor signed24)
namespace MachoRelocPairs
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

abbrev Info := bald_macho_types.RelocationInfo

/-- A record as `Record.decode` reads it. -/
def row (r : Info) : Record :=
  ⟨r.r_address.val.toNat,r.r_info.val % 2^24,r.r_info.val/2^24 % 2 == 1,r.r_info.val/2^25 % 4,r.r_info.val/2^27 % 2 == 1,r.r_info.val/2^28⟩

def addend (x : PairedRelocation) : Int := (x.explicit_addend.map (·.value.val)).getD 0

/-- What an item says about the relocation at its place. The caller applies a
pair at its first half, and passes over the second. -/
def Says (n : Numbering) (relocs : Slice Info) (x : PairedRelocation) (f : MachoLink.Fixup) : Prop :=
  relocs.val[x.index.val]? = some x.reloc ∧ ∃ t, n.target (row x.reloc) = .ok t ∧
    match x.pairing with
    | .Single => f = ⟨(row x.reloc).offset,⟨(row x.reloc).code,2^(row x.reloc).length,(row x.reloc).pcrel,none⟩,t,addend x⟩
    | .Subtrahend (some m) => ∃ u, n.target (row m) = .ok u ∧
        f = ⟨(row x.reloc).offset,⟨0,2^(row x.reloc).length,false,some t⟩,u,addend x⟩
    | _ => False

def second (x : PairedRelocation) : Bool := match x.pairing with | .Minuend => true | _ => false

/-- The architectures of 64 bits. -/
def Speaks (d : Dialect) (arch : MachoLink.Arch) : Prop := (d = .Arm64 ∧ arch ≠ .x64) ∨ (d = .X86_64 ∧ arch = .x64)

theorem type_is (r : Info) : ∃ k, bald_macho_types.RelocationInfo.r_type r = ok k ∧ k.val = (row r).code := by
  refine ⟨_,by straight [bald_macho_types.RelocationInfo.r_type],?_⟩
  change (((r.r_info.bv >>> 28) &&& 15#32).setWidth 8).toNat = r.r_info.bv.toNat / 2^28
  have small : r.r_info.bv.toNat < 2^32 := r.r_info.bv.isLt
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (15#32).toNat = 2^4 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem addend_is (r : Info) : ∃ v, bald_macho_types.RelocationInfo.arm64_addend r = ok v ∧ v.val = signed24 (row r).number := by
  refine ⟨_,by straight [bald_macho_types.RelocationInfo.arm64_addend,bald_macho_types.RelocationInfo.symbolnum],?_⟩
  have number : r.r_info.val % 2^24 = (r.r_info.bv.setWidth 24).toNat := by rw [BitVec.toNat_setWidth]; rfl
  have cut : (((r.r_info.bv &&& 16777215#32) <<< 8).setWidth 32).sshiftRight 8 = (r.r_info.bv.setWidth 24).signExtend 32 := by
    refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
    simp only [BitVec.getLsbD_signExtend,BitVec.getLsbD_sshiftRight,BitVec.msb_eq_getLsbD_last]
    interval_cases k <;> simp
  have same (y : Std.I32) : (core.convert.num.FromI64I32.from y).val = y.val := by simp
  rw [same]
  change ((((r.r_info.bv &&& 16777215#32) <<< 8).setWidth 32).sshiftRight 8).toInt = signed24 (r.r_info.val % 2^24)
  rw [cut,number,BitVec.toInt_signExtend_of_le (by decide),BitVec.toInt_eq_toNat_cond,signed24]
  have := (r.r_info.bv.setWidth 24).isLt
  split_ifs <;> omega

abbrev next := PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next
abbrev round := PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body
abbrev rounds := PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop

def isArm (d : Dialect) : Bool := match d with | .Arm64 => true | _ => false

variable {relocs : Slice Info} {d : Dialect} {arch : MachoLink.Arch}

theorem next_is (k : Std.Usize) (b : Bool) (speaks : Speaks d arch) :
    next ⟨relocs,k,d,b⟩ = (do
      let (o,i,b) ← rounds relocs k d b (isArm d) none
      ok (o,⟨relocs,i,d,b⟩)) := by
  rcases speaks with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    simp [next,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next,isArm,
      Dialect.Insts.CoreCmpPartialEqDialect.eq,lift,Aeneas.Std.Discriminant.read_discriminant,
      SharedTypes.bald_macho_read.pairs.Dialect.read_discriminant]

private theorem after {k : Std.Usize} {r : Info} (here : relocs.val[k.val]? = some r) :
    ∃ i, k + 1#usize = ok i ∧ Std.Usize.wrapping_add k 1#usize = i ∧ i.val = k.val + 1 := by
  have := (List.getElem?_eq_some_iff.mp here).1
  have := relocs.property
  exact Straight.plusSize k 1#usize (by change k.val + 1 ≤ _; omega)

private theorem got {k : Std.Usize} {o : Option Info} (here : relocs.val[k.val]? = o) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Info) relocs k = ok o := by
  simp only [core.slice.Slice.get,core.slice.index.Usize.get]
  exact congrArg ok here

private theorem code_is {r : Info} {k : Std.U8} (v : k.val = (row r).code) (t : Std.U8) : k = t ↔ (row r).code = t.val :=
  ⟨fun h => by rw [← v,h],fun h => UScalar.eq_of_val_eq (v.trans h)⟩

/-- A round over an ADDEND goes on. -/
theorem over {k : Std.Usize} {r : Info} (here : relocs.val[k.val]? = some r) (speaks : Speaks d arch)
    (stated : arch ≠ .x64 ∧ (row r).code = ADDEND) (b : Bool) (e : Option ExplicitAddend) :
    ∃ i v, i.val = k.val + 1 ∧ v.val = signed24 (row r).number ∧
      round relocs d b (isArm d) k e = ok (.cont (i,some ⟨k,v⟩)) := by
  obtain ⟨i,p,p',vi⟩ := after here
  obtain ⟨t,typed,vt⟩ := type_is r
  obtain ⟨v,adds,vv⟩ := addend_is r
  have arm : isArm d = true := by
    rcases speaks with ⟨rfl,_⟩ | ⟨rfl,h⟩
    · rfl
    · exact absurd h stated.1
  have test : t = 10#u8 := (code_is vt _).mpr stated.2
  subst test
  refine ⟨i,v,vi,vv,?_⟩
  simp only [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,bind_ok,
    core.option.Try.branch,p,p',lift,arm,ite_true,typed,bald_macho_types.ARM64_RELOC_ADDEND,adds]

/-- The last round, over any other record. -/
theorem item {k : Std.Usize} {r : Info} (here : relocs.val[k.val]? = some r) (speaks : Speaks d arch)
    (single : ¬(arch ≠ .x64 ∧ (row r).code = ADDEND)) (e : Option ExplicitAddend) :
    ∃ i, i.val = k.val + 1 ∧
      round relocs d true (isArm d) k e = ok (.done (some ⟨k,r,e,.Minuend⟩,i,false)) ∧
      ((row r).code ≠ subtractor arch → round relocs d false (isArm d) k e = ok (.done (some ⟨k,r,e,.Single⟩,i,false))) ∧
      (∀ o, (row r).code = subtractor arch → minuend relocs i (isArm d) = ok o →
        round relocs d false (isArm d) k e = ok (.done (some ⟨k,r,e,.Subtrahend o⟩,i,true))) := by
  obtain ⟨i,p,p',vi⟩ := after here
  obtain ⟨t,typed,vt⟩ := type_is r
  refine ⟨i,vi,?_⟩
  rcases speaks with ⟨rfl,arm⟩ | ⟨rfl,rfl⟩
  · have other : ¬t = 10#u8 := fun h => single ⟨arm,(code_is vt _).mp h⟩
    have sub : (t = 1#u8) ↔ (row r).code = subtractor arch := by
      rw [code_is vt]
      cases arch <;> first | exact absurd rfl arm | exact Iff.rfl
    refine ⟨?_,fun h => ?_,fun o h more => ?_⟩
    · simp [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,
        core.option.Try.branch,p,p',lift,isArm,typed,bald_macho_types.ARM64_RELOC_ADDEND,other,core.mem.take,
        core.default.DefaultBool.default]
    · have no : ¬t = 1#u8 := fun x => h (sub.mp x)
      simp [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,
        core.option.Try.branch,p,p',lift,isArm,typed,bald_macho_types.ARM64_RELOC_ADDEND,bald_macho_types.ARM64_RELOC_SUBTRACTOR,
        other,no,core.mem.take,core.default.DefaultBool.default]
    · have yes : t = 1#u8 := sub.mpr h
      replace more : minuend relocs i true = ok o := more
      simp [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,
        core.option.Try.branch,p,p',lift,isArm,typed,bald_macho_types.ARM64_RELOC_ADDEND,bald_macho_types.ARM64_RELOC_SUBTRACTOR,
        yes,core.mem.take,core.default.DefaultBool.default,more]
  · have sub : (t = 5#u8) ↔ (row r).code = subtractor .x64 := by rw [code_is vt]; exact Iff.rfl
    refine ⟨?_,fun h => ?_,fun o h more => ?_⟩
    · simp [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,
        core.option.Try.branch,p,p',lift,isArm,typed,core.mem.take,core.default.DefaultBool.default]
    · have no : ¬t = 5#u8 := fun x => h (sub.mp x)
      simp [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,
        core.option.Try.branch,p,p',lift,isArm,typed,bald_macho_types.X86_64_RELOC_SUBTRACTOR,no,core.mem.take,
        core.default.DefaultBool.default]
    · have yes : t = 5#u8 := sub.mpr h
      replace more : minuend relocs i false = ok o := more
      simp [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,
        core.option.Try.branch,p,p',lift,isArm,typed,bald_macho_types.X86_64_RELOC_SUBTRACTOR,yes,core.mem.take,
        core.default.DefaultBool.default,more]

/-- Past the last record. -/
theorem ends {k : Std.Usize} (here : relocs.val[k.val]? = none) (b arm : Bool) (e : Option ExplicitAddend) :
    round relocs d b arm k e = ok (.done (none,k,b)) := by
  simp only [round,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body,got here,bind_ok,
    core.option.Try.branch,core.option.FromResidual.from_residual]

/-- The second half that `next` reads ahead for. -/
theorem minuend_is {k : Std.Usize} {m : Info} (here : relocs.val[k.val]? = some m) (speaks : Speaks d arch)
    (single : ¬(arch ≠ .x64 ∧ (row m).code = ADDEND)) : minuend relocs k (isArm d) = ok (some m) := by
  obtain ⟨inside,at_k⟩ := List.getElem?_eq_some_iff.mp here
  let key (r : Info) : Bool := !(isArm d && (row r).code == 10)
  have call (x : Info) : minuend.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoBool.call_mut (isArm d) x =
      ok (key x,isArm d) := by
    obtain ⟨t,typed,vt⟩ := type_is x
    have test : (t = 10#u8) ↔ (row x).code = 10 := code_is vt _
    cases h : isArm d <;>
      simp [minuend.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoBool.call_mut,key,h,typed,
        bald_macho_types.ARM64_RELOC_ADDEND,test,beq_eq_decide]
  have good : key m = true := by
    rcases speaks with ⟨rfl,arm⟩ | ⟨rfl,_⟩
    · have : ¬(row m).code = 10 := fun h => single ⟨arm,h⟩
      simp [key,isArm,this]
    · rfl
  let tail := relocs.drop k
  have rest : tail.val = m :: relocs.val.drop (k.val+1) := by
    refine (Slice.from_val _ _).trans ?_
    rw [List.drop_eq_getElem_cons inside,at_k]
  have yields := Iterator.Yields.copied (Iterator.Yields.ofSlice tail 0) bald_macho_types.RelocationInfo.Insts.CoreMarkerCopy
  obtain ⟨j,found,_⟩ := yields.find
    minuend.closure.Insts.CoreOpsFunctionFnMutTupleShared2RelocationInfoBool (isArm d) key (fun x _ => call x)
  rw [List.drop_zero,rest,List.find?_cons_of_pos good] at found
  have cut : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Info) relocs ⟨k⟩ = ok (some tail) := by
    have : k.val ≤ relocs.length := Nat.le_of_lt inside
    simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,this,tail]
  simp only [minuend,cut,bind_ok,core.option.Try.branch,core.slice.Slice.iter,Iterator.copied.default]
  change (Iterator.find.default _ _ _ _ >>= _) = _
  rw [found]; simp

/-- The table from its record `k` on, as the reference reads it. -/
def tail (relocs : Slice Info) (k : Std.Usize) : List Record := (relocs.val.drop k.val).map row

private theorem split {k : Std.Usize} {r : Record} {rest : List Record} (h : tail relocs k = r :: rest) :
    ∃ x, relocs.val[k.val]? = some x ∧ row x = r ∧ ∀ i : Std.Usize, i.val = k.val + 1 → tail relocs i = rest := by
  have inside : k.val < relocs.val.length := by
    by_contra out
    rw [tail,List.drop_eq_nil_of_le (Nat.le_of_not_lt out)] at h; cases h
  rw [tail,List.drop_eq_getElem_cons inside,List.map_cons,List.cons.injEq] at h
  exact ⟨_,List.getElem?_eq_getElem inside,h.1,fun i vi => by rw [tail,vi]; exact h.2⟩

/-- What the iterator at record `k` gives, for fixups that the reference reads there. -/
def Gives (n : Numbering) (relocs : Slice Info) (d : Dialect) (k : Std.Usize) (fs : List MachoLink.Fixup) : Prop :=
  ∃ items, IteratorStream.Reads next ⟨relocs,k,d,false⟩ items ∧
    List.Forall₂ (Says n relocs) (items.filter fun x => !second x) fs

variable {n : Numbering} {size : Nat}

/-- An item, whose addend was read already, and all after it. -/
theorem joined {s : PairedRelocations} {k : Std.Usize} {e : Option ExplicitAddend} {value : Int} {before : MachoLink.Reloc.Before}
    {r : Record} {rest : List Record} {fs : List MachoLink.Fixup} (speaks : Speaks d arch)
    (known : MachoRelocRows.Known before value) (worth : (e.map (·.value.val)).getD 0 = value)
    (starts : next s = (do
      let (o,i,b) ← rounds relocs k d false (isArm d) e
      ok (o,⟨relocs,i,d,b⟩)))
    (here : tail relocs k = r :: rest) (single : ¬(arch ≠ .x64 ∧ r.code = ADDEND)) (h : fold arch n size before (r :: rest) = .ok fs)
    (more : ∀ i fs, k.val < i.val → fold arch n size .nothing (tail relocs i) = .ok fs → Gives n relocs d i fs) :
    ∃ items, IteratorStream.Reads next s items ∧
      List.Forall₂ (Says n relocs) (items.filter fun x => !second x) fs := by
  obtain ⟨x,at_k,rfl,after_k⟩ := split here
  obtain ⟨i,vi,_,alone,paired⟩ := item at_k speaks single e
  obtain ⟨t,named,⟨other,fs',read,rfl⟩ | ⟨sub,m,rest',u,fs',rfl,code,offset,length,named',read,rfl⟩⟩ :=
    MachoRelocRows.first known single h
  · rw [← after_k i vi] at read
    obtain ⟨items,yields,all⟩ := more i fs' (by omega) read
    refine ⟨⟨k,x,e,.Single⟩ :: items,.cons (j := ⟨relocs,i,d,false⟩) ?_ yields,?_⟩
    · rw [starts,rounds,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop,
        LoopRounds.last (alone other)]
      simp
    · exact .cons ⟨at_k,t,named,by simp only [addend,worth]⟩ all
  · obtain ⟨y,at_i,rfl,after_i⟩ := split (after_k i vi)
    have single' : ¬(arch ≠ .x64 ∧ (row y).code = ADDEND) := by rw [code]; exact fun h => by cases h.2
    obtain ⟨j,vj,minus,_⟩ := item at_i speaks single' none
    rw [← after_i j vj] at read
    obtain ⟨items,yields,all⟩ := more j fs' (by omega) read
    refine ⟨⟨k,x,e,.Subtrahend (some y)⟩ :: ⟨i,y,none,.Minuend⟩ :: items,
      .cons (j := ⟨relocs,i,d,true⟩) ?_ (.cons (j := ⟨relocs,j,d,false⟩) ?_ yields),?_⟩
    · rw [starts,rounds,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop,
        LoopRounds.last (paired _ sub (minuend_is at_i speaks single'))]
      simp
    · rw [next_is i true speaks,rounds,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop,
        LoopRounds.last minus]
      simp
    · exact .cons ⟨at_k,t,named,u,named',by simp only [addend,worth,offset,length]⟩ all

theorem reads (speaks : Speaks d arch) (k : Std.Usize) (fs : List MachoLink.Fixup)
    (h : fold arch n size .nothing (tail relocs k) = .ok fs) : Gives n relocs d k fs := by
  generalize left : relocs.val.length - k.val = c
  induction c using Nat.strong_induction_on generalizing k fs with
  | _ c ih =>
    cases rows : tail relocs k with
    | nil =>
      rw [rows,fold.eq_def] at h; cases h
      have out : relocs.val[k.val]? = none := by
        rw [tail,List.map_eq_nil_iff,List.drop_eq_nil_iff] at rows
        exact List.getElem?_eq_none rows
      refine ⟨[],.nil (j := ⟨relocs,k,d,false⟩) ?_,.nil⟩
      rw [next_is k false speaks,rounds,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop,
        LoopRounds.last (ends out _ _ _)]
      simp
    | cons r rest =>
      rw [rows] at h
      obtain ⟨x,at_k,rfl,after_k⟩ := split rows
      have inside := (List.getElem?_eq_some_iff.mp at_k).1
      by_cases states : arch ≠ .x64 ∧ (row x).code = ADDEND
      · obtain ⟨m,rest',rfl,single,h⟩ := MachoRelocRows.stated states h
        obtain ⟨i,v,vi,vv,goes⟩ := over at_k speaks states false none
        refine joined (e := some ⟨k,v⟩) speaks (.inr ⟨_,rfl⟩) vv ?_ (after_k i vi) single h
          fun j fs far read => ih _ (by omega) j fs read rfl
        rw [next_is k false speaks,rounds,PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop,
          LoopRounds.more goes]
        rfl
      · exact joined speaks (.inl ⟨rfl,rfl⟩) rfl (next_is k false speaks) rows states h
          fun j fs far read => ih _ (by omega) j fs read rfl

/-- The CPU types of the reference's architectures. -/
def cputype (arch : MachoLink.Arch) : Std.I32 := match arch with | .x64 => 16777223#i32 | _ => 16777228#i32

/-- For a table that the reference reads, Bald's iterator gives the same
fixups in the same order, and marks the second half of each pair. -/
theorem pairs_exact (relocs : Slice Info) (arch : MachoLink.Arch) (n : Numbering) (size : Nat) (fs : List MachoLink.Fixup)
    (h : fold arch n size .nothing (relocs.val.map row) = .ok fs) :
    ∃ s items, paired_relocations relocs (cputype arch) = ok s ∧
      IteratorStream.Reads next s items ∧
      List.Forall₂ (Says n relocs) (items.filter fun x => !second x) fs := by
  cases arch with
  | x64 =>
    obtain ⟨items,all⟩ := reads (d := .X86_64) (.inr ⟨rfl,rfl⟩) 0#usize fs h
    exact ⟨_,items,rfl,all⟩
  | _ =>
    obtain ⟨items,all⟩ := reads (d := .Arm64) (.inl ⟨rfl,by decide⟩) 0#usize fs h
    exact ⟨_,items,rfl,all⟩
#print axioms pairs_exact

end MachoRelocPairs
