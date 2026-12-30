import MachoCellPlaces
import MachoStubTable

/-! Bald writes one stub after another, each for the cell of its name. -/
open Aeneas Aeneas.Std Result bald_macho_link_image bald_macho_link_image.bald_macho_stubs PartialLoop
open bald_macho_names (NameId)
open MachoLink.Tables (stub stubSize writeStubs)
open MachoBytes (raw splice)
namespace MachoStubLoop
open MachoCellPlaces
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

/-- The architectures that the claim is about. -/
def Is (arch : bald_macho_core.Arch) (a : MachoLink.Arch) : Prop := (arch = .Arm64 ∧ a = .arm64) ∨ (arch = .X86_64 ∧ a = .x64)

/-- Bald writes the stub of the claim, or refuses. -/
theorem one_is {arch : bald_macho_core.Arch} {a : MachoLink.Arch} (is : Is arch a) {out : Slice Std.U8} {field : Std.Usize} {v slot : Std.U64}
    (room : field.val + stubSize a ≤ out.val.length) (aligned : slot.val % 8 = 0) (low : v.val < 2^62) (low' : slot.val < 2^62) :
    Gives (write_stub out arch field v slot) fun r => r.1 = .Ok () →
      ∃ code, stub a v.val slot.val = .ok code ∧ code.length = stubSize a ∧ raw r.2.val = splice (raw out.val) field.val code := by
  unfold write_stub
  refine Gives.step fun ⟨o,out'⟩ run => ?_
  refine Gives.step fun r say => Gives.ret fun good => ?_
  dsimp only at good
  subst good
  have made : o = some () := by
    cases o with
    | some u => rfl
    | none =>
      simp only [core.option.Option.ok_or_else] at say
      obtain ⟨_,_,say⟩ := bound say
      cases ParseRun.same say
  subst made
  have long {code} (h : stub a v.val slot.val = .ok code) : code.length = stubSize a := by
    simpa using (MachoLink.Tables.readStub_holds h (MachoLink.Tables.holds_file code)).1
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨r,after,again,held⟩ := MachoStubTable.import_arm64 out field v slot room aligned (by omega) (by omega)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same (run.symm.trans again))
    cases code : stub .arm64 v.val slot.val with
    | ok c => rw [code] at held; exact ⟨c,rfl,long code,held.2⟩
    | error e => rw [code] at held; cases held.1
  · obtain ⟨r,after,again,held⟩ := MachoStubTable.import_x86_64 out field v slot room (by omega) (by omega)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same (run.symm.trans again))
    cases code : stub .x64 v.val slot.val with
    | ok c => rw [code] at held; exact ⟨c,rfl,long code,held.2⟩
    | error e => rw [code] at held; cases held

/-- The cell of a stub: of an import, or else of a weak definition of this image. -/
def cell (x : bald_macho_core.Imports) (n : Std.U32) : Option Std.U64 := (x.got n).or (x.local_got n)

theorem cell_is {x : bald_macho_core.Imports} {n : NameId} : Gives (image.stub_slot x n) fun r => ∀ a, r = .Ok a → cell x n = some a := by
  intro r run a is
  subst is
  unfold cell
  simp only [image.stub_slot,bald_macho_name_map.NameMap.get,bind_ok,core.option.Option.Insts.AnyhowContextTNever.context] at run
  cases one : x.got n with
  | some b =>
    rw [one] at run
    simpa [core.option.Option.or_else,core.option.Option.copied] using run
  | none =>
    rw [one] at run
    simp only [core.option.Option.or_else,image.stub_slot.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared2U64,
      image.stub_slot.closure.Insts.CoreOpsFunctionFnOnceTupleOptionShared2U64.call_once,bald_macho_name_map.NameMap.get,uncurry,bind_ok] at run
    cases two : x.local_got n with
    | some b => rw [two] at run; simpa [core.option.Option.copied] using run
    | none => rw [two] at run; simp [core.option.Option.copied] at run

theorem write_more {a : MachoLink.Arch} {slot : Nat} {code : List UInt8} : ∀ {slots : List Nat} {v : Nat} {l : List UInt8}, writeStubs a v slots = .ok l →
    stub a (v + slots.length * stubSize a) slot = .ok code → writeStubs a v (slots ++ [slot]) = .ok (l ++ code)
  | [], v, l, h, one => by
    cases h
    simp only [List.length_nil,Nat.zero_mul,Nat.add_zero] at one
    simp [writeStubs,one]
  | s :: r, v, l, h, one => by
    simp only [writeStubs,CoreLink.bind_ok,MachoLink.Tables.pure_ok] at h
    obtain ⟨c,first,m,rest,rfl⟩ := h
    have := write_more rest (by rw [← one]; simp only [List.length_cons,Nat.succ_mul]; congr 1; omega)
    simp only [List.cons_append,writeStubs,first,this]
    simp

theorem usize_max : Std.Usize.max < 2^UScalarTy.Usize.numBits ∧ Std.Usize.max < 2^64 := by
  have := System.Platform.numBits_eq
  have max : Std.Usize.max = 2^System.Platform.numBits - 1 := by simp [Std.Usize.max,Usize.numBits]
  rw [max]
  change _ < 2^System.Platform.numBits ∧ _
  rcases this with h | h <;> rw [h] <;> decide

/-- **Bald writes the stubs** of a section as the claim's table has them: number `i` for the cell of name `i`. -/
theorem stubs_written {arch : bald_macho_core.Arch} {a : MachoLink.Arch} (is : Is arch a) {out : Slice Std.U8} {sec : bald_macho_ids.OutputSectionId}
    {s : bald_macho_core.OutSec} {outs : Slice bald_macho_core.OutSec} {start : Std.U64} {size : Std.Usize} {names : Slice NameId} {x : bald_macho_core.Imports}
    (sect : outs.val[sec.val]? = some s) (wide : size.val = stubSize a) (low : start.val + names.val.length * stubSize a < 2^62)
    (room : s.offset.val + names.val.length * stubSize a ≤ out.val.length)
    (cells : ∀ n ∈ names.val, ∀ c, cell x n = some c → c.val % 8 = 0 ∧ c.val < 2^62) :
    Gives (image.write_stubs out arch (some sec,start) size names x outs) fun r => r.1 = .Ok () →
      ∃ (slots : List Nat) (bytes : List UInt8), slots.length = names.val.length ∧ (∀ (i : Nat) (n : NameId), names.val[i]? = some n → ∃ c, cell x n = some c ∧ slots[i]? = some c.val) ∧
        writeStubs a start.val slots = .ok bytes ∧ bytes.length = names.val.length * stubSize a ∧ raw r.2.val = splice (raw out.val) s.offset.val bytes := by
  have small : 0 < stubSize a ∧ stubSize a ≤ 16 := by cases a <;> decide
  unfold image.write_stubs
  simp only [uncurry]
  refine Gives.step fun i cast => Gives.step fun s' got => Gives.step fun base off => ?_
  have vi : i.val = sec.val := by rw [← ParseRun.same cast]; exact ParseRun.widened _
  obtain rfl : s = s' := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,vi,sect] at got
    exact ParseRun.same got
  have vb : base.val = s.offset.val := by rw [← ParseRun.same off]; exact U32.cast_U64_val_eq _
  simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  unfold image.write_stubs_loop
  refine Gives.loops (fun y => ∃ (k : Nat) (slots : List Nat) (bytes : List UInt8), At names y.1 k ∧ slots.length = k ∧
    (∀ (i : Nat) (n : NameId), i < k → names.val[i]? = some n → ∃ c, cell x n = some c ∧ slots[i]? = some c.val) ∧
    writeStubs a start.val slots = .ok bytes ∧ bytes.length = k * stubSize a ∧ raw y.2.val = splice (raw out.val) s.offset.val bytes ∧ y.2.val.length = out.val.length) ?_
    ⟨0,[],[],starts names,rfl,fun _ _ h => absurd h (by omega),rfl,by simp,by simp [splice],rfl⟩
  rintro ⟨it,cur⟩ ⟨k,slots,bytes,here,count,known,made,long,held,same⟩
  dsimp only at here held same ⊢
  unfold image.write_stubs_loop.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  rcases item_is here _ next with ⟨no,all⟩ | ⟨n,some_,at_,on⟩
  · dsimp only at no; subst no
    subst all
    exact Gives.ret fun _ => ⟨slots,bytes,count,fun i n h => known i n (List.getElem?_eq_some_iff.mp h).1 h,made,long,held⟩
  · dsimp only at some_ on; subst some_
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have top : out.val.length ≤ Std.Usize.max := out.property
    have more : (k+1) * stubSize a ≤ names.val.length * stubSize a := Nat.mul_le_mul_right _ lt
    rw [Nat.succ_mul] at more
    obtain ⟨w,mul,mul',vw⟩ := Straight.timesSize it.count size (by rw [here.2.1,wide]; omega)
    rw [here.2.1,wide] at vw
    have ww := ParseRun.widened64 w
    obtain ⟨v,add,add',vv⟩ := Straight.plus64 start (UScalar.cast .U64 w) (by rw [most,ww,vw]; omega)
    obtain ⟨f,sum,sum',vf⟩ := Straight.plus64 base (UScalar.cast .U64 w) (by
      rw [most,ww,vw,vb]
      have : out.val.length < 2^64 := Nat.lt_of_le_of_lt top usize_max.2
      have := s.offset.hBounds
      have : Std.U32.max = 2^32 - 1 := by simp [Std.U32.max,U32.numBits]
      omega)
    have field : (UScalar.cast .Usize f : Std.Usize).val = s.offset.val + k * stubSize a := by
      rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (show f.val ≤ out.val.length by rw [vf,ww,vw,vb]; omega) (Nat.lt_of_le_of_lt top usize_max.1)),vf,ww,vw,vb]
    simp only [uncurry,lift,bind_ok,mul,mul',add,add',sum,sum']
    refine Gives.step fun r slot => ?_
    cases r with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine Gives.step fun r3 failed => Gives.ret fun good => ?_
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at failed
      obtain ⟨_,_,failed⟩ := bound failed
      rw [← ParseRun.same failed] at good; cases good
    | Ok c =>
      have cell_ := cell_is _ slot c rfl
      obtain ⟨aligned,near⟩ := cells n (List.mem_of_getElem? at_) c cell_
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine Gives.step fun ⟨r1,after⟩ run => ?_
      have one := one_is is (by rw [field,same]; omega) aligned (by rw [vv,ww,vw]; omega) near _ run
      dsimp only at one
      cases r1 with
      | Err e =>
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        refine Gives.step fun r3 failed => Gives.ret fun good => ?_
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at failed
        obtain ⟨_,_,failed⟩ := bound failed
        rw [← ParseRun.same failed] at good; cases good
      | Ok u =>
        obtain ⟨code,made1,size1,put⟩ := one rfl
        simp only [uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        refine Gives.ret ⟨k+1,slots ++ [c.val],bytes ++ code,on,by simp [count],?_,?_,?_,?_,?_⟩
        · intro i m li hi
          by_cases last : i = k
          · subst last
            rw [at_] at hi; cases hi
            exact ⟨c,cell_,by rw [← count]; simp⟩
          · obtain ⟨d,x1,x2⟩ := known i m (by omega) hi
            exact ⟨d,x1,by rw [List.getElem?_append_left (by omega)]; exact x2⟩
        · exact write_more made (by rw [count]; rw [vv,ww,vw] at made1; exact made1)
        · rw [List.length_append,long,size1,Nat.succ_mul]
        · dsimp only
          rw [put,held,field]
          exact MachoBytes.splice_next (by simp; omega) (by rw [long])
        · have := congrArg List.length put
          rw [MachoBytes.splice_length (by rw [field,size1]; simp; omega)] at this
          simpa [same] using this

#print axioms one_is
#print axioms cell_is
#print axioms stubs_written

end MachoStubLoop
