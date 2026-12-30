import CoffHeader
import ShortImport

/-! What a member of a library is, by its first bytes. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_archive
open Stub (field unsigned)
open LinkBytes (bytes raw)
open Relr.Elf (number)
open CoffRecords
namespace ArchiveContents
set_option linter.unusedSimpArgs false

/-- The Lean linker's test for a file without a machine, in numbers. -/
theorem anonymous_exact (l : List Std.U8) : PeLink.anonymous (bytes l) = true ↔ 4 ≤ l.length ∧ number (bytes l) 0 2 = 0 ∧ number (bytes l) 2 2 = 0xffff := by
  unfold PeLink.anonymous
  rw [show (4 : Nat) = 0+4 from rfl,LinkFields.bytes_extract,ByteArray.toList_eq_data]
  have listed : (bytes (field l 0 (0+4))).data.toList = (field l 0 4).map raw := by simp [bytes]
  rw [listed]
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,l⟩⟩⟩⟩
  · simp [field]
  · simp [field]
  · simp [field]
  · simp [field]
  · rw [LinkFields.number_unsigned _ 0 2 (by simp),LinkFields.number_unsigned _ 2 2 (by simp)]
    have ha := a.bv.isLt; have hb := b.bv.isLt; have hc := c.bv.isLt; have hd := d.bv.isLt
    have ha : a.val < 256 := by simpa using ha
    have hb : b.val < 256 := by simpa using hb
    have hc : c.val < 256 := by simpa using hc
    have hd : d.val < 256 := by simpa using hd
    have at_ (x : Std.U8) (n : UInt8) : raw x = n ↔ x.val = n.toNat := by
      constructor
      · rintro rfl; rfl
      · intro h; exact UInt8.toNat.inj h
    simp only [field,List.drop_zero,List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,beq_iff_eq,List.cons.injEq,and_true,at_,unsigned,List.drop_succ_cons,
      List.length_cons]
    show a.val = 0 ∧ b.val = 0 ∧ c.val = 255 ∧ d.val = 255 ↔ _
    omega

/-- A record that the file has no room for. -/
theorem record_none {N : Std.Usize} (d : Slice Std.U8) (short : d.val.length < N.val) : bald_binary_read.FixedRecord.at N d 0#usize = ok none := by
  have none_ : bald_binary_read.slice d 0#usize N = ok none := by
    have spec := Usize.checked_add_bv_spec 0#usize N
    unfold bald_binary_read.slice bald_binary_read.range_end
    cases e : Usize.checked_add 0#usize N with
    | none => simp [lift,e,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]
    | some z =>
      rw [e] at spec; simp at spec
      have : ¬ z.val ≤ d.val.length := by omega
      simp [lift,e,core.option.Option.filter,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,this,core.option.Try.branch,
        core.option.FromResidual.from_residual]
  unfold bald_binary_read.FixedRecord.at
  simp only [none_,core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]

theorem contents_exact {path : String} {body : Slice Std.U8} {i : PeLink.Input} {m : Member} (known : PeLink.foreign (bytes body.val) = none)
    (lean : PeLink.readMember path (bytes body.val) = .ok i) (run : contents body = ok (.Ok m)) :
    (∃ o, i = .object o ∧ PeLink.readObject path (bytes body.val) = .ok o ∧ m = .Coff body) ∨
    ∃ f r, i = .import f ∧ m = .Import body ∧ parse_short_import_ref body = ok (.Ok r) ∧ ShortImport.Same r f := by
  have big := CoffHeader.big_exact body
  unfold contents at run
  rw [big,bind_ok] at run
  have size := LinkBytes.bytes_size body.val
  -- Whether the file has no machine, as Bald asks.
  have first : (if PeLink.isBig (bytes body.val) = true then ok false else do
      let o ← bald_binary_read.FixedRecord.at 4#usize body 0#usize
      core.option.Option.is_some_and contents.closure.Insts.CoreOpsFunctionFnOnceTupleFixedRecord14Bool o ()) =
      ok (PeLink.anonymous (bytes body.val) && !PeLink.isBig (bytes body.val)) := by
    cases b : PeLink.isBig (bytes body.val) with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true,ite_false,Bool.not_false,Bool.and_true]
      by_cases short : body.val.length < 4
      · rw [record_none body (by simpa using short),bind_ok]
        have : PeLink.anonymous (bytes body.val) = false := by
          rw [Bool.eq_false_iff]; intro h; have := ((anonymous_exact _).mp h).1; omega
        rw [this]; rfl
      · obtain ⟨r,got,is⟩ := record_at (N := 4#usize) body 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
        obtain ⟨u,r0,e0⟩ := u16_at is 0#usize (by simp) (by simp)
        obtain ⟨v,r2,e2⟩ := u16_at is 2#usize (by simp) (by simp)
        simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at e0 e2
        rw [got,bind_ok]
        simp only [core.option.Option.is_some_and,contents.closure.Insts.CoreOpsFunctionFnOnceTupleFixedRecord14Bool,
          contents.closure.Insts.CoreOpsFunctionFnOnceTupleFixedRecord14Bool.call_once,r0,r2,bind_ok,bind_tc_ok]
        have hu : u = 0#u16 ↔ u.val = 0 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
        have hv : v = 65535#u16 ↔ v.val = 0xffff := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
        have both := anonymous_exact body.val
        rw [← e0,← e2] at both
        split
        · rename_i z
          congr 1
          rw [Bool.eq_iff_iff,both,decide_eq_true_eq,hv]
          have := hu.mp z; omega
        · rename_i z
          congr 1
          rw [eq_comm,Bool.eq_false_iff]
          intro h; exact z (hu.mpr (both.mp h).2.1)
  rw [first,bind_ok] at run
  unfold PeLink.readMember at lean
  rw [PeLink.label_ok] at lean
  cases anon : (PeLink.anonymous (bytes body.val) && !PeLink.isBig (bytes body.val)) with
  | false =>
    rw [anon] at run lean
    simp only [Bool.false_eq_true,ite_false] at run lean
    obtain ⟨o,read,lean⟩ := CoreLink.bind_ok.mp lean
    cases lean
    exact .inl ⟨o,rfl,read,by simpa using run.symm⟩
  | true =>
    rw [anon] at run lean
    simp only [ite_true] at run lean
    obtain ⟨f,read,lean⟩ := CoreLink.bind_ok.mp lean
    cases lean
    right
    obtain ⟨machine,_,_,fits,_⟩ := PeLink.readImport_ok read
    rw [size] at fits
    obtain ⟨r8,got8,is8⟩ := record_at (N := 8#usize) body 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨u,r6,e6⟩ := u16_at is8 6#usize (by simp) (by simp)
    obtain ⟨r6',got6,is6⟩ := record_at (N := 6#usize) body 0#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    obtain ⟨v,r4,e4⟩ := u16_at is6 4#usize (by simp) (by simp)
    simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at e6 e4
    have other : (decide (u = IMAGE_FILE_MACHINE_ARM64X)) = false := by
      rw [decide_eq_false_iff_not]
      intro e
      rw [← e6,e] at machine
      simp [IMAGE_FILE_MACHINE_ARM64X,PeLink.machineOf] at machine
    have version : (v != 0#u16) = false := by
      rw [bne_eq_false_iff_eq]
      refine UScalar.eq_of_val_eq (e4.trans ?_)
      simp only [Bool.and_eq_true,Bool.not_eq_true'] at anon
      unfold PeLink.foreign at known
      rw [anon.1,anon.2] at known
      have zeros : (((bytes body.val).extract 4 6).toList == [0,0]) = true := by
        by_contra no
        simp [no] at known
      have zeros := beq_iff_eq.mp zeros
      rw [show (6 : Nat) = 4+2 from rfl,LinkFields.bytes_extract,ByteArray.toList_eq_data] at zeros
      rw [LinkFields.number_unsigned _ 4 2 (by omega)]
      have listed : (bytes (field body.val 4 2)).data.toList = (field body.val 4 2).map raw := by simp [bytes]
      rw [listed] at zeros
      obtain ⟨x,l,e,hx,hl⟩ := List.map_eq_cons_iff.mp zeros
      obtain ⟨y,l',e',hy,hl'⟩ := List.map_eq_cons_iff.mp hl
      rw [e,e',List.map_eq_nil_iff.mp hl']
      have at_ (x : Std.U8) (h : raw x = 0) : x.val = 0 := congrArg UInt8.toNat h
      simp only [unsigned,at_ x hx,at_ y hy]; rfl
    rw [got8,bind_ok] at run
    simp only [core.option.Option.is_some_and,contents.closure_1.Insts.CoreOpsFunctionFnOnceTupleFixedRecord18Bool,
      contents.closure_1.Insts.CoreOpsFunctionFnOnceTupleFixedRecord18Bool.call_once,r6,other,Bool.false_eq_true,ite_false,got6,
      contents.closure_2.Insts.CoreOpsFunctionFnOnceTupleFixedRecord16Bool,contents.closure_2.Insts.CoreOpsFunctionFnOnceTupleFixedRecord16Bool.call_once,r4,version,
      bind_ok,bind_tc_ok] at run
    obtain ⟨r,parsed,run⟩ := CoffHeader.back run
    obtain ⟨cf,branch,run⟩ := CoffHeader.back run
    cases r with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
    | Ok r =>
    simp [core.result.Result.Insts.CoreOpsTry.branch] at branch; subst branch
    exact ⟨f,r,rfl,by simpa using run.symm,parsed,ShortImport.import_exact parsed read⟩

#print axioms anonymous_exact
#print axioms contents_exact
end ArchiveContents
