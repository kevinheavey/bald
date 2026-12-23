import HeaderFields

/-! The parts of the PE header writer that can fail or that depend on the size of the image: the image base, the stack and heap sizes and the
data directories. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore HeaderFields
namespace HeaderParts
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem narrowed (v : Std.U64) : ∃ r, core.convert.num.TryFromU32U64.try_from v = ok r ∧
    ((∃ x : Std.U32, r = .Ok x ∧ x.val = v.val) ∨ (∃ e, r = .Err e) ∧ 2^32 ≤ v.val) := by
  obtain ⟨r,run,fits,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  refine ⟨r,run,?_⟩
  by_cases h : v.val < 2^32
  · obtain ⟨x,rfl,is⟩ := fits (by scalar_tac)
    exact .inl ⟨x,rfl,is⟩
  · exact .inr ⟨⟨_,wide (by scalar_tac)⟩,by omega⟩

/-- The magic number and the image base. -/
def base (pe32 : Bool) (b data : Nat) : List Field := if pe32 then [(0,2,0x10b),(24,4,data),(28,4,b)] else [(0,2,0x20b),(24,8,b)]

theorem base_run (file : Slice Std.U8) (opt : Std.Usize) (b : Std.U64) (pe32 : Bool) (data : Std.U32) (room : opt.val + 32 ≤ file.val.length) :
    ∃ a r, write_base file opt b pe32 data = ok (a,r) ∧ r.val.length = file.val.length ∧ (a = .Ok () → Adds opt.val (base pe32 b.val data.val) file r) := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  cases pe32 with
  | false =>
    obtain ⟨f1,p1,s1⟩ := put16_at file opt 523#u16 opt.val 0 (Nat.add_zero _).symm (by omega)
    have l1 := s1.length
    have t1 := s1
    obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize opt 24#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e2
    obtain ⟨f2,p2,s2⟩ := put64_at f1 k2 b opt.val 24 e2 (by omega)
    have l2 := s2.length
    have t2 := t1.trans s2 (by simp [Apart])
    refine ⟨.Ok (),f2,?_,t2.length,fun _ => t2⟩
    simp only [write_base,Bool.false_eq_true,ite_false,lift,bind_ok,bind_tc_ok,p1,a2,w2,p2]
  | true =>
    obtain ⟨n,run,⟨x,rfl,xv⟩ | ⟨⟨e,rfl⟩,_⟩⟩ := narrowed b
    · obtain ⟨f1,p1,s1⟩ := put16_at file opt 267#u16 opt.val 0 (Nat.add_zero _).symm (by omega)
      have l1 := s1.length
      have t1 := s1
      obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize opt 24#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at e2
      obtain ⟨f2,p2,s2⟩ := put32_at f1 k2 data opt.val 24 e2 (by omega)
      have l2 := s2.length
      have t2 := t1.trans s2 (by simp [Apart])
      obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize opt 28#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at e3
      obtain ⟨f3,p3,s3⟩ := put32_at f2 k3 x opt.val 28 e3 (by omega)
      have l3 := s3.length
      have t3 := t2.trans s3 (by simp [Apart])
      refine ⟨.Ok (),f3,?_,t3.length,fun _ => t3.of (by unfold base; rw [ite_eq_left rfl,← xv]; rfl)⟩
      simp only [write_base,ite_true,lift,bind_ok,bind_tc_ok,run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,p1,a2,w2,p2,a3,w3,p3]
    · refine ⟨.Err (),file,?_,rfl,nofun⟩
      simp [write_base,run,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,
        write_base.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDiagnostic,write_base.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDiagnostic.call_once,
        invariant,bald_error.Diagnostic.new,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from]

theorem narrow_run (v : Std.U64) : (∃ x : Std.U32, narrow v = ok (.Ok x) ∧ x.val = v.val) ∨ narrow v = ok (.Err ()) := by
  obtain ⟨n,run,⟨x,rfl,xv⟩ | ⟨⟨e,rfl⟩,_⟩⟩ := narrowed v
  · exact .inl ⟨x,by simp only [narrow,run,bind_ok,bind_tc_ok,core.result.Result.map_err],xv⟩
  · refine .inr ?_
    simp [narrow,run,core.result.Result.map_err,narrow.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDiagnostic,
      narrow.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorDiagnostic.call_once,invariant,bald_error.Diagnostic.new]

/-- The stack's reserve and commit, then the heap's. -/
def memory (pe32 : Bool) (i : Image) : List Field :=
  if pe32 then [(72,4,i.stack_reserve.val),(76,4,i.stack_commit.val),(80,4,i.heap_reserve.val),(84,4,i.heap_commit.val)]
  else [(72,8,i.stack_reserve.val),(80,8,i.stack_commit.val),(88,8,i.heap_reserve.val),(96,8,i.heap_commit.val)]

theorem memory_run (file : Slice Std.U8) (opt : Std.Usize) (i : Image) (pe32 : Bool) (room : opt.val + 104 ≤ file.val.length) :
    ∃ a r, write_memory file opt i pe32 = ok (a,r) ∧ r.val.length = file.val.length ∧ (a = .Ok () → Adds opt.val (memory pe32 i) file r) := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  cases pe32 with
  | false =>
    obtain ⟨k1,a1,w1,e1⟩ := Straight.plusSize opt 72#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e1
    obtain ⟨f1,p1,s1⟩ := put64_at file k1 i.stack_reserve opt.val 72 e1 (by omega)
    have l1 := s1.length
    have t1 := s1
    obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize opt 80#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e2
    obtain ⟨f2,p2,s2⟩ := put64_at f1 k2 i.stack_commit opt.val 80 e2 (by omega)
    have l2 := s2.length
    have t2 := t1.trans s2 (by simp [Apart])
    obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize opt 88#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e3
    obtain ⟨f3,p3,s3⟩ := put64_at f2 k3 i.heap_reserve opt.val 88 e3 (by omega)
    have l3 := s3.length
    have t3 := t2.trans s3 (by simp [Apart])
    obtain ⟨k4,a4,w4,e4⟩ := Straight.plusSize opt 96#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e4
    obtain ⟨f4,p4,s4⟩ := put64_at f3 k4 i.heap_commit opt.val 96 e4 (by omega)
    have l4 := s4.length
    have t4 := t3.trans s4 (by simp [Apart])
    refine ⟨.Ok (),f4,?_,t4.length,fun _ => t4⟩
    simp only [write_memory,Bool.false_eq_true,ite_false,lift,bind_ok,bind_tc_ok,a1,w1,p1,a2,w2,p2,a3,w3,p3,a4,w4,p4]
  | true =>
    obtain ⟨k1,a1,w1,e1⟩ := Straight.plusSize opt 72#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e1
    obtain ⟨k2,a2,w2,e2⟩ := Straight.plusSize opt 76#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e2
    obtain ⟨k3,a3,w3,e3⟩ := Straight.plusSize opt 80#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e3
    obtain ⟨k4,a4,w4,e4⟩ := Straight.plusSize opt 84#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at e4
    rcases narrow_run i.stack_reserve with ⟨x1,n1,v1⟩ | n1
    swap
    · refine ⟨.Err (),file,?_,rfl,nofun⟩
      simp only [write_memory,ite_true,lift,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,a1,w1,a2,w2,a3,w3,a4,w4,n1]
    obtain ⟨f1,p1,s1⟩ := put32_at file k1 x1 opt.val 72 e1 (by omega)
    have l1 := s1.length
    have t1 := s1
    rcases narrow_run i.stack_commit with ⟨x2,n2,v2⟩ | n2
    swap
    · refine ⟨.Err (),f1,?_,t1.length,nofun⟩
      simp only [write_memory,ite_true,lift,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,a1,w1,a2,w2,a3,w3,a4,w4,n1,p1,n2]
    obtain ⟨f2,p2,s2⟩ := put32_at f1 k2 x2 opt.val 76 e2 (by omega)
    have l2 := s2.length
    have t2 := t1.trans s2 (by simp [Apart])
    rcases narrow_run i.heap_reserve with ⟨x3,n3,v3⟩ | n3
    swap
    · refine ⟨.Err (),f2,?_,t2.length,nofun⟩
      simp only [write_memory,ite_true,lift,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,a1,w1,a2,w2,a3,w3,a4,w4,n1,p1,n2,p2,n3]
    obtain ⟨f3,p3,s3⟩ := put32_at f2 k3 x3 opt.val 80 e3 (by omega)
    have l3 := s3.length
    have t3 := t2.trans s3 (by simp [Apart])
    rcases narrow_run i.heap_commit with ⟨x4,n4,v4⟩ | n4
    swap
    · refine ⟨.Err (),f3,?_,t3.length,nofun⟩
      simp only [write_memory,ite_true,lift,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,a1,w1,a2,w2,a3,w3,a4,w4,n1,p1,n2,p2,n3,p3,n4]
    obtain ⟨f4,p4,s4⟩ := put32_at f3 k4 x4 opt.val 84 e4 (by omega)
    have l4 := s4.length
    have t4 := t3.trans s4 (by simp [Apart])
    refine ⟨.Ok (),f4,?_,t4.length,fun _ => t4.of (by unfold memory; rw [ite_eq_left rfl,← v1,← v2,← v3,← v4]; rfl)⟩
    simp only [write_memory,ite_true,lift,bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,a1,w1,a2,w2,a3,w3,a4,w4,n1,p1,n2,p2,n3,p3,n4,p4]

/-- The two words of a data directory. -/
def rva (a : Std.Array Std.U32 2#usize) : Std.U32 := a.val.getD 0 0#u32
def size (a : Std.Array Std.U32 2#usize) : Std.U32 := a.val.getD 1 0#u32

private theorem words (a : Std.Array Std.U32 2#usize) : Array.index_usize a 0#usize = ok (rva a) ∧ Array.index_usize a 1#usize = ok (size a) := by
  have len : a.val.length = 2 := by simp
  constructor
  · obtain ⟨x,run,is⟩ := Straight.result (Array.index_usize_spec a 0#usize (by simp))
    rw [run,is]; simp [rva,List.getD,len]
  · obtain ⟨x,run,is⟩ := Straight.result (Array.index_usize_spec a 1#usize (by simp))
    rw [run,is]; simp [size,List.getD,len]

/-- Data directory `i`, from the word before the number of directories on. -/
def directory (i : Nat) (a : Std.Array Std.U32 2#usize) : List Field := [(8+8*i,4,(rva a).val),(12+8*i,4,(size a).val)]

/-- An optional directory is not written at all if it is empty. -/
def optional (i : Nat) (a : Std.Array Std.U32 2#usize) : List Field := if (size a).val = 0 then [] else directory i a

/-- No byte of directory `i`. -/
def Avoids (i : Nat) (l : List Field) : Prop := ∀ f ∈ l, f.1 + f.2.1 ≤ 8+8*i ∨ 16+8*i ≤ f.1

private theorem avoids_append {i : Nat} {a b : List Field} (h : Avoids i a) (g : Avoids i b) : Avoids i (a++b) := by
  intro f m
  rcases List.mem_append.mp m with m | m
  · exact h f m
  · exact g f m

private theorem avoids_directory {i j : Nat} (a : Std.Array Std.U32 2#usize) (h : j ≠ i) : Avoids i (directory j a) := by
  intro f m
  simp only [directory,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl <;> dsimp only <;> omega

private theorem avoids_optional {i j : Nat} (a : Std.Array Std.U32 2#usize) (h : j ≠ i) : Avoids i (optional j a) := by
  unfold optional
  split
  · intro f m; simp at m
  · exact avoids_directory a h

private theorem avoids_apart {i : Nat} {l : List Field} (a : Std.Array Std.U32 2#usize) (h : Avoids i l) : Apart l (directory i a) := by
  intro f mf g mg
  have := h f mf
  simp only [directory,List.mem_cons,List.not_mem_nil,or_false] at mg
  rcases mg with rfl | rfl <;> dsimp only <;> omega

private theorem avoids_apart_optional {i : Nat} {l : List Field} (a : Std.Array Std.U32 2#usize) (h : Avoids i l) : Apart l (optional i a) := by
  unfold optional
  split
  · intro f _ g mg; simp at mg
  · exact avoids_apart a h

private theorem avoids_import {i : Nat} (e : Encoded) (h : 12 ≠ i) : Avoids i (if (size e.import).val = 0 then [] else directory 12 e.iat) := by
  split
  · intro f m; simp at m
  · exact avoids_directory _ h

private theorem put_run (file : Slice Std.U8) (k : Std.Usize) (a : Std.Array Std.U32 2#usize) (b i : Nat) (at_ : k.val = b + (8+8*i)) (room : k.val + 8 ≤ file.val.length) :
    ∃ r, put_directory file k a = ok r ∧ Adds b (directory i a) file r := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨m,add,wadd,mv⟩ := Straight.plusSize k 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at mv
  obtain ⟨f1,p1,s1⟩ := put32_at file k (rva a) b (8+8*i) at_ (by omega)
  have l1 := s1.length
  obtain ⟨f2,p2,s2⟩ := put32_at f1 m (size a) b (12+8*i) (by omega) (by omega)
  exact ⟨f2,by simp only [put_directory,words a,bind_ok,bind_tc_ok,lift,p1,add,wadd,p2],s1.trans s2 (by simp [Apart]; omega)⟩

private theorem optional_run (file : Slice Std.U8) (k : Std.Usize) (a : Std.Array Std.U32 2#usize) (b i : Nat) (at_ : k.val = b + (8+8*i)) (room : k.val + 8 ≤ file.val.length) :
    ∃ r, (if size a > 0#u32 then put_directory file k a else ok file) = ok r ∧ Adds b (optional i a) file r := by
  have means : size a > 0#u32 ↔ ¬ (size a).val = 0 := by change 0 < (size a).val ↔ _; omega
  unfold optional
  by_cases z : (size a).val = 0
  · rw [ite_eq_right (fun h => means.mp h z),ite_eq_left z]
    exact ⟨file,rfl,Adds.refl b file⟩
  · rw [ite_eq_left (means.mpr z),ite_eq_right z]
    exact put_run file k a b i at_ room

/-- The end of the optional header, from the word before the number of data directories on. -/
def directories (e : Encoded) : List Field :=
  [(0,4,0),(4,4,16)] ++ optional 5 e.reloc ++ (optional 1 e.import ++ if (size e.import).val = 0 then [] else directory 12 e.iat) ++ optional 3 e.exception ++ optional 0 e.export ++
    optional 9 e.tls ++ optional 6 e.debug ++ directory 2 e.resource ++ directory 10 e.load_config ++ directory 13 e.delay

set_option maxHeartbeats 1000000 in
theorem directories_run (file : Slice Std.U8) (dd : Std.Usize) (e : Encoded) (b : Nat) (at_ : dd.val = b + 8) (room : dd.val + 128 ≤ file.val.length) :
    ∃ r, write_directories file dd e = ok r ∧ Adds b (directories e) file r := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨k1,a1,w1,e1⟩ := Straight.minusSize dd 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨k2,a2,w2,e2⟩ := Straight.minusSize dd 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at e1 e2
  obtain ⟨f1,p1,s1⟩ := put32_at file k1 0#u32 b 0 (by omega) (by omega)
  have l1 := s1.length
  obtain ⟨f2,p2,s2⟩ := put32_at f1 k2 16#u32 b 4 (by omega) (by omega)
  have t2 := s1.trans s2 (by simp [Apart])
  have l2 := t2.length
  obtain ⟨m5,ma5,mw5,me5⟩ := Straight.timesSize 5#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me5
  obtain ⟨d5,da5,dw5,de5⟩ := Straight.plusSize dd m5 (by omega)
  obtain ⟨m12,ma12,mw12,me12⟩ := Straight.timesSize 12#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me12
  obtain ⟨d12,da12,dw12,de12⟩ := Straight.plusSize dd m12 (by omega)
  obtain ⟨m3,ma3,mw3,me3⟩ := Straight.timesSize 3#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me3
  obtain ⟨d3,da3,dw3,de3⟩ := Straight.plusSize dd m3 (by omega)
  obtain ⟨m9,ma9,mw9,me9⟩ := Straight.timesSize 9#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me9
  obtain ⟨d9,da9,dw9,de9⟩ := Straight.plusSize dd m9 (by omega)
  obtain ⟨m6,ma6,mw6,me6⟩ := Straight.timesSize 6#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me6
  obtain ⟨d6,da6,dw6,de6⟩ := Straight.plusSize dd m6 (by omega)
  obtain ⟨m2,ma2,mw2,me2⟩ := Straight.timesSize 2#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me2
  obtain ⟨d2,da2,dw2,de2⟩ := Straight.plusSize dd m2 (by omega)
  obtain ⟨m10,ma10,mw10,me10⟩ := Straight.timesSize 10#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me10
  obtain ⟨d10,da10,dw10,de10⟩ := Straight.plusSize dd m10 (by omega)
  obtain ⟨m13,ma13,mw13,me13⟩ := Straight.timesSize 13#usize 8#usize (by simp only [UScalar.ofNatCore_val_eq]; scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at me13
  obtain ⟨d13,da13,dw13,de13⟩ := Straight.plusSize dd m13 (by omega)
  obtain ⟨d1,da1,dw1,de1⟩ := Straight.plusSize dd 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at de1
  obtain ⟨f3,p3,s3⟩ := optional_run f2 d5 e.reloc b 5 (by omega) (by omega)
  have t3 := t2.trans s3 (avoids_apart_optional _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l3 := t3.length
  obtain ⟨fi,pi,si⟩ : ∃ r, (if size e.import > 0#u32 then do
        let file5 ← put_directory f3 d1 e.import
        put_directory file5 d12 e.iat
      else ok f3) = ok r ∧ Adds b (optional 1 e.import ++ if (size e.import).val = 0 then [] else directory 12 e.iat) f3 r := by
    have means : size e.import > 0#u32 ↔ ¬ (size e.import).val = 0 := by change 0 < (size e.import).val ↔ _; omega
    unfold optional
    by_cases z : (size e.import).val = 0
    · rw [ite_eq_right (fun h => means.mp h z),ite_eq_left z,ite_eq_left z]
      exact ⟨f3,rfl,Adds.refl b f3⟩
    · rw [ite_eq_left (means.mpr z),ite_eq_right z,ite_eq_right z]
      obtain ⟨g1,q1,r1⟩ := put_run f3 d1 e.import b 1 (by omega) (by omega)
      have := r1.length
      obtain ⟨g2,q2,r2⟩ := put_run g1 d12 e.iat b 12 (by omega) (by omega)
      exact ⟨g2,by simp only [q1,bind_ok,bind_tc_ok,q2],r1.trans r2 (avoids_apart _ (avoids_directory _ (by decide)))⟩
  have ti := t3.trans si (by
    intro x mx g mg
    rcases List.mem_append.mp mg with mg | mg
    · exact avoids_apart_optional e.import (i := 1) (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)) x mx g mg
    · split at mg
      · simp at mg
      · exact avoids_apart e.iat (i := 12) (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)) x mx g mg)
  have li := ti.length
  obtain ⟨f4,p4,s4⟩ := optional_run fi d3 e.exception b 3 (by omega) (by omega)
  have t4 := ti.trans s4 (avoids_apart_optional _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l4 := t4.length
  obtain ⟨f5,p5,s5⟩ := optional_run f4 dd e.export b 0 (by omega) (by omega)
  have t5 := t4.trans s5 (avoids_apart_optional _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l5 := t5.length
  obtain ⟨f6,p6,s6⟩ := optional_run f5 d9 e.tls b 9 (by omega) (by omega)
  have t6 := t5.trans s6 (avoids_apart_optional _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l6 := t6.length
  obtain ⟨f7,p7,s7⟩ := optional_run f6 d6 e.debug b 6 (by omega) (by omega)
  have t7 := t6.trans s7 (avoids_apart_optional _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l7 := t7.length
  obtain ⟨f8,p8,s8⟩ := put_run f7 d2 e.resource b 2 (by omega) (by omega)
  have t8 := t7.trans s8 (avoids_apart _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l8 := t8.length
  obtain ⟨f9,p9,s9⟩ := put_run f8 d10 e.load_config b 10 (by omega) (by omega)
  have t9 := t8.trans s9 (avoids_apart _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l9 := t9.length
  obtain ⟨f10,p10,s10⟩ := put_run f9 d13 e.delay b 13 (by omega) (by omega)
  have t10 := t9.trans s10 (avoids_apart _ (by
    repeat' apply avoids_append
    all_goals first | exact avoids_optional _ (by decide) | exact avoids_directory _ (by decide) | exact avoids_import _ (by decide) | (simp [Avoids]; done)))
  have l10 := t10.length
  refine ⟨f10,?_,t10⟩
  simp only [write_directories,words,lift,bind_ok,bind_tc_ok,ma5,mw5,da5,dw5,ma12,mw12,da12,dw12,ma3,mw3,da3,dw3,ma9,mw9,da9,dw9,ma6,mw6,da6,dw6,ma2,mw2,da2,dw2,ma10,mw10,da10,dw10,ma13,mw13,da13,dw13,da1,dw1,a1,w1,a2,w2,p1,p2,p3,pi,p4,p5,p6,p7,p8,p9,p10]

#print axioms memory_run
#print axioms directories_run

end HeaderParts
