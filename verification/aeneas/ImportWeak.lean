import ImportNeeds
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_elf_types
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What an executable asks of the loader for a call to a symbol that the loader binds, and for a weak name without a definition. -/
namespace Imports
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {s : Full} {g : Id} {sec : X86Section}

theorem never_settled (k : Std.U8) (sec : X86Section) (other : k.val ∉ [1,2,6]) : settles_weak k s sec = ok false := by
  unfold settles_weak
  simp only [Full.shared,weak_flag,lift,bind_ok,bind_tc_ok]
  repeat' split
  all_goals first
    | rfl
    | exact absurd (by decide) other
    | simp_all

/-- A call goes through a PLT entry, wherever the function is defined. -/
theorem plt_need (options : bald_reloc_scan.X86ScanOptions) (fixed : s.flags &&& RELAXABLE = 0#u8) (c : Std.U8) (class_ : c.val / 16 % 8 = 3)
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a) (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g [.PltCall] a b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  have ks : k = 3#u8 := UScalar.eq_of_val_eq vk
  subst ks
  obtain ⟨d,r,x⟩ := import_adds a h room g .PltCall
  refine ⟨d,?_,x⟩
  unfold import_need
  simp only [sh,sh',mask,never_settled 3#u8 sec (by decide),lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,relaxable_flag,fixed,r,ite_true]
  rfl

theorem plt_full (fixed : s.flags &&& RELAXABLE = 0#u8) (type_ : s.rtype.val ∈ [4,31])
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a) (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, full_need s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g [.PltCall] a b := by
  obtain ⟨d,r,x⟩ := import_adds a h room g .PltCall
  refine ⟨d,?_,x⟩
  unfold full_need
  simp only [List.mem_cons,List.not_mem_nil,or_false] at type_
  rcases type_ with t | t
  · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq t]
    simp only [relaxable_flag,fixed,r,lift,bind_ok,bind_tc_ok,ite_true]
    rfl
  · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq t]
    simp only [relaxable_flag,fixed,r,lift,bind_ok,bind_tc_ok,ite_true]
    rfl

/-- Where the linker takes a weak name without a definition for zero: in an executable at fixed addresses, and in GNU mode in a 64-bit word in the code
of a position-independent one. -/
def ZeroHere (s : Full) (sec : X86Section) : Prop := s.cx.common.pic = false ∨ s.cx.common.lld = false ∧ sec.executable = true ∧ s.rtype.val = 1

/-- Such a field asks for nothing, but GNU mode notes that code has the value zero. The name may be listed as one that the program names. -/
theorem zero_need (options : bald_reloc_scan.X86ScanOptions) (program : s.cx.shared = false) (weak : s.flags &&& WEAK ≠ 0#u8) (sec : X86Section) (zero : ZeroHere s sec)
    (c : Std.U8) (class_ : c.val / 16 % 8 = sort s.rtype.val) (type_ : s.rtype.val ∈ addresses) (other : s.rtype.val ∉ [4,31])
    (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a) (room : a.imports.val.length < Std.Usize.max) (space : a.relaxed_imports.val.length < Std.Usize.max) :
    ∃ l b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ l.val.length ≤ a.relaxed_imports.val.length + 1 ∧
      Adds g (if !s.cx.common.lld && sec.executable then [.WeakCodeZero] else []) {a with relaxed_imports := l} b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  have kinds : ∀ n ∈ addresses, n ∉ [4,31] → sort n = 6 ∨ sort n = 1 ∧ n ≠ 1 := by decide
  have settled : settles_weak k s sec = ok true := by
    have w : (s.flags &&& WEAK != 0#u8) = true := by simpa using weak
    unfold settles_weak
    simp only [Full.shared,program,weak_flag,w,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    rcases kinds _ type_ other with q | ⟨q,not1⟩
    · have : k = 6#u8 := UScalar.eq_of_val_eq (by rw [vk,q]; rfl)
      subst this
      rcases zero with p | ⟨p,e,_⟩
      · simp only [p,Bool.false_eq_true,ite_false]
        rfl
      · simp only [p,e,Bool.false_eq_true,ite_false,ite_true]
        cases s.cx.common.pic
        · rfl
        · simp only [ite_true]
          exact (Straight.pass (x := true) rfl _).trans rfl
    · have : k = 1#u8 := UScalar.eq_of_val_eq (by rw [vk,q]; rfl)
      subst this
      rcases zero with p | ⟨_,_,t⟩
      · simp only [p,Bool.false_eq_true,ite_false]
        rfl
      · exact absurd t not1
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.relaxed_imports g (by omega))
  have size : v.val.length = a.relaxed_imports.val.length + 1 := by simp [is]
  have named : ∃ l, (if s.cx.common.lld then (do
        let v ← alloc.vec.Vec.push a.relaxed_imports g
        ok {a with relaxed_imports := v})
      else if options.publish_weak then (do
        let v ← alloc.vec.Vec.push a.relaxed_imports g
        ok {a with relaxed_imports := v})
      else ok a : Result Demands) = ok {a with relaxed_imports := l} ∧ l.val.length ≤ a.relaxed_imports.val.length + 1 := by
    split
    · exact ⟨v,by simp only [push,bind_ok,bind_tc_ok],by omega⟩
    · split
      · exact ⟨v,by simp only [push,bind_ok,bind_tc_ok],by omega⟩
      · exact ⟨a.relaxed_imports,rfl,by omega⟩
  obtain ⟨l,run,few⟩ := named
  obtain ⟨d,r,x⟩ := import_adds {a with relaxed_imports := l} h room g .WeakCodeZero
  unfold import_need
  simp only [sh,sh',mask,settled,lift,bind_ok,bind_tc_ok,ite_true]
  refine ⟨l,if !s.cx.common.lld && sec.executable then d else {a with relaxed_imports := l},(Straight.pass run _).trans ?_,few,?_⟩
  · cases s.cx.common.lld <;> cases sec.executable <;> simp [r]
  · cases s.cx.common.lld <;> cases sec.executable <;> simp only [Bool.not_true,Bool.not_false,Bool.true_and,Bool.false_and,Bool.false_eq_true,ite_false,ite_true] <;>
      first | exact x | exact Adds.none (a := {a with relaxed_imports := l}) h g

/-- A 64-bit word of a position-independent executable that the linker leaves to the loader: in writable data, or in GNU mode outside of code if the name is weak
and has no definition. -/
theorem word_waits (options : bald_reloc_scan.X86ScanOptions) (program : s.cx.shared = false) (pic : s.cx.common.pic = true) (sec : X86Section)
    (data : s.cx.common.lld = true ∨ sec.executable = false) (waits : sec.writable = true ∨ s.cx.common.lld = false ∧ s.flags &&& WEAK ≠ 0#u8)
    (c : Std.U8) (class_ : c.val / 16 % 8 = 6) (type_ : s.rtype.val = 1)
    (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a) (room : a.imports.val.length < Std.Usize.max) :
    ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧ Adds g [.AbsRef] a b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  have ks : k = 6#u8 := UScalar.eq_of_val_eq vk
  subst ks
  have settled : settles_weak 6#u8 s sec = ok false := by
    unfold settles_weak
    simp only [Full.shared,program,pic,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    rcases data with p | p
    · simp only [p,ite_true]
    · simp only [p,Bool.false_eq_true,ite_false,ite_self]
  have t : s.rtype = R_X86_64_64 := UScalar.eq_of_val_eq (by rw [type_]; simp only [R_X86_64_64]; rfl)
  obtain ⟨d,r,x⟩ := import_adds a h room g .AbsRef
  refine ⟨d,?_,x⟩
  have need : word_need true s g a = ok d := by simp only [word_need,r,bind_ok,bind_tc_ok,ite_true]
  have stays : (if sec.writable then ok true else if s.cx.common.lld then ok false else loader_weak s.cx s.flags : Result Bool) = ok true := by
    rcases waits with p | ⟨p,w⟩
    · simp only [p,ite_true]
    · have w : (s.flags &&& WEAK != 0#u8) = true := by simpa using w
      simp only [p,loader_weak,pic,weak_flag,w,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true,ite_self]
  unfold import_need
  simp only [sh,sh',mask,settled,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  change (if s.rtype = R_X86_64_64 then _ else _) = _
  rw [ite_eq_left t]
  refine (Straight.pass stays _).trans ?_
  simp only [need,bind_ok,bind_tc_ok]

#print axioms plt_need
#print axioms zero_need
#print axioms word_waits
end Imports
