import ScanCalls
import ScanAccess
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
/-! What the scan of one relocation does in a static link with fixed addresses. -/
namespace Scan.Static
open Scan.Forms bald_reloc_scan_loop
variable {σ : Type} [Foreign σ] [Calls σ]

theorem shift : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL = ok 8#u8 ∧ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS = ok 4#u8 := by
  constructor
  · simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL]; rw [Straight.shl _ _ (by decide)]; rfl
  · simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS]; rw [Straight.shl _ _ (by decide)]; rfl

/-- Outside a position-independent executable a missing weak name is no error. -/
theorem no_weak (s : Site) (text : X86Section) (pic : s.cx.common.pic = false) : weak_without_plt s text = ok false := by
  unfold weak_without_plt
  simp only [pic,Bool.false_eq_true,ite_false,ite_self]

/-- Nor is it an error for a name that is not weak or has a definition. -/
theorem strong_name (s : Site) (text : X86Section) {f : Std.U8} (flags_ : Site.flags s = ok f) (strong : f &&& 32#u8 = 0#u8) : weak_without_plt s text = ok false := by
  unfold weak_without_plt
  simp only [Site.shared,Site.rtype,flags_,GF_UNDEFINED_WEAK,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
    strong,lift,bind_ok,bind_tc_ok]
  obtain ⟨t,rt,_⟩ := code s.rela
  simp only [rt,bind_ok]
  repeat' split
  all_goals simp_all

/-- Only a distance from the code needs the address of such a name. -/
theorem near_weak (s : Site) (text : X86Section) (far : (row s.rela).code ∉ [2,13,15,24,25]) : weak_without_plt s text = ok false := by
  obtain ⟨t,rt,vt⟩ := code s.rela
  have no (n : Std.U32) (h : n.val ∈ [2,13,15,24,25]) : t ≠ n := fun e => far (by rw [← vt,e]; exact h)
  unfold weak_without_plt
  simp only [Site.shared,Site.rtype,rt,bind_ok,bind_tc_ok]
  repeat' split
  all_goals first
    | rfl
    | exact absurd rfl (no _ (by decide))
    | simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

/-- Nor does data name one in code. -/
theorem data_weak (s : Site) (text : X86Section) (data : text.executable = false) : weak_without_plt s text = ok false := by
  unfold weak_without_plt
  simp only [Site.shared,data,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_self]

theorem no_flag (cx : FileCx) (known : ∀ g ∈ cx.globals.val, g.val < cx.global_flags.val.length) (g : Option bald_input_types.GlobalId)
    (own : ∀ x, g = some x → x ∈ cx.globals.val) (home : ∀ x, g = some x → ∀ f, cx.global_flags.val[x.val]? = some f → f.val % 2 = 0) : FileCx.with_flag 1#u8 cx g = ok none := by
  cases g with
  | none => rfl
  | some x =>
    have lt := known x (own x rfl)
    have same : (UScalar.cast .Usize x : Std.Usize).val = x.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := x.hBounds; have : x.val < 2^32 := this; scalar_tac)
    obtain ⟨b,run,is⟩ := Straight.result (Slice.index_usize_spec cx.global_flags (UScalar.cast .Usize x) (by rw [same]; exact lt))
    have even : b.val % 2 = 0 := home x rfl b (by rw [is,List.getElem?_eq_getElem lt]; simp only [same])
    have bit : (b &&& 1#u8) = 0#u8 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.val_and]
      exact (Nat.and_two_pow_sub_one_eq_mod b.val 1).trans even
    unfold FileCx.with_flag core.option.Option.filter
    simp only [FileCx.with_flag.closure.Insts.CoreOpsFunctionFnOnceTupleShared2GlobalIdBool.call_once,
      bald_input_types.GlobalId.index,run,bit,lift,bind_ok,bind_tc_ok,bne_self_eq_false,Bool.false_eq_true,ite_false]

/-- The kind of need, which the class holds above four flags. -/
def kind (c : Std.U8) : Std.U8 := ⟨c.bv >>> 4⟩

theorem kind_exact (c : Std.U8) : c >>> bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT = ok (kind c) ∧
    Std.U8.wrapping_shr c (UScalar.cast .U32 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT) = kind c := by
  simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT]
  exact ⟨rfl,(UScalar.eq_equiv_bv_eq _ _).mpr rfl⟩

/-- The demands after the step that all types share, which notes a call to a hidden symbol. -/
def Noted (c : Std.U8) (s : Site) (a b : demands.Demands) : Prop :=
  (if kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK = bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL
    then demands.Demands.local_call a s else ok a) = ok b

/-- A type without a slot or a TLS access needs nothing. -/
theorem ordinary (self : X86) (c : Std.U8) (s : Site) (text : X86Section) (a b : demands.Demands) (program : Program s.cx) (home : Home s.cx (row s.rela).symbol)
    (weak : weak_without_plt s text = ok false) (noted : Noted c s a b) (low : c &&& 12#u8 = 0#u8) :
    X86.site self c s text a = ok (.Ok 0#usize,b) := by
  have note := noted
  unfold Noted at note
  obtain ⟨u,ru,vu⟩ := symbol s.rela
  obtain ⟨g,rg,own⟩ := listed s.cx (UScalar.cast .Usize u)
  have gidx : Site.gidx s = ok g := by
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
  have none_ : Site.interposable s = ok none := by
    simp only [Site.interposable,gidx,bind_ok,bind_tc_ok]
    exact no_flag s.cx program.known g own (home.even vu rg)
  unfold X86.site
  simp only [(kind_exact c).1,(kind_exact c).2,lift,note,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
    show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,low,ite_true,none_]

theorem site_id (n i : Std.Usize) (h : n.val < 2^32) (k : i.val < 2^32) :
    ∃ id, bald_input_types.SectionRelocationId.from_usize_unchecked n i = ok id := by
  have top : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 2^32-1 := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have : (core.num.U32.MAX).val = 2^32-1 := rfl; scalar_tac)
  have a : massert (n ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize)) = ok () :=
    Straight.holds _ (by change n.val ≤ _; rw [top]; omega)
  have b : massert (i ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize)) = ok () :=
    Straight.holds _ (by change i.val ≤ _; rw [top]; omega)
  simp only [bald_input_types.SectionRelocationId.from_usize_unchecked,bald_input_types.SectionId.from_usize_unchecked,
    bald_input_types.RelocationId.from_usize_unchecked,bald_input_types.SectionRelocationId.new,lift,a,b,bind_ok,bind_tc_ok]
  exact ⟨_,rfl⟩

/-- What the scan passes on about a relocation with a slot or a TLS access. -/
theorem full_site (self : X86) (c : Std.U8) (s : Site) (text : X86Section) (a b : demands.Demands) (program : Program s.cx) (home : Home s.cx (row s.rela).symbol)
    (weak : weak_without_plt s text = ok false) (noted : Noted c s a b) (high : c &&& 12#u8 ≠ 0#u8)
    (small : s.shndx.val < 2^32 ∧ s.index.val < 2^32) : ∃ t : Std.U32, ∃ si : Std.Usize, ∃ g f id, t.val = (row s.rela).code ∧
      si.val = (row s.rela).symbol ∧ f.val % 2 = 0 ∧
        (¬(t.val = 19 ∨ t.val = 20) → X86.site self c s text a = X86.full self ⟨s.cx,s.rela,t,si,g,f⟩ text b id) ∧
        ((t.val = 19 ∨ t.val = 20) → ∀ i, s.index + 1#usize = ok i → Std.Usize.wrapping_add s.index 1#usize = i →
          X86.site self c s text a = do
            let o ← bald_reloc_records.Relocations.get s.relas i
            let o1 ← core.option.Option.as_ref o
            scan_tls_call s.cx s.rela text o1 b id) := by
  have note := noted
  unfold Noted at note
  obtain ⟨u,ru,vu⟩ := symbol s.rela
  obtain ⟨g,rg,own⟩ := listed s.cx (UScalar.cast .Usize u)
  obtain ⟨t,rt,vt⟩ := code s.rela
  obtain ⟨f,rf,even⟩ := flags s.cx program.known g own (home.even vu rg)
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row s.rela).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have si : Site.si s = ok (UScalar.cast .Usize u) := by
    simp only [Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok]
  have gidx : Site.gidx s = ok g := by simp only [Site.gidx,si,bind_ok,bind_tc_ok,rg]
  have flags_ : Site.flags s = ok f := by
    simp only [Site.flags,gidx,bind_ok,bind_tc_ok]
    exact rf
  have rtype : Site.rtype s = ok t := rt
  have id_ := site_id s.shndx s.index small.1 small.2
  obtain ⟨id,rid⟩ := id_
  have call_ : X86.rewrites_call self s = ok (decide (t.val = 19 ∨ t.val = 20)) := by
    unfold X86.rewrites_call
    simp only [Site.shared,program.shared,rtype,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    split
    · rfl
    · rfl
    · rename_i a b
      have a : ¬t.val = 19 := fun e => a (UScalar.eq_of_val_eq e)
      have b : ¬t.val = 20 := fun e => b (UScalar.eq_of_val_eq e)
      simp [a,b]
  refine ⟨t,UScalar.cast .Usize u,g,f,id,vt,cast,even,fun other => ?_,fun same i ri wi => ?_⟩
  all_goals
    unfold X86.site
    simp only [(kind_exact c).1,(kind_exact c).2,lift,note,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
      show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,high,rid,call_,rtype,si,gidx,flags_,decide_eq_true_eq]
  · rw [ite_eq_right other]
    simp only [bald_reloc_scan_x86_64.full_site,rtype,si,gidx,flags_,bind_ok,bind_tc_ok]
  · simp only [ri,wi,same,ite_true,bind_ok,bind_tc_ok]

/-- An access that the reference rewrites alone needs nothing either. -/
theorem tls_access (self : X86) (first_ : self.options.initial_exec = none) (c : Std.U8) (s : Site) (text : X86Section) (a b : demands.Demands)
    (program : Program s.cx) (home : Home s.cx (row s.rela).symbol) (weak : weak_without_plt s text = ok false) (noted : Noted c s a b) (high : c &&& 12#u8 ≠ 0#u8)
    (small : s.shndx.val < 2^32 ∧ s.index.val < 2^32)
    (own : (row s.rela).code ∈ alone → ∀ n : Std.Usize, n.val = (row s.rela).symbol → Local s.cx.obj n)
    (inside : (row s.rela).offset ≤ text.bytes.val.length) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (single : Single (nats text.bytes) (row s.rela)) : X86.site self c s text a = ok (.Ok 0#usize,b) := by
  obtain ⟨t,si,g,f,id,vt,vs,even,run,_⟩ := full_site self c s text a b program home weak noted high small
  have kind : t.val ∈ accesses := by
    rw [vt]
    rcases single with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;> rw [h] <;> decide
  have other : ¬(t.val = 19 ∨ t.val = 20) := by
    have : ∀ n ∈ accesses, ¬(n = 19 ∨ n = 20) := by decide
    exact this _ kind
  rw [run other,full_access self _ text b id program.shared even kind]
  exact access self first_ _ text b program.shared program.wide even vt (fun no => own (by
    rw [vt] at no
    rcases single with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
    · exact absurd h no
    all_goals rw [h]; decide) si vs) inside room single

/-- A call that the reference rewrites together with the next relocation consumes that one and needs nothing. -/
theorem tls_call (self : X86) (c : Std.U8) (s : Site) (text : X86Section) (a b : demands.Demands)
    (program : Program s.cx) (home : Home s.cx (row s.rela).symbol) (weak : weak_without_plt s text = ok false) (noted : Noted c s a b) (high : c &&& 12#u8 ≠ 0#u8)
    (small : s.shndx.val < 2^32 ∧ s.index.val < 2^32) (more : s.index.val + 1 ≤ Std.Usize.max) (y : bald_elf_abi.Rela)
    (next : ∀ i : Std.Usize, i.val = s.index.val + 1 → bald_reloc_records.Relocations.get s.relas i = ok (some y))
    (inside : (row s.rela).offset ≤ text.bytes.val.length) (room : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (same : Call (nats text.bytes) s.cx.obj (row s.rela) (row y)) : X86.site self c s text a = ok (.Ok 1#usize,b) := by
  obtain ⟨t,si,g,f,id,vt,vs,even,_,run⟩ := full_site self c s text a b program home weak noted high small
  have kind : t.val = 19 ∨ t.val = 20 := by
    rw [vt]
    obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := same
    · exact .inl h
    · exact .inr h
  obtain ⟨i,ri,wi,vi⟩ := Straight.plusSize s.index 1#usize more
  rw [run kind i ri wi]
  simp only [next i vi,core.option.Option.as_ref,bind_ok,bind_tc_ok]
  exact call s.cx program s.rela home y text b id inside room same

end Scan.Static
