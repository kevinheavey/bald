import ImportAdds

/-! What an x86-64 relocation asks of the loader if a shared library defines its symbol. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_elf_types
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
namespace Imports
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The flags of a symbol that a scan reads: its loader-bound definition, whether it is a weak name without one, and whether
the linker may bind it itself. -/
def DYNAMIC : Std.U8 := 8#u8
def WEAK : Std.U8 := 32#u8
def RELAXABLE : Std.U8 := 2#u8

theorem dynamic_flag : bald_reloc_scan.GF_DYNAMIC = ok DYNAMIC := by unfold bald_reloc_scan.GF_DYNAMIC; rw [Straight.shl _ _ (by decide)]; rfl
theorem weak_flag : bald_reloc_scan.GF_UNDEFINED_WEAK = ok WEAK := by unfold bald_reloc_scan.GF_UNDEFINED_WEAK; rw [Straight.shl _ _ (by decide)]; rfl
theorem relaxable_flag : bald_reloc_scan.GF_RELAXABLE = ok RELAXABLE := by unfold bald_reloc_scan.GF_RELAXABLE; rw [Straight.shl _ _ (by decide)]; rfl

/-- A relocation of an executable whose symbol a shared library defines.
`fn` says whether the definition is a function. -/
structure Library (s : Full) (g : Id) (fn : Bool) : Prop where
  program : s.cx.shared = false
  bound : s.flags &&& DYNAMIC ≠ 0#u8
  found : s.flags &&& WEAK = 0#u8
  fixed : s.flags &&& RELAXABLE = 0#u8
  global : ∃ x, s.cx.common.resolution.globals.val[g.val]? = some x ∧ ∃ d t a b, x.def = .Dynamic d t a b ∧ (fn = true ↔ t = 2#u8 ∨ t = 10#u8)

variable {s : Full} {g : Id} {fn : Bool}

theorem Library.shared (l : Library s g fn) : Full.shared s = ok false := by simp only [Full.shared,l.program]

theorem Library.weak (l : Library s g fn) : loader_weak s.cx s.flags = ok false := by
  simp only [loader_weak,weak_flag,lift,bind_ok,bind_tc_ok,l.found]
  split <;> rfl

theorem Library.local (l : Library s g fn) : bald_reloc_scan.x86_errors.local_relative s.flags s.rtype = ok false := by
  simp only [bald_reloc_scan.x86_errors.local_relative,relaxable_flag,lift,bind_ok,bind_tc_ok,l.fixed]
  rfl

theorem Library.moves (l : Library s g fn) : moves_at_load s = ok false := by
  simp only [moves_at_load,l.shared,l.weak,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]

theorem Library.function (l : Library s g fn) : bald_reloc_scan.dynamic_pc32 s.cx.common.resolution g = ok fn := by
  obtain ⟨x,at_,d,t,a,b,is,ty⟩ := l.global
  have small : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
  have read : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global)
      s.cx.common.resolution.globals (UScalar.cast .Usize g) = ok x := by
    simp [alloc.vec.Vec.index_usize,small,at_]
  simp only [bald_reloc_scan.dynamic_pc32,bald_input_types.GlobalId.index,lift,bind_ok,bind_tc_ok,read,is]
  split
  · rw [ty.mpr (.inl rfl)]
  · rw [ty.mpr (.inr rfl)]
  · rename_i two ten
    cases fn with
    | false => rfl
    | true => exact absurd (ty.mp rfl) (by rintro (h|h) <;> [exact two h; exact ten h])

/-- `-z nocopyreloc` bars a copy of the library's data in GNU mode. -/
def barred (s : Full) (fn : Bool) : Bool := !s.cx.common.lld && s.cx.common.no_copy_reloc && !fn

theorem Library.copied (l : Library s g fn) : bald_reloc_scan.nocopy_object_word s.cx.common g = ok (barred s fn) := by
  simp only [bald_reloc_scan.nocopy_object_word,l.function,barred,bind_ok,bind_tc_ok]
  cases s.cx.common.lld <;> cases s.cx.common.no_copy_reloc <;> cases fn <;> rfl

/-- A distance in the code of a position-independent executable then becomes a relocation of the code. -/
def textual (s : Full) (fn : Bool) : Bool := s.cx.common.pic && barred s fn && s.rtype.val == 2

/-- GNU ld leaves a PC-relative field of writable data to the loader instead of copying the data that it names. -/
def left (s : Full) (writes fn : Bool) : Bool := !s.cx.common.lld && writes && !fn && (s.rtype.val == 2 || s.rtype.val == 24)

theorem Library.stays (l : Library s g fn) (sec : X86Section) : stays_pc_word s g sec = ok (left s sec.writable fn) := by
  have b : (s.flags &&& DYNAMIC != 0#u8) = true := by simpa using l.bound
  have two : (s.rtype = 2#u32) ↔ s.rtype.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have wide : (s.rtype = 24#u32) ↔ s.rtype.val = 24 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  simp only [stays_pc_word,l.shared,l.weak,l.function,dynamic_flag,b,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true,left,
    R_X86_64_PC64,R_X86_64_PC32,two,wide]
  cases s.cx.common.lld <;> cases sec.writable <;> cases fn <;> by_cases x : s.rtype.val = 24 <;> by_cases y : s.rtype.val = 2 <;> simp [x,y]

/-- How the scan sorts the types without a GOT slot, as the class table says for an executable (`ScanClasses`). -/
def sort (t : Nat) : Nat := if t ∈ [1,10,11] then 6 else if t = 4 ∨ t = 31 then 3 else 1

/-- The types that load an address from a GOT slot, and those that find a thread-local variable through one. -/
def slots : List Nat := [3,9,27,28,30,41,42,43,46,49]
def threads : List Nat := [19,22,34,44,45,47,48,50,51]

/-- What a relocation asks for: a call goes through a PLT entry, the loader fills a GOT slot and a whole address in writable data,
and any other address has to be fixed: the PLT entry of a function or a copy of the data. -/
def wants (writes : Bool) (t : Nat) : List ImportKind :=
  if t ∈ slots then [.Got] else if t ∈ threads then [.Tls]
  else if t = 4 ∨ t = 31 then [.PltCall] else if t = 1 ∧ writes = true then [.AbsRef]
  else if t ∈ [1,10,11] then [.AbsRef,.Direct] else [.Direct]

/-- The same if a copy may be barred: a word in read-only data becomes a relocation of the code too. -/
def asks (bar writes : Bool) (t : Nat) : List ImportKind := if bar && !writes && t == 1 then [.AbsRef,.TextWord] else wants writes t

/-- What a field that waits for the loader notes. -/
def waiting (text : Bool) : List ImportKind := if text then [.AbsRef,.TextWord] else [.AbsRef]

/-- The types that name an address outside thread-local storage and need no GOT slot. -/
def addresses : List Nat := [1,2,4,10,11,12,13,14,15,24,25,26,29,31]

/-- The number that the class has for the sort of its type. -/
theorem sort_byte (c : Std.U8) : ∃ k : Std.U8, k.val = c.val / 16 % 8 ∧
    c >>> bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT = ok ⟨c.bv >>> 4⟩ ∧
    Std.U8.wrapping_shr c (UScalar.cast .U32 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT) = ⟨c.bv >>> 4⟩ ∧
    (⟨c.bv >>> 4⟩ : Std.U8) &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK = k := by
  refine ⟨_,?_,?_,?_,rfl⟩
  · simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK,UScalar.val_and]
    change (c.bv >>> 4).toNat &&& 7 = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  · simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT]; rfl
  · simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_SHIFT]; exact (UScalar.eq_equiv_bv_eq _ _).mpr rfl

theorem Library.settled (l : Library s g fn) (k : Std.U8) (sec : X86Section) : settles_weak k s sec = ok false := by
  have weak : (s.flags &&& WEAK != 0#u8) = false := by simp [l.found]
  unfold settles_weak
  simp only [l.shared,weak_flag,weak,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  repeat' split
  all_goals first | rfl | simp_all

theorem Library.kept (l : Library s g fn) (sec : X86Section) (a : Demands) (h : Honest a) (site : bald_input_types.SectionRelocationId)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    if textual s fn || left s sec.writable fn then ∃ b, kept_pc_word s g sec a site = ok (true,b) ∧ ∃ sites, sites.val = a.absolute.val ++ [site] ∧
        Adds g (waiting (textual s fn)) {a with has_pc_relative_imports := true, absolute := sites} b
    else kept_pc_word s g sec a site = ok (false,a) := by
  have text : stays_text_word s g = ok (textual s fn) := by
    have b : (s.flags &&& DYNAMIC != 0#u8) = true := by simpa using l.bound
    have two : (s.rtype = 2#u32) ↔ s.rtype.val = 2 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
    simp only [stays_text_word,l.shared,l.copied,dynamic_flag,b,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true,textual,R_X86_64_PC32,two]
    cases s.cx.common.pic <;> by_cases y : s.rtype.val = 2 <;> simp [y]
  obtain ⟨sites,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.absolute site (by scalar_tac))
  obtain ⟨b,run,adds⟩ := import_adds {a with has_pc_relative_imports := true, absolute := sites} h (by simpa using (by omega : a.imports.val.length < Std.Usize.max)) g .AbsRef
  have few : b.imports.val.length < Std.Usize.max := by have := adds.grown; simp only [List.length_singleton] at this; exact Nat.lt_of_le_of_lt this room
  obtain ⟨c,run',adds'⟩ := import_adds b adds.honest few g .TextWord
  simp only [kept_pc_word,text,l.stays,bind_ok,bind_tc_ok]
  cases textual s fn
  · simp only [Bool.false_or,Bool.false_eq_true,ite_false]
    split
    · refine ⟨b,?_,sites,by simpa using is,adds⟩
      simp only [loader_site,push,run,bind_ok,bind_tc_ok]
    · rfl
  · simp only [Bool.true_or,ite_true]
    refine ⟨c,?_,sites,by simpa using is,adds.trans adds'⟩
    simp only [loader_site,push,run,run',bind_ok,bind_tc_ok]

theorem textual_other {s : Full} {fn : Bool} (h : s.rtype.val ≠ 2) : textual s fn = false := by simp [textual,h]
theorem asks_other {bar writes : Bool} {t : Nat} (h : t ≠ 1) : asks bar writes t = wants writes t := by simp [asks,h]

/-- A 64-bit word in read-only data. -/
theorem Library.word (l : Library s g fn) (a : Demands) (h : Honest a) (room : a.imports.val.length + 1 < Std.Usize.max) :
    ∃ b, word_need false s g a = ok b ∧ Adds g (asks (barred s fn) false 1) a b := by
  have dynamic : (s.flags &&& DYNAMIC != 0#u8) = true := by simpa using l.bound
  obtain ⟨b,r,x⟩ := import_adds a h (by omega) g .AbsRef
  have few : b.imports.val.length < Std.Usize.max := by have := x.grown; simp at this; omega
  obtain ⟨c,q,y⟩ := import_adds b x.honest few g .TextWord
  obtain ⟨d,q',y'⟩ := import_adds b x.honest few g .Direct
  simp only [word_need,dynamic_flag,dynamic,l.copied,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
  cases barred s fn
  · exact ⟨d,by simp only [fixed_need,r,q',bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false],x.trans y'⟩
  · exact ⟨c,by simp only [nocopy_word,r,q,bind_ok,bind_tc_ok,ite_true],x.trans y⟩

/-- The scan of a relocation whose symbol a shared library defines. -/
theorem library_need (options : bald_reloc_scan.X86ScanOptions) (plain : options.symbolic_ifuncs = none) (l : Library s g fn)
    (wide : s.cx.obj.elf32 = false) (c : Std.U8) (class_ : c.val / 16 % 8 = sort s.rtype.val) (type_ : s.rtype.val ∈ addresses)
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    ∃ b, import_need options c s g sec a site = ok (.Ok 0#usize,b) ∧
      if textual s fn || left s sec.writable fn then ∃ sites, sites.val = a.absolute.val ++ [site] ∧
        Adds g (waiting (textual s fn)) {a with has_pc_relative_imports := true, absolute := sites} b
      else Adds g (asks (barred s fn) sec.writable s.rtype.val) a b := by
  obtain ⟨k,vk,sh,sh',mask⟩ := sort_byte c
  rw [class_] at vk
  have one (x) := import_adds a h (by omega) g x
  obtain ⟨slot,thread⟩ : s.rtype.val ∉ slots ∧ s.rtype.val ∉ threads := by
    have : ∀ n ∈ addresses, n ∉ slots ∧ n ∉ threads := by decide
    exact this _ type_
  have two : ∃ b, fixed_need g a = ok b ∧ Adds g [.AbsRef,.Direct] a b := by
    obtain ⟨b,r,x⟩ := one .AbsRef
    obtain ⟨d,q,y⟩ := import_adds b x.honest (by have := x.grown; simp at this; omega) g .Direct
    exact ⟨d,by simp only [fixed_need,r,q,bind_ok,bind_tc_ok],x.trans y⟩
  unfold import_need
  simp only [sh,sh',mask,l.settled,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  by_cases word : s.rtype.val ∈ [1,10,11]
  · have ks : k = 6#u8 := UScalar.eq_of_val_eq (by rw [vk]; simp only [sort,word,ite_true]; rfl)
    have no : left s sec.writable fn = false := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at word
      rcases word with w | w | w <;> simp [left,w]
    have other : ¬(s.rtype.val = 4 ∨ s.rtype.val = 31) := by simp only [List.mem_cons,List.not_mem_nil,or_false] at word; omega
    have txt : textual s fn = false := textual_other (by simp only [List.mem_cons,List.not_mem_nil,or_false] at word; omega)
    subst ks
    simp only [no,txt,Bool.or_self,Bool.false_eq_true,ite_false,ite_true]
    by_cases full : s.rtype.val = 1
    · have t : s.rtype = R_X86_64_64 := UScalar.eq_of_val_eq (by rw [full]; simp only [R_X86_64_64]; rfl)
      simp only [t,ite_true,l.weak,bind_ok,bind_tc_ok]
      cases w : sec.writable
      · obtain ⟨d,r,x⟩ := l.word a h room
        refine ⟨d,?_,by rw [show R_X86_64_64.val = 1 by simp only [R_X86_64_64]; rfl]; exact x⟩
        cases s.cx.common.lld <;> simp only [r,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true] <;> rfl
      · obtain ⟨d,r,x⟩ := one .AbsRef
        refine ⟨d,?_,by simpa [R_X86_64_64,asks,wants,slots,threads] using x⟩
        simp only [word_need,r,bind_ok,bind_tc_ok,ite_true]; rfl
    · have t : ¬s.rtype = R_X86_64_64 := fun h => full (by rw [h]; simp only [R_X86_64_64]; rfl)
      obtain ⟨d,r,x⟩ := two
      refine ⟨d,?_,by rw [asks_other full]; simpa [wants,slot,thread,other,word,full] using x⟩
      simp only [t,wide,r,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]; rfl
  · by_cases call : s.rtype.val = 4 ∨ s.rtype.val = 31
    · have ks : k = 3#u8 := UScalar.eq_of_val_eq (by rw [vk]; simp only [sort,word,call,ite_true,ite_false]; rfl)
      have no : left s sec.writable fn = false := by rcases call with w | w <;> simp [left,w]
      subst ks
      obtain ⟨d,r,x⟩ := one .PltCall
      refine ⟨d,?_,by rw [asks_other (by omega),textual_other (by omega)]; simpa [no,wants,slot,thread,call] using x⟩
      simp only [relaxable_flag,l.fixed,r,bind_ok,bind_tc_ok,ite_true]; rfl
    · have ks : k = 1#u8 := UScalar.eq_of_val_eq (by rw [vk]; simp only [sort,word,call,ite_false]; rfl)
      subst ks
      have not1 : s.rtype.val ≠ 1 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at word; omega
      have through : ifunc_through_plt options s g = ok false := by
        unfold ifunc_through_plt
        split <;> simp only [plain,core.option.Option.is_some_and,bald_reloc_scan_loop.FileCx.x86_pc64_uses_plt,bind_ok,bind_tc_ok,
          Bool.false_eq_true,ite_false]
      have kept := l.kept sec a h site room space
      simp only [direct_need,through,l.local,l.moves,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      split at kept
      · rename_i yes
        obtain ⟨d,r,x⟩ := kept
        refine ⟨d,by simp only [r,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,ite_true]; rfl,by simpa only [yes,ite_true] using x⟩
      · rename_i no
        obtain ⟨d,r,x⟩ := one .Direct
        rw [asks_other not1]
        refine ⟨d,by simp only [kept,r,core.result.Result.Insts.CoreOpsTry.branch,uncurry,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]; rfl,by simpa [no,wants,slot,thread,call,word,not1] using x⟩

/-- The same on the full path, which takes the types with a GOT slot and, in a PIE that names absolute symbols, all others too.
A slot itself is the subject of `record_got_need`. -/
theorem library_full (l : Library s g fn) (type_ : s.rtype.val ∈ addresses ++ slots ++ threads)
    (sec : X86Section) (site : bald_input_types.SectionRelocationId) (a : Demands) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    ∃ b, full_need s g sec a site = ok (.Ok 0#usize,b) ∧
      if textual s fn || left s sec.writable fn then ∃ sites, sites.val = a.absolute.val ++ [site] ∧
        Adds g (waiting (textual s fn)) {a with has_pc_relative_imports := true, absolute := sites} b
      else Adds g (asks (barred s fn) sec.writable s.rtype.val) a b := by
  have one (x) := import_adds a h (by omega) g x
  have two : ∃ b, fixed_need g a = ok b ∧ Adds g [.AbsRef,.Direct] a b := by
    obtain ⟨b,r,x⟩ := one .AbsRef
    obtain ⟨d,q,y⟩ := import_adds b x.honest (by have := x.grown; simp at this; omega) g .Direct
    exact ⟨d,by simp only [fixed_need,r,q,bind_ok,bind_tc_ok],x.trans y⟩
  have kept := l.kept sec a h site room space
  unfold full_need
  simp only [l.local,l.shared,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  split at kept
  · rename_i yes
    obtain ⟨d,r,x⟩ := kept
    have pc : s.rtype.val = 2 ∨ s.rtype.val = 24 := by
      simp only [left,textual,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at yes
      rcases yes with ⟨_,y⟩ | ⟨_,y⟩
      · exact .inl y
      · exact y
    refine ⟨d,?_,by simpa only [yes,ite_true] using x⟩
    rcases pc with t | t
    · rw [show s.rtype = 2#u32 from UScalar.eq_of_val_eq t]
      simp only [r,uncurry,bind_ok,bind_tc_ok,ite_true]
      rfl
    · rw [show s.rtype = 24#u32 from UScalar.eq_of_val_eq t]
      simp only [r,uncurry,bind_ok,bind_tc_ok,ite_true]
      rfl
  · rename_i no
    simp only [kept,uncurry,l.moves,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,no,relaxable_flag,l.fixed,lift,ite_true]
    have pick (k : ImportKind) {n : Nat} (v : s.rtype.val = n) (w : asks (barred s fn) sec.writable n = [k]) :
        ∃ b, (do let o ← Demands.import a g k; ok (core.result.Result.Ok 0#usize,o) : Result (core.result.Result Std.Usize anyhow.Error × Demands)) = ok (.Ok 0#usize,b) ∧
          Adds g (asks (barred s fn) sec.writable s.rtype.val) a b := by
      obtain ⟨d,r,x⟩ := one k
      exact ⟨d,by simp only [r,bind_ok,bind_tc_ok],by rw [v,w]; exact x⟩
    simp only [addresses,slots,threads,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
    · rw [show s.rtype = 1#u32 from UScalar.eq_of_val_eq t] at pick ⊢
      cases w : sec.writable
      · obtain ⟨d,r,x⟩ := l.word a h room
        refine ⟨d,?_,x⟩
        change (do let o ← word_need false s g a; ok (core.result.Result.Ok 0#usize,o)) = _
        simp only [r,bind_ok,bind_tc_ok]
      · obtain ⟨d,r,x⟩ := one .AbsRef
        refine ⟨d,?_,by simpa [asks,wants,slots,threads] using x⟩
        change (do let o ← word_need true s g a; ok (core.result.Result.Ok 0#usize,o)) = _
        simp only [word_need,r,bind_ok,bind_tc_ok,ite_true]
    · rw [show s.rtype = 2#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .PltCall rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 10#u32 from UScalar.eq_of_val_eq t]
      obtain ⟨d,r,x⟩ := two
      refine ⟨d,?_,by rw [asks_other (by decide)]; exact x⟩
      change (do let o ← fixed_need g a; ok (core.result.Result.Ok 0#usize,o)) = _
      simp only [r,bind_ok,bind_tc_ok]
    · rw [show s.rtype = 11#u32 from UScalar.eq_of_val_eq t]
      obtain ⟨d,r,x⟩ := two
      refine ⟨d,?_,by rw [asks_other (by decide)]; exact x⟩
      change (do let o ← fixed_need g a; ok (core.result.Result.Ok 0#usize,o)) = _
      simp only [r,bind_ok,bind_tc_ok]
    · rw [show s.rtype = 12#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 13#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 14#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 15#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 24#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 25#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 26#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 29#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Direct rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .PltCall rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 3#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 9#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 27#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 28#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 30#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 41#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 42#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 43#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 46#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 49#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 19#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 22#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 34#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 44#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 45#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 47#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 48#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 50#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)
    · rw [show s.rtype = 51#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl (by rw [asks_other (by decide)]; rfl)

#print axioms library_need
#print axioms library_full
end Imports
