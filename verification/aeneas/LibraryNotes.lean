import FileNotes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan of a shared library notes for each relocation, and so for a whole section. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Scan.Slots Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A file of a shared library. -/
structure Dso (cx : FileCx) : Prop extends Listed cx where
  shared : cx.shared = true
  pic : cx.common.pic = true
  machine : cx.obj.e_machine.val = 62
  direct : cx.common.gnu_hidden_calls = false

theorem reads_shared {cx : FileCx} (dso : Dso cx) {g : Id} (bound : Shared cx g) (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) :
    ∃ s : Full, Site_ z s ∧ Exported s ∧ s.rtype.val = (row z.rela).code ∧ s.si.val = (row z.rela).symbol ∧ s.gidx = some g ∧ s.cx = cx ∧ s.rela = z.rela ∧
      s.flags &&& RELAXABLE = 0#u8 ∧ Full.interposable s = ok (some g) ∧ Site.interposable z = ok (some g) := by
  obtain ⟨f,at_,bound,fixed,plain_⟩ := bound
  obtain ⟨s,a,vt,vs,gi,cxs,rs,flags_,i,j⟩ := reads_flags z file names at_ bound plain_
  exact ⟨s,a,⟨by rw [cxs]; exact dso.shared,by rw [cxs]; exact dso.pic,by rw [flags_]; exact fixed⟩,vt,vs,gi,cxs,rs,by rw [flags_]; exact fixed,i,j⟩

/-- The types without a slot that a shared library may have for a symbol of its own. -/
def ownTypes : List Nat := [0,1,2,4,13,15,24,25,26,29,31]

/-- The symbol of a relocation, as the key of a slot: a global, or a local one of this file. -/
def Target (cx : FileCx) (r : bald_elf_abi.Rela) (t : GotTarget) : Prop :=
  (∃ g, Names cx r g ∧ t = .Global g) ∨ (∀ si : Std.Usize, si.val = (row r).symbol → FileCx.global cx si = ok none) ∧ ∃ u : Std.U32, u.val = (row r).symbol ∧ t = .Local cx.file u

/-- What the scan reads about a relocation with a symbol of the library's own. -/
theorem reads_own {cx : FileCx} (dso : Dso cx) (z : Site) (file : z.cx = cx) (home : Home cx (row z.rela).symbol) {t : GotTarget} (target : Target cx z.rela t)
    (x : X86) (own : x.options.initial_exec = none) :
    ∃ s : Full, Site_ z s ∧ s.rtype.val = (row z.rela).code ∧ s.si.val = (row z.rela).symbol ∧ s.cx = cx ∧ Held x s t := by
  obtain ⟨u,ru,vu⟩ := symbol z.rela
  obtain ⟨c,rc,vc⟩ := code z.rela
  obtain ⟨g,rg,mem⟩ := listed cx (UScalar.cast .Usize u)
  obtain ⟨f,rf,even⟩ := flags cx dso.known g mem (home.even vu rg)
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row z.rela).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  let s : Full := ⟨cx,z.rela,c,UScalar.cast .Usize u,g,f⟩
  refine ⟨s,⟨⟨rc,⟨u,ru,rfl⟩,rg,rf⟩,file.symm,rfl⟩,vc,cast,rfl,?_,Scan.Static.interposable s even,dso.shared,own⟩
  rcases target with ⟨k,names,rfl⟩ | ⟨none_,v,vv,rfl⟩
  · have : g = some k := by have := rg.symm.trans (names _ cast); simpa using this
    simp only [Full.got_target,s,ru,this,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target_of,GotTarget.global,bind_ok,bind_tc_ok]
  · have : g = none := by have := rg.symm.trans (none_ _ cast); simpa using this
    have same : u = v := UScalar.eq_of_val_eq (vu.trans vv.symm)
    simp only [Full.got_target,s,ru,this,same,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,target_of,GotTarget.local,bind_ok,bind_tc_ok]

/-- The uses and slots of a relocation of a shared library, and whether its field waits for the loader. That is so for every 64-bit word too, which is not
repeated here. -/
inductive Exports (cx : FileCx) (text : X86Section) (r : bald_elf_abi.Rela) : List (Id × ImportKind) → List GotEntry → Bool → Prop
  /-- A field with an address or a distance of the library's own. -/
  | own : Home cx (row r).symbol → (row r).code ∈ ownTypes → Exports cx text r [] [] false
  /-- A slot for a symbol of the library's own: an access to a thread-local variable, or a GOT reference that the linker cannot change. -/
  | held {t} : Home cx (row r).symbol → Target cx r t → (row r).code ∈ kept ++ offsets ++ 19 :: 20 :: descriptors →
      ((row r).code ∉ kept → ∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n) → Exports cx text r [] [ownSlot t (row r).code] false
  /-- A load through the GOT of an address of the library's own. `f` is what its instruction allows the linker to do. -/
  | load {s t x f} : Home cx (row r).symbol → Read cx r s t → s.cx.obj.symbols.val[s.si.val]? = some x → (row r).code ∈ kept ++ relaxed →
      bald_x86_got_relax.classify_gotpcrel_for s.rtype text.bytes r.r_offset r.r_addend text.executable cx.common.lld = ok f →
        Exports cx text r [] (gotSlots true s x f t (row r).code) false
  /-- A word that the loader fills, or a call through a PLT entry. -/
  | address {g} : Names cx r g → Shared cx g → (row r).code ∈ [1,4,31] → Exports cx text r [(g,if (row r).code = 1 then .AbsRef else .PltCall)] [] false
  /-- A distance that only GNU mode leaves to the loader. -/
  | distance {g} : Names cx r g → Shared cx g → (row r).code ∈ distances → cx.common.lld = false → (row r).code = 24 ∨ text.writable = true ∧ (row r).code = 2 →
      Exports cx text r [(g,.AbsRef)] [] true
  /-- A use through the GOT. -/
  | slot {g} : Names cx r g → Shared cx g → (row r).code ∈ slots ++ offsets ++ 19 :: descriptors → (row r).symbol < cx.obj.symbols.val.length →
      ((row r).code ∉ slots → ∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n) →
        Exports cx text r [(g,slotUse (row r).code)] [slotOf g (row r).code] false

theorem shared_bits (c : Std.U8) (n : Nat) (absolute : Bool) (is : c.val = Scan.Classes.specOf false true absolute n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) :
    (n ∈ ownTypes ++ distances → c.val / 16 % 8 = (if n = 0 then 0 else sharedSort n) ∧ c &&& 12#u8 = 0#u8) ∧ (n ∈ slots ++ offsets ++ 19 :: 20 :: descriptors → c &&& 12#u8 ≠ 0#u8 ∧
      kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL) ∧
        (n ∈ ownTypes ++ distances ++ slots ++ offsets ++ 19 :: 20 :: descriptors → c.val % 2 = 1 ∧ ¬(c &&& 140#u8) = 0#u8) := by
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have all : ∀ n ∈ ownTypes ++ distances, ∀ a, (Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) / 16 % 8 = (if n = 0 then 0 else sharedSort n) ∧
        (Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 12 = 0 := by decide
    exact ⟨by rw [is]; exact (all n h _).1,by rw [masked,is]; exact (all n h _).2⟩
  · have all : ∀ n ∈ slots ++ offsets ++ 19 :: 20 :: descriptors, ∀ a, ¬(Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 12 = 0 ∧
        (Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) / 16 % 8 = 0 := by decide
    refine ⟨by rw [ne_eq,masked,is]; exact (all n h _).1,fun e => ?_⟩
    obtain ⟨k,vk,_,_,mask⟩ := sort_byte c
    have : k = bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL := mask.symm.trans e
    rw [is,(all n h _).2,this] at vk
    exact absurd vk (by simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL]; decide)
  · have all : ∀ n ∈ ownTypes ++ distances ++ slots ++ offsets ++ 19 :: 20 :: descriptors, ∀ a,
        (Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) % 2 = 1 ∧
          ¬(Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 140 = 0 := by decide
    exact ⟨by rw [is]; exact (all n h _).1,by rw [masked,is]; exact (all n h _).2⟩

/-- The scan notes what `Exports` says. -/
theorem exports_ready (x : X86) (own : x.options.initial_exec = none) (ifuncs : x.options.symbolic_ifuncs = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false true true false absolute = ok x.classes)
    (cx : FileCx) (dso : Dso cx) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (i : Std.Usize) (r : bald_elf_abi.Rela) (lt : i.val < count rows)
    {uses new late} (asked : Exports cx text r uses new late) : Ready x cx shndx text rows i r uses new 0#usize late := by
  obtain ⟨table_,built,looks⟩ := Scan.Classes.every_table false true true absolute
  have : table_ = x.classes := by rw [built] at table; simpa using table
  subst this
  have legal : (row r).code ∈ ownTypes ++ distances ++ slots ++ offsets ++ 19 :: 20 :: descriptors := by
    simp only [List.append_assoc,List.mem_append] at asked ⊢
    cases asked with
    | own _ h => exact .inl h
    | address _ _ h => exact .inl (by revert h; generalize (row r).code = n; revert n; decide)
    | distance _ _ h => exact .inr (.inl h)
    | load _ _ _ h _ => exact .inr (.inr (by revert h; generalize (row r).code = n; revert n; decide))
    | held _ _ h => exact .inr (.inr (by revert h; generalize (row r).code = n; revert n; decide))
    | slot _ _ h => exact .inr (.inr (by revert h; generalize (row r).code = n; revert n; decide))
  obtain ⟨c,cls,is⟩ := known x cx.obj r (by
    rw [looks]
    have all : ∀ n ∈ ownTypes ++ distances ++ slots ++ offsets ++ 19 :: 20 :: descriptors, ∀ a,
        (Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) % 2 = 1 := by decide
    exact all _ legal _)
  rw [looks] at is
  obtain ⟨low,high,bits⟩ := shared_bits c _ absolute is
  have low_ : i.val < 2^32 := by omega
  let z : Site := ⟨cx,shndx,rows,i,r,true⟩
  refine ⟨⟨c,cls,word_is c _ (by
    have all : ∀ n ∈ ownTypes ++ distances ++ slots ++ offsets ++ 19 :: 20 :: descriptors, ∀ a, ((Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 2 = 0 ↔ n ≠ 1) := by decide
    rw [is]; exact all _ legal _) x,some_bits x cx c (bits legal).2,fun a honest r1 r2 r3 _ _ => ?_⟩,?_,?_,.inl rfl⟩
  rotate_left
  · cases asked with
    | load => exact gotSlots_few _ _ _ _ _ _
    | _ => simp
  · cases asked with
    | distance _ _ h => intro one; rw [one] at h; exact absurd h (by decide)
    | _ => exact fun _ => rfl
  have weak : weak_without_plt z text = ok false := by
    unfold weak_without_plt
    simp only [Site.shared,z,dso.shared,dso.pic,bind_ok,bind_tc_ok,ite_true]
    repeat' split
    all_goals rfl
  have noted : Noted c z a a := by unfold Noted; rw [local_call_same a z dso.direct,ite_self]
  cases asked with
  | own home type_ =>
    refine ⟨a,?_,Notes.none honest⟩
    have low := (low (List.mem_append_left _ type_)).2
    obtain ⟨u,ru,vu⟩ := symbol r
    obtain ⟨g,rg,mem⟩ := listed cx (UScalar.cast .Usize u)
    have none_ : Site.interposable z = ok none := by
      simp only [Site.interposable,Site.gidx,Site.si,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
      exact no_flag cx dso.known g mem (home.even vu rg)
    have quiet : (if kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK = bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL
        then Demands.local_call a z else ok a) = ok a := by rw [local_call_same a z dso.direct,ite_self]
    change X86.site x c z text a = _
    unfold X86.site
    simp only [(kind_exact c).1,(kind_exact c).2,lift,quiet,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
      show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,low,ite_true,none_]
  | held home target type_ thread =>
    obtain ⟨s,at_,vt,vs,cxs,l⟩ := reads_own dso z rfl home target x own
    have wide : (row r).code ∈ slots ++ offsets ++ 19 :: 20 :: descriptors ∧ (row r).code ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors := by
      revert type_; generalize (row r).code = n; revert n; decide
    obtain ⟨f1,f2⟩ := high wide.1
    obtain ⟨id,run,_⟩ := site_full at_ own c f1 f2 (by rw [vt]; exact wide.2) ⟨small.1,low_⟩ text a
    have need := run (.inl (by rw [cxs]; exact dso.shared))
    rw [own_full l.free text a id (by rw [vt]; exact wide.2)] at need
    obtain ⟨v,is,slot⟩ : ∃ v, v.val = a.got.val ++ [ownSlot _ s.rtype.val] ∧ X86.record_got_need x s text a = ok (.Ok 0#usize,{a with got := v}) := by
      by_cases k : (row r).code ∈ kept
      · exact own_address l.target text a r1 (by rw [vt]; exact k)
      · refine own_thread l (by rw [cxs]; exact thread k _ vs) text a r1 ?_
        rw [vt]
        rw [List.append_assoc] at type_
        exact (List.mem_append.mp type_).resolve_left k
    rw [vt] at is
    exact ⟨{a with got := v},need.trans slot,honest,by simp,is,by simp,by simp,rfl,Nat.le_succ _,Nat.le_succ _,rfl,rfl⟩
  | load home read at_ type_ use =>
    obtain ⟨f1,f2⟩ := high (by revert type_; generalize (row r).code = n; revert n; decide)
    have code_ := read.code
    obtain ⟨b,run,notes⟩ := got_site (m := x) (z := z) read (home_free dso.known read home) own keep (pic := true)
      (by rw [show z.cx.shared = true from dso.shared,Bool.or_true]) c f1 f2 at_ text (by rw [code_]; exact type_)
      (by rw [read.row,read.file]; exact use) ⟨small.1,low_⟩ a honest r1
    rw [code_] at notes
    exact ⟨b,run,notes⟩
  | address names bound type_ =>
    obtain ⟨s,at_,l,vt,vs,gi,cxs,_,_,_,j⟩ := reads_shared dso bound z rfl names
    have m : (row r).code ∈ ownTypes ++ distances ∧ (row r).code ≠ 0 := by revert type_; generalize (row r).code = n; revert n; decide
    obtain ⟨k1,k2⟩ := low m.1
    rw [ite_eq_right m.2] at k1
    obtain ⟨id,rid⟩ := site_id shndx i small.1 low_
    obtain ⟨b,run,adds⟩ := exported_need x.options l c (by rw [vt]; exact k1) (by rw [vt]; exact type_) text id a honest (by omega)
    refine ⟨b,?_,by rw [vt] at adds; exact adds_notes adds (by simp)⟩
    exact (need_site x z at_ weak j c k2 noted rid).trans run
  | @distance g names bound type_ gnu stays =>
    obtain ⟨s,at_,l,vt,vs,gi,cxs,_,_,_,j⟩ := reads_shared dso bound z rfl names
    have m : (row r).code ≠ 0 := by revert type_; generalize (row r).code = n; revert n; decide
    obtain ⟨k1,k2⟩ := low (List.mem_append_right _ type_)
    rw [ite_eq_right m] at k1
    have rid := named_ shndx i small.1 low_
    have w : waits s text.writable = true := by
      unfold waits
      rw [cxs,gnu,vt]
      rcases stays with h | ⟨p,h⟩
      · rw [show (row z.rela).code = 24 from h]; rfl
      · rw [show (row z.rela).code = 2 from h,p]; rfl
    have need := exported_distance x.options ifuncs l c (by rw [vt]; exact k1) (by rw [vt]; exact type_) text (ident shndx.val i.val) a honest (g := g) r2 r3
    rw [ite_eq_left w] at need
    obtain ⟨b,run,sites,is,adds⟩ := need
    have n := adds_notes adds (by simp)
    exact ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,n.honest,n.uses,n.got,n.grown,by rw [adds.rest]; simp [is],n.consumed,n.named,n.calls,n.ifuncs⟩
  | slot names bound type_ read thread =>
    obtain ⟨s,at_,l,vt,vs,gi,cxs,_,fx,i',_⟩ := reads_shared dso bound z rfl names
    obtain ⟨f1,f2⟩ := high (by revert type_; generalize (row r).code = n; revert n; decide)
    obtain ⟨b,run,asks⟩ := slot_site (m := x) at_ ⟨gi,i',fx,by rw [vs,cxs]; exact read,own⟩ c f1 f2
      (by rw [vt,cxs]; rcases List.mem_append.mp type_ with h | h
          · exact .inl h
          · exact .inr ⟨dso.shared,h⟩)
      (fun no => by rw [cxs]; exact thread (by rw [vt] at no; exact no) _ vs) ⟨small.1,low_⟩ text a honest r2 r1
    rw [vt] at asks
    exact ⟨b,run,asks_notes asks⟩

/-- **A loaded section of a shared library.** The scan accepts it, and asks the loader for exactly the uses of symbols and the GOT slots that `Exports`
gives its relocations, in their order. -/
theorem library_section (x : X86) (own : x.options.initial_exec = none) (ifuncs : x.options.symbolic_ifuncs = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false true true false absolute = ok x.classes)
    (cx : FileCx) (dso : Dso cx) (once : cx.common.all_errors = false) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (left : Nat → Bool) (named stub : Nat → List GotTarget)
    (asked : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) →
      ∃ late, left i.val = (decide ((row r).code = 1) || late) ∧ Exports cx text r (uses i.val) (new i.val) late ∧
        named i.val = (if cx.has_ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if cx.has_ifuncs then stubsOf cx head r else []))
    (out : Demands) (honest : Honest out) (more : Nat) (room : Room out (count rows + more)) :
    ∃ b, scan_relocations cx.has_ifuncs (target (σ := σ)) x cx shndx rows true text out = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields shndx.val left)) (whole rows named) (whole rows stub) more out b := by
  refine section_notes cx.has_ifuncs x cx dso.toListed dso.machine once shndx text rows head is loaded small uses new (fun _ => 0#usize) left named stub (fun i r here _ => ?_) (by simp) out honest more room
  have lt : i.val < count rows := by
    by_contra over
    have := (past rows i over).symm.trans here
    simp at this
  obtain ⟨late,is_,asked,isNamed,isStub⟩ := asked i r here
  exact ⟨late,is_,exports_ready x own ifuncs keep absolute table cx dso shndx text rows small i r lt asked,isNamed,isStub⟩

#print axioms library_section
end Scan.Loop
