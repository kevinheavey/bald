import ScanSizes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan of a shared library notes for an IFUNC that the library exports. With `-Bsymbolic`, GNU mode binds calls and addresses in the library itself. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Scan.Slots Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The library exports an IFUNC, so its flags are 1 and 16. -/
def Resolver (cx : FileCx) (g : Id) : Prop := ∃ f : Std.U8, cx.global_flags.val[g.val]? = some f ∧ f &&& 1#u8 ≠ 0#u8 ∧ f &&& RELAXABLE = 0#u8 ∧ f &&& IFUNC ≠ 0#u8

/-- The set of IFUNCs that the library binds itself says this about `g`. Without `-Bsymbolic`, it is empty. -/
def Binds (x : X86) (g : Id) (b : Bool) : Prop := match x.options.symbolic_ifuncs with
  | none => b = false
  | some ids => std.collections.hash.set.HashSet.contains (core.borrow.Borrow.Blanket bald_input_types.GlobalId) bald_input_types.GlobalId.Insts.CoreCmpEq ids g = ok b

/-- The uses and slots of a relocation of a shared library that names an IFUNC of its own, and whether the loader writes the field. -/
inductive Resolves (x : X86) (cx : FileCx) (text : X86Section) (r : bald_elf_abi.Rela) : List (Id × ImportKind) → List GotEntry → Bool → Prop
  /-- A word that the loader fills, or a call through a PLT entry. -/
  | address {g} : Names cx r g → Resolver cx g → (row r).code ∈ [1,4,31] → Resolves x cx text r [(g,if (row r).code = 1 then .AbsRef else .PltCall)] [] false
  /-- A distance to an IFUNC that the library binds itself is one to its PLT entry. -/
  | near {g} : Names cx r g → Resolver cx g → (row r).code = 2 → Binds x g true → Resolves x cx text r [(g,.PltCall)] [] false
  /-- So is a 64-bit distance to one that another module can define, since glibc cannot fill that. -/
  | wide {g} : Names cx r g → Resolver cx g → (row r).code = 24 → FileCx.x86_pc64_uses_plt cx x.options g = ok true → Resolves x cx text r [(g,.PltCall)] [] false
  /-- A distance in writable data that the loader fills. -/
  | distance {g} : Names cx r g → Resolver cx g → (row r).code = 2 → Binds x g false → cx.common.lld = false → text.writable = true → Resolves x cx text r [(g,.AbsRef)] [] true
  /-- A load through the GOT. The linker keeps it, whatever its instruction allows (`f`). -/
  | load {g s y f} : Names cx r g → Resolver cx g → Read cx r s (.Global g) → s.cx.obj.symbols.val[s.si.val]? = some y → (row r).code ∈ kept ++ relaxed →
      bald_x86_got_relax.classify_gotpcrel_for s.rtype text.bytes r.r_offset r.r_addend text.executable cx.common.lld = ok f →
        Resolves x cx text r [] [.Addr (.Global g)] false

/-- What the scan reads about such a relocation. The full path passes over the IFUNC, except for a word. -/
theorem reads_resolver {cx : FileCx} {g : Id} (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) (own : Resolver cx g) :
    ∃ s : Full, Site_ z s ∧ s.rtype.val = (row z.rela).code ∧ s.cx = cx ∧ s.gidx = some g ∧ s.flags &&& RELAXABLE = 0#u8 ∧ Site.interposable z = ok (some g) ∧
      ((row z.rela).code ≠ 1 → Full.interposable s = ok none) := by
  obtain ⟨f,at_,bound,fixed,resolver⟩ := own
  obtain ⟨u,ru,vu⟩ := symbol z.rela
  obtain ⟨t,rt,vt⟩ := code z.rela
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row z.rela).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  have same : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
  have rf : Slice.index_usize cx.global_flags (UScalar.cast .Usize g) = ok f := by simp [Slice.index_usize,same,at_]
  have global := names _ cast
  have one : bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by simp only [bald_reloc_scan.GF_INTERPOSABLE]; rw [Straight.shl _ _ (by decide)]; rfl
  have ifunc : bald_reloc_scan.GF_IFUNC = ok IFUNC := by simp only [bald_reloc_scan.GF_IFUNC]; rw [Straight.shl _ _ (by decide)]; rfl
  have on : (f &&& 1#u8 != 0#u8) = true := by simpa using bound
  let s : Full := ⟨cx,z.rela,t,UScalar.cast .Usize u,some g,f⟩
  have reads : Reads s := ⟨rt,⟨u,ru,rfl⟩,global,by
    simp only [s,core.option.Option.map_or,scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,
      bald_input_types.GlobalId.index,rf,bind_ok,bind_tc_ok]⟩
  refine ⟨s,⟨reads,file.symm,rfl⟩,vt,rfl,rfl,fixed,?_,fun word => ?_⟩
  · unfold Site.interposable FileCx.with_flag core.option.Option.filter
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,file,global,
      FileCx.with_flag.closure.Insts.CoreOpsFunctionFnOnceTupleShared2GlobalIdBool.call_once,bald_input_types.GlobalId.index,rf,on,lift,bind_ok,bind_tc_ok,ite_true]
  · have no : ¬t = bald_elf_types.R_X86_64_64 := by
      intro e; apply word; rw [← vt,e]; simp only [bald_elf_types.R_X86_64_64]; rfl
    unfold Full.interposable core.option.Option.filter
    simp only [s,Full.interposable.closure.Insts.CoreOpsFunctionFnOnceTupleShared4GlobalIdBool.call_once,one,on,ifunc,resolver,no,lift,bind_ok,bind_tc_ok,ite_true,ite_false,
      decide_false,Bool.false_eq_true]

theorem Binds.through {x : X86} {g : Id} {b : Bool} (h : Binds x g b) {s : Full} (two : s.rtype.val = 2) : ifunc_through_plt x.options s g = ok b := by
  unfold ifunc_through_plt
  rw [show s.rtype = 2#u32 from UScalar.eq_of_val_eq two]
  change core.option.Option.is_some_and _ x.options.symbolic_ifuncs g = _
  unfold Binds at h
  cases e : x.options.symbolic_ifuncs with
  | none => rw [e] at h; simp only at h; rw [h]; rfl
  | some ids => rw [e] at h; exact h

/-- What the scan does with a relocation that names an IFUNC of the library. -/
theorem resolves_ready (x : X86) (own : x.options.initial_exec = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false true true false absolute = ok x.classes)
    (cx : FileCx) (dso : Dso cx) (shndx : Std.Usize) (text : X86Section) (rows : Relocations) (small : shndx.val < 2^32 ∧ count rows < 2^32) (i : Std.Usize) (r : bald_elf_abi.Rela)
    (lt : i.val < count rows) {uses new late} (asked : Resolves x cx text r uses new late) : Ready x cx shndx text rows i r uses new 0#usize late := by
  obtain ⟨table_,built,looks⟩ := Scan.Classes.every_table false true true absolute
  have : table_ = x.classes := by rw [built] at table; simpa using table
  subst this
  have legal : (row r).code ∈ ownTypes ++ distances ++ Imports.slots ++ offsets ++ 19 :: 20 :: descriptors := by
    cases asked with
    | address _ _ h => revert h; generalize (row r).code = n; revert n; decide
    | near _ _ h => rw [h]; decide
    | wide _ _ h => rw [h]; decide
    | distance _ _ h => rw [h]; decide
    | load _ _ _ _ h => revert h; generalize (row r).code = n; revert n; decide
  obtain ⟨c,cls,is⟩ := known x cx.obj r (by
    rw [looks]
    have all : ∀ n ∈ ownTypes ++ distances ++ Imports.slots ++ offsets ++ 19 :: 20 :: descriptors, ∀ a,
        (Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) % 2 = 1 := by decide
    exact all _ legal _)
  rw [looks] at is
  obtain ⟨low,high,bits⟩ := shared_bits c _ absolute is
  have low_ : i.val < 2^32 := by omega
  let z : Site := ⟨cx,shndx,rows,i,r,true⟩
  refine ⟨⟨c,cls,word_is c _ (by
    have all : ∀ n ∈ ownTypes ++ distances ++ Imports.slots ++ offsets ++ 19 :: 20 :: descriptors, ∀ a, ((Scan.Classes.specOf false true a n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 2 = 0 ↔ n ≠ 1) := by decide
    rw [is]; exact all _ legal _) x,some_bits x cx c (bits legal).2,fun a honest r1 r2 r3 _ _ => ?_⟩,?_,?_,.inl rfl⟩
  rotate_left
  · cases asked with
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
  have rid := named_ shndx i small.1 low_
  have direct {n : Nat} (h : (row r).code = n) (m : n ∈ ownTypes ++ distances ∧ n ≠ 0) : c.val / 16 % 8 = sharedSort (row r).code ∧ c &&& 12#u8 = 0#u8 := by
    obtain ⟨k1,k2⟩ := low (by rw [h]; exact m.1)
    rw [ite_eq_right (by rw [h]; exact m.2)] at k1
    exact ⟨k1,k2⟩
  cases asked with
  | @address g names resolver type_ =>
    obtain ⟨s,at_,vt,cxs,_,fixed,j,_⟩ := reads_resolver z rfl names resolver
    have l : Exported s := ⟨by rw [cxs]; exact dso.shared,by rw [cxs]; exact dso.pic,fixed,at_.type_⟩
    obtain ⟨k1,k2⟩ := direct rfl (by revert type_; generalize (row r).code = n; revert n; decide)
    obtain ⟨b,run,adds⟩ := exported_need x.options l c (by rw [vt]; exact k1) (by rw [vt]; exact type_) text (ident shndx.val i.val) a honest (g := g) (by omega)
    exact ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,by rw [vt] at adds; exact adds_notes adds (by simp)⟩
  | @near g names resolver two binds =>
    obtain ⟨s,at_,vt,cxs,_,fixed,j,_⟩ := reads_resolver z rfl names resolver
    have l : Exported s := ⟨by rw [cxs]; exact dso.shared,by rw [cxs]; exact dso.pic,fixed,at_.type_⟩
    obtain ⟨k1,k2⟩ := direct two (by decide)
    obtain ⟨b,run,adds⟩ := exported_through x.options (binds.through (vt.trans two)) l c (by rw [vt]; exact k1) (by rw [vt]; change (row r).code ∈ _; rw [two]; decide) text (ident shndx.val i.val) a honest (by omega)
    exact ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,adds_notes adds (by simp)⟩
  | @wide g names resolver four uses_ =>
    obtain ⟨s,at_,vt,cxs,_,fixed,j,_⟩ := reads_resolver z rfl names resolver
    have l : Exported s := ⟨by rw [cxs]; exact dso.shared,by rw [cxs]; exact dso.pic,fixed,at_.type_⟩
    obtain ⟨k1,k2⟩ := direct four (by decide)
    have through : ifunc_through_plt x.options s g = ok true := by
      unfold ifunc_through_plt
      rw [show s.rtype = 24#u32 from UScalar.eq_of_val_eq (vt.trans four)]
      change FileCx.x86_pc64_uses_plt s.cx x.options g = ok true
      rw [cxs]; exact uses_
    obtain ⟨b,run,adds⟩ := exported_through x.options through l c (by rw [vt]; exact k1) (by rw [vt]; change (row r).code ∈ _; rw [four]; decide) text (ident shndx.val i.val) a honest (by omega)
    exact ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,adds_notes adds (by simp)⟩
  | @distance g names resolver two binds gnu stays =>
    obtain ⟨s,at_,vt,cxs,_,fixed,j,_⟩ := reads_resolver z rfl names resolver
    have l : Exported s := ⟨by rw [cxs]; exact dso.shared,by rw [cxs]; exact dso.pic,fixed,at_.type_⟩
    obtain ⟨k1,k2⟩ := direct two (by decide)
    have w : waits s text.writable = true := by
      unfold waits
      rw [cxs,gnu,vt]
      rw [show (row z.rela).code = 2 from two,stays]; rfl
    have need := exported_distance x.options (binds.through (vt.trans two)) l c (by rw [vt]; exact k1) (by rw [vt]; change (row r).code ∈ _; rw [two]; decide) text (ident shndx.val i.val) a honest r2 r3
    rw [ite_eq_left w] at need
    obtain ⟨b,run,sites,is,adds⟩ := need
    have n := adds_notes adds (by simp)
    exact ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,n.honest,n.uses,n.got,n.grown,by rw [adds.rest]; simp [is],n.consumed,n.named,n.calls,n.ifuncs⟩
  | @load g s y f names resolver read at_ type_ use =>
    obtain ⟨s',site,_,_,gi,fixed,_,free⟩ := reads_resolver z rfl names resolver
    obtain rfl : s = s' := Site_.unique (z := z) ⟨read.toReads,read.file,read.row⟩ site
    obtain ⟨f1,f2⟩ := high (by revert type_; generalize (row r).code = n; revert n; decide)
    have code_ := read.code
    obtain ⟨b,run,notes⟩ := got_site (m := x) (z := z) read (free (by change (row r).code ≠ 1; revert type_; generalize (row r).code = n; revert n; decide)) own keep (pic := true)
      (by rw [show z.cx.shared = true from dso.shared,Bool.or_true]) c f1 f2 at_ text (by rw [code_]; exact type_)
      (by rw [read.row,read.file]; exact use) ⟨small.1,low_⟩ a honest r1
    have kept_ : gotSlots true s y f (.Global g) s.rtype.val = [.Addr (.Global g)] := by
      have fixed : s.flags &&& 2#u8 = 0#u8 := fixed
      unfold gotSlots loadSlots moves
      simp only [gi,fixed]
      split <;> simp
    rw [kept_] at notes
    exact ⟨b,run,notes⟩

#print axioms resolves_ready
end Scan.Loop
