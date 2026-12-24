import OwnLoads
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan of an executable notes for each relocation, and so for a whole section, if it links shared libraries. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Scan.Slots Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The flag of an IFUNC that the image defines. -/
def IFUNC : Std.U8 := 16#u8

/-- A shared library defines this global, and the executable gets the data by a copy if it needs its address. `fn` says whether it is a function. -/
structure Imported (cx : FileCx) (g : Id) (fn : Bool) : Prop where
  flags : ∃ f : Std.U8, cx.global_flags.val[g.val]? = some f ∧ f &&& 1#u8 ≠ 0#u8 ∧ f &&& DYNAMIC ≠ 0#u8 ∧ f &&& WEAK = 0#u8 ∧ f &&& RELAXABLE = 0#u8 ∧ f &&& IFUNC = 0#u8
  definition : ∃ x, cx.common.resolution.globals.val[g.val]? = some x ∧ ∃ d t a b, x.def = .Dynamic d t a b ∧ (fn = true ↔ t = 2#u8 ∨ t = 10#u8)

/-- The global that a relocation names. -/
def Names (cx : FileCx) (r : bald_elf_abi.Rela) (g : Id) : Prop := ∀ si : Std.Usize, si.val = (row r).symbol → FileCx.global cx si = ok (some g)

/-- What the scan reads about a relocation with a symbol that the loader binds. -/
theorem reads_flags {cx : FileCx} {g : Id} {f : Std.U8} (z : Site) (file : z.cx = cx) (names : Names cx z.rela g)
    (at_ : cx.global_flags.val[g.val]? = some f) (bound : f &&& 1#u8 ≠ 0#u8) (plain_ : f &&& IFUNC = 0#u8) :
    ∃ s : Full, Site_ z s ∧ s.rtype.val = (row z.rela).code ∧ s.si.val = (row z.rela).symbol ∧ s.gidx = some g ∧ s.cx = cx ∧ s.rela = z.rela ∧
      s.flags = f ∧ Full.interposable s = ok (some g) ∧ Site.interposable z = ok (some g) := by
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
  refine ⟨s,⟨reads,file.symm,rfl⟩,vt,cast,rfl,rfl,rfl,rfl,?_,?_⟩
  · unfold Full.interposable core.option.Option.filter
    simp only [s,Full.interposable.closure.Insts.CoreOpsFunctionFnOnceTupleShared4GlobalIdBool.call_once,one,on,ifunc,plain_,lift,bind_ok,bind_tc_ok,ite_true]
  · unfold Site.interposable FileCx.with_flag core.option.Option.filter
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,file,global,
      FileCx.with_flag.closure.Insts.CoreOpsFunctionFnOnceTupleShared2GlobalIdBool.call_once,bald_input_types.GlobalId.index,rf,on,lift,bind_ok,bind_tc_ok,ite_true]

/-- What the scan reads about a relocation with an imported symbol. -/
theorem reads {cx : FileCx} (copies : cx.common.no_copy_reloc = false) (shared : cx.shared = false) {g : Id} {fn : Bool} (imported : Imported cx g fn)
    (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) :
    ∃ s : Full, Site_ z s ∧ Library s g fn ∧ s.rtype.val = (row z.rela).code ∧ s.si.val = (row z.rela).symbol ∧ s.gidx = some g ∧ s.cx = cx ∧ s.rela = z.rela ∧
      s.flags &&& RELAXABLE = 0#u8 ∧ Full.interposable s = ok (some g) ∧ Site.interposable z = ok (some g) := by
  obtain ⟨f,at_,bound,dynamic,strong,fixed,plain_⟩ := imported.flags
  obtain ⟨s,a,vt,vs,gi,cxs,rs,rfl,i,j⟩ := reads_flags z file names at_ bound plain_
  exact ⟨s,a,⟨by rw [cxs]; exact shared,by rw [cxs]; exact copies,dynamic,strong,fixed,by rw [cxs]; exact imported.definition⟩,vt,vs,gi,cxs,rs,fixed,i,j⟩

/-- The symbol is not a weak name without a definition. -/
def Strong (cx : FileCx) (n : Nat) : Prop := ∀ (si : Std.Usize) g, si.val = n → FileCx.global cx si = ok (some g) → ∀ f, cx.global_flags.val[g.val]? = some f → f &&& WEAK = 0#u8

/-- The types that a position-independent executable has no use for, since the loader cannot write an address there. -/
def narrow : List Nat := [10,11,12,14]

/-- The uses and slots of a relocation of an executable, and whether it consumes the next one. -/
inductive Asked (pie : Bool) (cx : FileCx) (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela) : List (Id × ImportKind) → List GotEntry → Std.Usize → Prop
  /-- The linker settles a field with the address of a symbol of its own, and rewrites an access to a thread-local one. -/
  | own : Home cx (row r).symbol → (∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n) →
      (row r).code ∈ plain ∨ Single (nats text.bytes) (row r) → Asked pie cx text rows i r [] [] 0#usize
  | own_call (y) : Home cx (row r).symbol → (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok (some y)) →
      Call (nats text.bytes) cx.obj (row r) (row y) → Asked pie cx text rows i r [] [] 1#usize
  /-- A reference through the GOT to a symbol of the image. `f` is what its instruction allows the linker to do. -/
  | load {s t x f} : Home cx (row r).symbol → Read cx r s t → s.cx.obj.symbols.val[s.si.val]? = some x → (row r).code ∈ kept ++ relaxed →
      bald_x86_got_relax.classify_gotpcrel_for s.rtype text.bytes r.r_offset r.r_addend text.executable cx.common.lld = ok f →
        Asked pie cx text rows i r [] (gotSlots pie s x f t (row r).code) 0#usize
  /-- An address of a library's symbol. -/
  | address {g fn} : Names cx r g → Imported cx g fn → (row r).code ∈ addresses → (row r).symbol < cx.obj.symbols.val.length →
      Asked pie cx text rows i r ((if !cx.common.lld && text.writable && !fn && ((row r).code == 2 || (row r).code == 24) then [.AbsRef] else wants text.writable (row r).code).map (g,·)) [] 0#usize
  /-- A use through the GOT. -/
  | slot {g fn} : Names cx r g → Imported cx g fn → (row r).code ∈ slots ++ offsets → (row r).symbol < cx.obj.symbols.val.length →
      ((row r).code ∉ slots → ∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n) →
        Asked pie cx text rows i r [(g,slotUse (row r).code)] [slotOf g (row r).code] 0#usize
  /-- A general-dynamic access to a library's variable, with its call. -/
  | call {g fn} (y) : Names cx r g → Imported cx g fn → (row r).code = 19 → (row r).symbol < cx.obj.symbols.val.length →
      (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok (some y)) →
        Call (nats text.bytes) cx.obj (row r) (row y) → Asked pie cx text rows i r [(g,.Tls)] [.TpOff (.Global g)] 1#usize

theorem asks_notes {g : Id} {t : Nat} {new : List GotEntry} {a b : Demands} (h : Asks g t new a b) : Notes [(g,slotUse t)] new a b where
  honest := h.honest
  uses := by simpa using h.uses
  got := h.got
  grown := by have := h.grown; omega
  words := by rw [h.rest]; exact Nat.le_succ _
  consumed := by constructor <;> rw [h.rest]
  calls := by rw [h.rest]; exact Nat.le_succ _

theorem adds_notes {g : Id} {ks : List ImportKind} {a b : Demands} (h : Adds g ks a b) (few : ks.length ≤ 2) : Notes (ks.map (g,·)) [] a b where
  honest := h.honest
  uses x := by
    rw [h.listed]
    simp only [List.mem_map]
    refine or_congr_right ⟨fun ⟨p,q⟩ => ⟨x.2,q,by rw [← p]⟩,?_⟩
    rintro ⟨k,q,rfl⟩
    exact ⟨rfl,q⟩
  got := by rw [h.rest]; simp
  grown := by have := h.grown; omega
  words := by rw [h.rest]; exact Nat.le_succ _
  consumed := by constructor <;> rw [h.rest]
  calls := by rw [h.rest]; exact Nat.le_succ _

/-- Without absolute symbols the table of a position-independent executable differs in the narrow types only. -/
theorem same_table (pie absolute : Bool) (constants : pie = true → absolute = false) (n : Nat) (wide : pie = true → n ∉ narrow) :
    Scan.Classes.specOf pie false absolute n = Scan.Classes.spec n := by
  have small : n ∉ narrow → Scan.Classes.specOf pie false absolute n = Scan.Classes.spec n := by
    intro h
    simp only [narrow,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    cases pie <;> cases absolute <;> simp_all [Scan.Classes.specOf]
  cases pie with
  | true => exact small (wide rfl)
  | false =>
    by_cases h : n ∈ narrow
    · have all : ∀ n ∈ narrow, ∀ a, Scan.Classes.specOf false false a n = Scan.Classes.spec n := by decide
      exact all n h absolute
    · exact small h

private theorem through {α β : Type} {m : Result α} {x : α} (run : m = ok x) {f : α → Result β} {P : β → Prop} (h : ∃ l, f x = ok l ∧ P l) :
    ∃ l, (m >>= f) = ok l ∧ P l := by
  obtain ⟨l,r,p⟩ := h
  exact ⟨l,(Straight.pass run f).trans r,p⟩

/-- In GNU mode the scan of a position-independent executable also notes the calls to hidden functions of the image, and changes nothing else for them. -/
theorem call_noted (z : Site) (listed_ : Listed z.cx) (machine : z.cx.obj.e_machine.val = 62) (a : Demands) (room : called a < Std.Usize.max) :
    ∃ b, Demands.local_call a z = ok b ∧ b = {a with gnu_hidden_calls := b.gnu_hidden_calls} ∧ called b ≤ called a + 1 := by
  have stay : ∃ b, (ok a : Result Demands) = ok b ∧ b = {a with gnu_hidden_calls := b.gnu_hidden_calls} ∧ called b ≤ called a + 1 := ⟨a,rfl,rfl,by omega⟩
  obtain ⟨u,ru,_⟩ := symbol z.rela
  obtain ⟨g,rg,mem⟩ := listed z.cx (UScalar.cast .Usize u)
  have gidx : Site.gidx z = ok g := by
    simp only [Site.gidx,Site.si,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
  have target : Site.target z = ok ⟨z.cx.file,u⟩ := by
    simp only [Site.target,ru,bald_input_types.SymbolId.from_u32,bald_input_types.InputSymbolId.new,bind_ok,bind_tc_ok]
  unfold Demands.local_call
  split
  swap
  · exact stay
  rename_i on
  split
  swap
  · exact stay
  rw [show z.cx.obj.e_machine = 62#u16 from UScalar.eq_of_val_eq machine]
  suffices record : ∃ l, record_hidden_call a.gnu_hidden_calls z.cx.common (g,⟨z.cx.file,u⟩) = ok l ∧ (l.map fun v => v.val.length).getD 0 ≤ called a + 1 by
    obtain ⟨l,run,few⟩ := record
    exact ⟨{a with gnu_hidden_calls := l},(Straight.pass (x := true) rfl _).trans (by simp only [bind_ok,bind_tc_ok,ite_true,gidx,target,run]),rfl,few⟩
  have same : ∃ l, (ok a.gnu_hidden_calls : Result (Option (alloc.vec.Vec (Id × bald_input_types.InputSymbolId)))) = ok l ∧ (l.map fun v => v.val.length).getD 0 ≤ called a + 1 :=
    ⟨_,rfl,Nat.le_succ _⟩
  unfold record_hidden_call
  simp only [on,ite_true]
  cases g with
  | none => exact same
  | some g =>
    have at_ : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
    obtain ⟨x,rx⟩ : ∃ x, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) z.cx.common.resolution.globals
        (UScalar.cast .Usize g) = ok x := by
      obtain ⟨x,rx,_⟩ := Straight.result (alloc.vec.Vec.index_usize_spec z.cx.common.resolution.globals (UScalar.cast .Usize g) (by rw [at_]; exact listed_.named g (mem g rfl)))
      exact ⟨x,by simpa using rx⟩
    obtain ⟨vis,rv⟩ : ∃ v, bald_resolve_types.Global.impl.visibility x = ok v := ⟨_,rfl⟩
    simp only [bald_input_types.GlobalId.index,bind_ok,bind_tc_ok]
    obtain ⟨hidden,rh⟩ : ∃ h : Bool, (match (generalizing := false) vis with | 1#uscalar => ok true | 2#uscalar => ok true | _ => ok false : Result Bool) = ok h := by
      split <;> exact ⟨_,rfl⟩
    refine through rx ?_
    refine through rv ?_
    refine through rh ?_
    cases hidden
    · exact same
    simp only [ite_true]
    cases x.def <;> simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    case Section =>
      cases kept : a.gnu_hidden_calls with
      | none =>
        obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec (alloc.vec.Vec.new (Id × bald_input_types.InputSymbolId)) (g,⟨z.cx.file,u⟩) (by simp; scalar_tac))
        refine ⟨some w,by simp only [core.option.Option.get_or_insert_with,P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,Box.Insts.CoreDefaultDefault.default,
          alloc.vec.Vec.Insts.CoreDefaultDefault.default,uncurry,push,bind_ok,bind_tc_ok],?_⟩
        simp [called,is,kept]
      | some old =>
        have few : old.val.length < Std.Usize.max := by simpa [called,kept] using room
        obtain ⟨w,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec old (g,⟨z.cx.file,u⟩) few)
        refine ⟨some w,by simp only [core.option.Option.get_or_insert_with,uncurry,push,bind_ok,bind_tc_ok],?_⟩
        simp [called,is,kept]
    all_goals exact same

theorem Notes.after {uses : List (Id × ImportKind)} {new : List GotEntry} {a a' b : Demands} (same : a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls})
    (few : called a' ≤ called a + 1) (n : Notes uses new a' b) (kept : called b = called a') : Notes uses new a b where
  honest := n.honest
  uses := by have := n.uses; rw [same] at this; exact this
  got := by have := n.got; rw [same] at this; exact this
  grown := by have := n.grown; rw [same] at this; exact this
  words := by have := n.words; rw [same] at this; exact this
  consumed := by have := n.consumed; rw [same] at this; exact this
  calls := by rw [kept]; exact few

/-- The class of each type that an executable has. -/
theorem class_bits (c : Std.U8) (n : Nat) (is : c.val = Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) :
    (n ∈ addresses → c.val / 16 % 8 = sort n ∧ c &&& 12#u8 = 0#u8) ∧ (n ∈ 19 :: slots ++ offsets → c &&& 12#u8 ≠ 0#u8 ∧
      kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL) := by
  constructor
  · intro h
    have : ∀ n ∈ addresses, (Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) / 16 % 8 = sort n ∧ n ∈ plain := by decide
    exact ⟨by rw [is]; exact (this n h).1,(type_bits true c n is).1 (this n h).2⟩
  · intro h
    have all : ∀ n ∈ 19 :: slots ++ offsets, ¬(Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 12 = 0 ∧
        (Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) / 16 % 8 = 0 := by decide
    refine ⟨by rw [ne_eq,masked,is]; exact (all n h).1,fun e => ?_⟩
    obtain ⟨k,vk,_,_,mask⟩ := sort_byte c
    have : k = bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL := mask.symm.trans e
    rw [is,(all n h).2,this] at vk
    exact absurd vk (by simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL]; decide)

/-- The classes that need the symbol of a relocation. -/
theorem some_bits (x : X86) (cx : FileCx) (c : Std.U8) (some_ : ¬(c &&& 140#u8) = 0#u8) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves x cx c = ok true := by
  have full : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL = ok 8#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_FULL]; rw [Straight.shl _ _ (by decide)]; rfl
  have pie : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS = ok 4#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_PIE_ABS]; rw [Straight.shl _ _ (by decide)]; rfl
  have symbol : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL = ok 128#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_SYMBOL]; rw [Straight.shl _ _ (by decide)]; rfl
  simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves,full,pie,symbol,lift,bind_ok,bind_tc_ok,show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,
    show (12#u8 ||| 128#u8 : Std.U8) = 140#u8 from by decide,bne_iff_ne,ne_eq,some_,not_false_eq_true,ite_true]

/-- Every type of an executable needs its symbol. -/
theorem needs_symbol (x : X86) (cx : FileCx) (c : Std.U8) (n : Nat)
    (is : c.val = Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) (legal : n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.resolves x cx c = ok true := by
  have all : ∀ n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets, ¬(Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 140 = 0 := by decide
  exact some_bits x cx c (by rw [masked,is]; exact all n legal)

/-- A type without a slot whose symbol the loader binds takes the short path. -/
theorem need_site (x : X86) (z : Site) {s : Full} {g : Id} (at_ : Site_ z s) {text : X86Section}
    (weak : weak_without_plt z text = ok false) (bound : Site.interposable z = ok (some g)) (c : Std.U8) (low : c &&& 12#u8 = 0#u8) {a a' : Demands} (quiet : Noted c z a a')
    {id : bald_input_types.SectionRelocationId} (rid : bald_input_types.SectionRelocationId.from_usize_unchecked z.shndx z.index = ok id) :
    X86.site x c z text a = import_need x.options c s g text a' id := by
  obtain ⟨u,ru,si⟩ := at_.symbol
  have rtype : Site.rtype z = ok s.rtype := by rw [Site.rtype,← at_.row]; exact at_.type_
  have si_ : Site.si z = ok s.si := by
    simp only [Site.si,← at_.row,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,si]
  have gidx : Site.gidx z = ok s.gidx := by
    simp only [Site.gidx,si_,bind_ok,bind_tc_ok,← at_.file]
    exact at_.global
  have flags_ : Site.flags z = ok s.flags := by
    simp only [Site.flags,gidx,bind_ok,bind_tc_ok,← at_.file]
    exact at_.flags
  have built : bald_reloc_scan_x86_64.full_site z = ok s := by
    simp only [bald_reloc_scan_x86_64.full_site,rtype,si_,gidx,flags_,bind_ok,bind_tc_ok,← at_.file,← at_.row]
  unfold Noted at quiet
  unfold X86.site
  simp only [(kind_exact c).1,(kind_exact c).2,lift,quiet,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
    show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,low,ite_true,bound,rid,built]

/-- An address of a symbol of a library, on the path of the types without a slot. -/
theorem address_site (x : X86) (ifuncs : x.options.symbolic_ifuncs = none) (z : Site) {s : Full} {g : Id} {fn : Bool} (at_ : Site_ z s) (l : Library s g fn)
    (wide : s.cx.obj.elf32 = false) (bound : Site.interposable z = ok (some g))
    (c : Std.U8) (class_ : c.val / 16 % 8 = sort s.rtype.val) (low : c &&& 12#u8 = 0#u8) (type_ : s.rtype.val ∈ addresses)
    (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (text : X86Section) {a a' : Demands} (quiet : Noted c z a a')
    (same : a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls}) (few : called a' ≤ called a + 1) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    ∃ b, X86.site x c z text a = ok (.Ok 0#usize,b) ∧
      Notes ((if left s text.writable fn then [.AbsRef] else wants text.writable s.rtype.val).map (g,·)) [] a b := by
  obtain ⟨id,rid⟩ := site_id z.shndx z.index small.1 small.2
  obtain ⟨b,run,adds⟩ := library_need x.options ifuncs l wide c class_ type_ text id a' (by rw [same]; exact h) (by rw [same]; exact room) (by rw [same]; exact space)
  refine ⟨b,?_,?_⟩
  · have gidx : Site.gidx z = ok s.gidx := by
      obtain ⟨u,ru,si⟩ := at_.symbol
      simp only [Site.gidx,Site.si,← at_.row,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,si,← at_.file]
      exact at_.global
    have flags_ : Site.flags z = ok s.flags := by
      simp only [Site.flags,gidx,bind_ok,bind_tc_ok,← at_.file]
      exact at_.flags
    have weak := strong_name z text flags_ l.found
    exact (need_site x z at_ weak bound c low quiet rid).trans run
  · refine Notes.after same few ?_ ?_
    swap
    · split at adds
      · obtain ⟨sites,_,adds⟩ := adds
        rw [adds.rest]
        rfl
      · rw [adds.rest]
        rfl
    split at adds
    · rename_i yes
      obtain ⟨sites,is,adds⟩ := adds
      rw [ite_eq_left yes]
      have n := adds_notes adds (by simp)
      exact ⟨n.honest,n.uses,n.got,n.grown,by rw [adds.rest]; simp [is],n.consumed,n.calls⟩
    · rename_i no
      rw [ite_eq_right no]
      refine adds_notes adds ?_
      unfold wants
      repeat' split
      all_goals simp

/-- The scan notes what `Asked` says. -/
theorem asked_ready (x : X86) (own : x.options.initial_exec = none) (ifuncs : x.options.symbolic_ifuncs = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (constants : x.options.pie = true → absolute = false)
    (table : bald_reloc_scan_x86_64_classes.build_rclass x.options.pie false true false absolute = ok x.classes)
    (cx : FileCx) (program : Program cx) (machine : cx.obj.e_machine.val = 62) (none_ : cx.common.has_ifuncs = false) (copies : cx.common.no_copy_reloc = false) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (room : text.bytes.val.length + 32 ≤ Std.Usize.max) (i : Std.Usize) (r : bald_elf_abi.Rela) (lt : i.val < count rows)
    (inside : (row r).offset ≤ text.bytes.val.length) {uses new n}
    (strong : cx.common.pic = true → Strong cx (row r).symbol) (wide : x.options.pie = true → (row r).code ∉ narrow) (asked : Asked x.options.pie cx text rows i r uses new n) : Ready x cx shndx text rows i r uses new n := by
  obtain ⟨table_,built,looks⟩ := Scan.Classes.every_table x.options.pie false true absolute
  have : table_ = x.classes := by rw [built] at table; simpa using table
  subst this
  replace looks := looks (row r).code
  rw [same_table _ _ constants _ wide] at looks
  have legal : (row r).code ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets := by
    have a : ∀ n ∈ addresses, n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets := by decide
    have b : ∀ n ∈ slots ++ offsets, n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets := by decide
    have c : ∀ n ∈ plain, n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets := by decide
    cases asked with
    | own _ _ h =>
      rcases h with h | ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩
      · exact c _ h
      all_goals rw [h]; decide
    | own_call y _ _ h => obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h <;> rw [h] <;> decide
    | load _ _ _ h _ => exact b _ (List.mem_append_left _ (by revert h; generalize (row r).code = n; revert n; decide))
    | address _ _ h => exact a _ h
    | slot _ _ h => exact b _ h
    | call _ _ _ h => rw [h]; decide
  have odd : ∀ n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets, (Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) % 2 = 1 := by decide
  obtain ⟨c,cls,is⟩ := known x cx.obj r (by rw [looks]; exact odd _ legal)
  rw [looks] at is
  obtain ⟨low,high⟩ := type_bits true c _ is
  obtain ⟨fixed,through⟩ := class_bits c _ is
  have low_ : i.val < 2^32 := by omega
  have up : i.val + 1 ≤ Std.Usize.max := by obtain ⟨len,_,vl⟩ := len_exact rows; have : count rows ≤ Std.Usize.max := by rw [← vl]; scalar_tac
                                            omega
  have next (y) (h : ∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok (some y)) : i.val + 1 < count rows := by
    obtain ⟨j,_,_,vj⟩ := Straight.plusSize i 1#usize up
    replace vj : j.val = i.val + 1 := vj
    by_contra over
    have := (past rows j (by omega)).symm.trans (h j vj)
    simp at this
  let z : Site := ⟨cx,shndx,rows,i,r,true⟩
  have noted (a) (room : called a < Std.Usize.max) : ∃ a', Noted c z a a' ∧ a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls} ∧ called a' ≤ called a + 1 := by
    unfold Noted
    split
    · exact call_noted z ⟨program.known,program.named⟩ machine a room
    · exact ⟨a,rfl,rfl,by omega⟩
  have weak : weak_without_plt z text = ok false := by
    by_cases pic : cx.common.pic = true
    · obtain ⟨u,ru,vu⟩ := symbol r
      obtain ⟨g,rg,mem⟩ := listed cx (UScalar.cast .Usize u)
      obtain ⟨f,rf,_⟩ := flag_of cx program.known g mem (fun f => f &&& WEAK = 0#u8) (by decide) (fun k e => strong pic _ k (by
        rw [UScalar.cast_val_eq,← vu]; exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)) (e ▸ rg))
      refine strong_name z text (f := f) ?_ (by assumption)
      simp only [Site.flags,Site.gidx,Site.si,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
      exact rf
    · exact no_weak z text (by simpa using pic)
  refine ⟨⟨c,cls,.inr ⟨needs_symbol x cx c _ is legal,fun a honest r1 r2 r3 r4 => ?_⟩⟩,?_,?_⟩
  · obtain ⟨a',noted,same,few⟩ := noted a r4
    have still : Notes [] [] a a' := Notes.after same few (Notes.none (by rw [same]; exact honest)) rfl
    cases asked with
    | own home own' h =>
      refine ⟨a',?_,still⟩
      rcases h with h | h
      · exact ordinary x c z text a a' program home weak noted (low h)
      · refine tls_access x own c z text a a' program home weak noted (high ?_) ⟨small.1,low_⟩ own' inside room h
        rcases h with ⟨h,_⟩ | ⟨_,_,⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩⟩ <;> rw [h] <;> decide
    | own_call y home after h =>
      refine ⟨a',tls_call x c z text a a' program home weak noted (high ?_) ⟨small.1,low_⟩ up y after inside room h,still⟩
      obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h <;> rw [h] <;> decide
    | load home read at_ type_ use =>
      obtain ⟨f1,f2⟩ := through (by revert type_; generalize (row r).code = n; revert n; decide)
      have code_ := read.code
      obtain ⟨b,run,notes⟩ := got_site (m := x) (z := z) read (home_free program.known read home) own none_ keep (pic := x.options.pie)
        (by rw [show z.cx.shared = false from program.shared,Bool.or_false]) c f1 f2 at_ text (by rw [code_]; exact type_)
        (by rw [read.row,read.file]; exact use) ⟨small.1,low_⟩ a honest r1
      rw [code_] at notes
      exact ⟨b,run,notes⟩
    | address names imported type_ _ =>
      obtain ⟨s,at_,l,vt,vs,gi,cxs,_,_,_,bound⟩ := reads copies program.shared imported z rfl names
      obtain ⟨b,run,notes⟩ := address_site x ifuncs z at_ l (by rw [cxs]; exact program.wide) bound c (by rw [vt]; exact (fixed type_).1) (fixed type_).2
        (by rw [vt]; exact type_) ⟨small.1,low_⟩ text noted same few honest r2 r3
      refine ⟨b,run,?_⟩
      simp only [left,vt,cxs] at notes
      exact notes
    | slot names imported type_ read thread =>
      obtain ⟨s,at_,l,vt,vs,gi,cxs,_,fx,bound,_⟩ := reads copies program.shared imported z rfl names
      obtain ⟨f1,f2⟩ := through (by rw [List.cons_append]; exact List.mem_cons_of_mem _ type_)
      obtain ⟨b,run,asks⟩ := slot_site (m := x) at_ ⟨gi,bound,fx,by rw [vs,cxs]; exact read,own⟩ (.inl ⟨_,l⟩) c f1 f2 (.inl (by rw [vt]; exact type_))
        (fun no => by rw [cxs]; exact thread (by rw [vt] at no; exact no) _ vs) ⟨small.1,low_⟩ text a honest r2 r3 r1
      rw [vt] at asks
      exact ⟨b,run,asks_notes asks⟩
    | call y names imported type_ read after same =>
      obtain ⟨s,at_,l,vt,vs,gi,cxs,rs,fx,bound,_⟩ := reads copies program.shared imported z rfl names
      obtain ⟨f1,f2⟩ := through (by rw [type_]; decide)
      obtain ⟨b,run,asks⟩ := slot_pair (m := x) at_ ⟨gi,bound,fx,by rw [vs,cxs]; exact read,own⟩ l c f1 f2 (by rw [vt]; exact type_) (by rw [cxs]; exact program.wide)
        ⟨small.1,low_⟩ up y after text (by rw [rs]; exact inside) room (by rw [rs,cxs]; exact same) a honest r2 r3 r1
      exact ⟨b,run,asks_notes asks⟩
  · cases asked with
    | load => exact gotSlots_few _ _ _ _ _ _
    | _ => simp
  · cases asked with
    | own _ _ _ => exact .inl rfl
    | address _ _ _ _ => exact .inl rfl
    | load _ _ _ _ _ => exact .inl rfl
    | slot _ _ _ _ _ => exact .inl rfl
    | own_call y _ after _ => exact .inr ⟨rfl,next y after⟩
    | call y _ _ _ _ after _ => exact .inr ⟨rfl,next y after⟩

/-- The slots of `Asked` are of the kinds that the reference gives the types. A general-dynamic call is left out, since Bald rewrites it. -/
theorem slot_kinds (g : Id) : ∀ t ∈ slots ++ offsets, (SystemLink.X86.rule t).bind (·.value.slot) = slotKind (slotOf g t) := by
  intro t h
  unfold slotOf
  split
  · exact (same_slot g).1 t (by revert h; rename_i a; revert a; revert t; decide)
  · rename_i a
    exact (same_slot g).2 t (List.mem_append_left _ ((List.mem_append.mp h).resolve_left a))

/-- **A loaded section of an executable that links shared libraries.** The scan accepts it, and asks the loader for exactly the uses of symbols and the
GOT slots that `Asked` gives its relocations, in their order. -/
theorem program_section (x : X86) (own : x.options.initial_exec = none) (ifuncs : x.options.symbolic_ifuncs = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (constants : x.options.pie = true → absolute = false)
    (table : bald_reloc_scan_x86_64_classes.build_rclass x.options.pie false true false absolute = ok x.classes)
    (cx : FileCx) (program : Program cx) (machine : cx.obj.e_machine.val = 62) (none_ : cx.common.has_ifuncs = false) (copies : cx.common.no_copy_reloc = false) (once : cx.common.all_errors = false)
    (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (space : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (n : Nat → Std.Usize)
    (asked : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (∀ j, j + 1 = i.val → (n j).val = 0) →
      (row r).offset ≤ text.bytes.val.length ∧ (cx.common.pic = true → Strong cx (row r).symbol) ∧
        (x.options.pie = true → (row r).code ∉ narrow) ∧ Asked x.options.pie cx text rows i r (uses i.val) (new i.val) (n i.val))
    (quiet : ∀ i, (n i).val = 1 → uses (i + 1) = [] ∧ new (i + 1) = [] ∧ (n (i + 1)).val = 0)
    (out : Demands) (honest : Honest out) (more : Nat) (room : Room out (count rows + more)) :
    ∃ b, scan_relocations false (target (σ := σ)) x cx shndx rows true text out = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) more out b := by
  refine section_notes x cx ⟨program.known,program.named⟩ once shndx text rows head is loaded small uses new n (fun i r here before => ?_) quiet out honest more room
  have lt : i.val < count rows := by
    by_contra over
    have := (past rows i over).symm.trans here
    simp at this
  obtain ⟨inside,strong,wide,asked⟩ := asked i r here before
  exact asked_ready x own ifuncs keep absolute constants table cx program machine none_ copies shndx text rows small space i r lt inside strong wide asked

#print axioms slot_kinds
#print axioms asked_ready
#print axioms program_section
end Scan.Loop
