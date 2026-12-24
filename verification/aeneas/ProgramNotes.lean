import OwnLoads
import ImportWeak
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

/-- A shared library defines this global. `fn` says whether it is a function. -/
structure Imported (cx : FileCx) (g : Id) (fn : Bool) : Prop where
  flags : ∃ f : Std.U8, cx.global_flags.val[g.val]? = some f ∧ f &&& 1#u8 ≠ 0#u8 ∧ f &&& DYNAMIC ≠ 0#u8 ∧ f &&& WEAK = 0#u8 ∧ f &&& RELAXABLE = 0#u8 ∧ f &&& IFUNC = 0#u8
  definition : ∃ x, cx.common.resolution.globals.val[g.val]? = some x ∧ ∃ d t a b, x.def = .Dynamic d t a b ∧ (fn = true ↔ t = 2#u8 ∨ t = 10#u8)

/-- The loader binds this global: a library defines it, another module can, or it is a weak name without a definition. -/
def Shared (cx : FileCx) (g : Id) : Prop :=
  ∃ f : Std.U8, cx.global_flags.val[g.val]? = some f ∧ f &&& 1#u8 ≠ 0#u8 ∧ f &&& RELAXABLE = 0#u8 ∧ f &&& IFUNC = 0#u8

/-- A weak name without a definition. -/
def Missing (cx : FileCx) (g : Id) : Prop := ∃ f : Std.U8, cx.global_flags.val[g.val]? = some f ∧ f &&& 1#u8 ≠ 0#u8 ∧ f &&& RELAXABLE = 0#u8 ∧ f &&& IFUNC = 0#u8 ∧ f &&& WEAK ≠ 0#u8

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
theorem reads {cx : FileCx} (shared : cx.shared = false) {g : Id} {fn : Bool} (imported : Imported cx g fn)
    (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) :
    ∃ s : Full, Site_ z s ∧ Library s g fn ∧ s.rtype.val = (row z.rela).code ∧ s.si.val = (row z.rela).symbol ∧ s.gidx = some g ∧ s.cx = cx ∧ s.rela = z.rela ∧
      s.flags &&& RELAXABLE = 0#u8 ∧ Full.interposable s = ok (some g) ∧ Site.interposable z = ok (some g) := by
  obtain ⟨f,at_,bound,dynamic,strong,fixed,plain_⟩ := imported.flags
  obtain ⟨s,a,vt,vs,gi,cxs,rs,rfl,i,j⟩ := reads_flags z file names at_ bound plain_
  exact ⟨s,a,⟨by rw [cxs]; exact shared,dynamic,strong,fixed,by rw [cxs]; exact imported.definition⟩,vt,vs,gi,cxs,rs,fixed,i,j⟩

/-- The symbol is not a weak name without a definition. -/
def Strong (cx : FileCx) (n : Nat) : Prop := ∀ (si : Std.Usize) g, si.val = n → FileCx.global cx si = ok (some g) → ∀ f, cx.global_flags.val[g.val]? = some f → f &&& WEAK = 0#u8

/-- The types that a position-independent executable has no use for, since the loader cannot write an address there. -/
def narrow : List Nat := [10,11,12,14]

/-- What the scan reads about a relocation with a symbol that the loader binds. -/
theorem reads_bound {cx : FileCx} {g : Id} (bound : Shared cx g) (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) :
    ∃ s : Full, Site_ z s ∧ s.rtype.val = (row z.rela).code ∧ s.si.val = (row z.rela).symbol ∧ s.gidx = some g ∧ s.cx = cx ∧ s.rela = z.rela ∧
      s.flags &&& RELAXABLE = 0#u8 ∧ Full.interposable s = ok (some g) ∧ Site.interposable z = ok (some g) := by
  obtain ⟨f,at_,bound,fixed,plain_⟩ := bound
  obtain ⟨s,a,vt,vs,gi,cxs,rs,flags_,i,j⟩ := reads_flags z file names at_ bound plain_
  exact ⟨s,a,vt,vs,gi,cxs,rs,by rw [flags_]; exact fixed,i,j⟩

theorem reads_missing {cx : FileCx} {g : Id} (bound : Missing cx g) (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) :
    ∃ s : Full, Site_ z s ∧ s.rtype.val = (row z.rela).code ∧ s.cx = cx ∧ s.flags &&& WEAK ≠ 0#u8 ∧ Site.interposable z = ok (some g) := by
  obtain ⟨f,at_,bound,_,plain_,weak⟩ := bound
  obtain ⟨s,a,vt,_,_,cxs,_,flags_,_,j⟩ := reads_flags z file names at_ bound plain_
  exact ⟨s,a,vt,cxs,by rw [flags_]; exact weak,j⟩

/-- `-z nocopyreloc` bars a copy of the library's data in GNU mode. -/
def bars (cx : FileCx) (fn : Bool) : Bool := !cx.common.lld && cx.common.no_copy_reloc && !fn

/-- A distance of type `t` to a library's symbol becomes a relocation of the code (`rewrites`), or waits for the loader for that reason or since GNU mode
leaves it in writable data (`waits_`). -/
def rewrites (cx : FileCx) (fn : Bool) (t : Nat) : Bool := cx.common.pic && bars cx fn && t == 2
def waits_ (cx : FileCx) (writes fn : Bool) (t : Nat) : Bool := rewrites cx fn t || !cx.common.lld && writes && !fn && (t == 2 || t == 24)

/-- The uses of a library's symbol by a field of type `t` with its address. -/
def addressUses (cx : FileCx) (writes fn : Bool) (t : Nat) : List ImportKind :=
  if waits_ cx writes fn t then waiting (rewrites cx fn t) else asks (bars cx fn) writes t

/-- What a distance in a position-independent executable may name: no weak name without a definition, unless it is in data and the loader can bind the name. -/
def Reachable (cx : FileCx) (text : X86Section) (r : bald_elf_abi.Rela) : Prop :=
  Strong cx (row r).symbol ∨ text.executable = false ∧ ∃ g, Names cx r g ∧ Missing cx g

theorem reads_far {cx : FileCx} (program : cx.shared = false) {g : Id} (bound : Missing cx g) (z : Site) (file : z.cx = cx) (names : Names cx z.rela g) {text : X86Section}
    (pic : cx.common.pic = true) (gnu : cx.common.lld = false) (data : text.executable = false)
    (type_ : (row z.rela).code = 24 ∨ (row z.rela).code = 2 ∧ text.writable = true ∧ cx.common.no_copy_reloc = false) :
    ∃ s : Full, Site_ z s ∧ s.rtype.val = (row z.rela).code ∧ s.cx = cx ∧ Far s text ∧ Site.interposable z = ok (some g) := by
  obtain ⟨f,at_,bound,fixed,plain_,weak⟩ := bound
  obtain ⟨s,a,vt,_,_,cxs,_,flags_,_,j⟩ := reads_flags z file names at_ bound plain_
  exact ⟨s,a,vt,cxs,⟨by rw [cxs]; exact program,by rw [cxs]; exact pic,by rw [cxs]; exact gnu,data,by rw [flags_]; exact weak,by rw [flags_]; exact fixed,
    by rw [vt,cxs]; exact type_⟩,j⟩

/-- The uses and slots of a relocation of an executable, whether it consumes the next one, and whether its field waits for the loader. That is so for every
64-bit word too, which is not repeated here. -/
inductive Asked (pie : Bool) (cx : FileCx) (text : X86Section) (rows : Relocations) (i : Std.Usize) (r : bald_elf_abi.Rela) : List (Id × ImportKind) → List GotEntry → Std.Usize → Bool → Prop
  /-- The linker settles a field with the address of a symbol of its own, and rewrites an access to a thread-local one. -/
  | own : Home cx (row r).symbol → (∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n) →
      (row r).code ∈ plain ∨ Single (nats text.bytes) (row r) → Asked pie cx text rows i r [] [] 0#usize false
  | own_call (y) : Home cx (row r).symbol → (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok (some y)) →
      Call (nats text.bytes) cx.obj (row r) (row y) → Asked pie cx text rows i r [] [] 1#usize false
  /-- A reference through the GOT to a symbol of the image. `f` is what its instruction allows the linker to do. -/
  | load {s t x f} : Home cx (row r).symbol → Read cx r s t → s.cx.obj.symbols.val[s.si.val]? = some x → (row r).code ∈ kept ++ relaxed →
      bald_x86_got_relax.classify_gotpcrel_for s.rtype text.bytes r.r_offset r.r_addend text.executable cx.common.lld = ok f →
        Asked pie cx text rows i r [] (gotSlots pie s x f t (row r).code) 0#usize false
  /-- An address of a library's symbol. -/
  | address {g fn} : Names cx r g → Imported cx g fn → (row r).code ∈ addresses → (row r).symbol < cx.obj.symbols.val.length →
      Asked pie cx text rows i r ((addressUses cx text.writable fn (row r).code).map (g,·)) [] 0#usize (waits_ cx text.writable fn (row r).code)
  /-- A call of a function that the loader binds. -/
  | plt {g} : Names cx r g → Shared cx g → (row r).code ∈ [4,31] → Asked pie cx text rows i r [(g,.PltCall)] [] 0#usize false
  /-- The address of a weak name without a definition, which is zero. -/
  | missing {g} : Names cx r g → Missing cx g → (row r).code ∈ addresses → (row r).code ∉ [4,31] →
      cx.common.pic = false ∨ cx.common.lld = false ∧ text.executable = true ∧ (row r).code = 1 →
        Asked pie cx text rows i r ((if !cx.common.lld && text.executable then [.WeakCodeZero] else []).map (g,·)) [] 0#usize false
  /-- A word that the loader fills: in writable data, or in GNU mode also for a weak name without a definition. -/
  | word {g} : Names cx r g → Shared cx g → (row r).code = 1 → cx.common.pic = true → cx.common.lld = true ∨ text.executable = false →
      text.writable = true ∨ cx.common.lld = false ∧ Missing cx g → Asked pie cx text rows i r [(g,.AbsRef)] [] 0#usize false
  /-- A distance from data to such a name, which GNU mode leaves to the loader. -/
  | far {g} : Names cx r g → Missing cx g → cx.common.pic = true → cx.common.lld = false → text.executable = false →
      (row r).code = 24 ∨ (row r).code = 2 ∧ text.writable = true ∧ cx.common.no_copy_reloc = false → Asked pie cx text rows i r [(g,.AbsRef)] [] 0#usize true
  /-- A use through the GOT. -/
  | slot {g} : Names cx r g → Shared cx g → (row r).code ∈ slots ++ offsets → (row r).symbol < cx.obj.symbols.val.length →
      ((row r).code ∉ slots → ∀ n : Std.Usize, n.val = (row r).symbol → Local cx.obj n) →
        Asked pie cx text rows i r [(g,slotUse (row r).code)] [slotOf g (row r).code] 0#usize false
  /-- A general-dynamic access to a library's variable, with its call. -/
  | call {g} (y) : Names cx r g → Shared cx g → (row r).code = 19 → (row r).symbol < cx.obj.symbols.val.length →
      (∀ j : Std.Usize, j.val = i.val + 1 → Relocations.get rows j = ok (some y)) →
        Call (nats text.bytes) cx.obj (row r) (row y) → Asked pie cx text rows i r [(g,.Tls)] [.TpOff (.Global g)] 1#usize false

theorem asks_notes {g : Id} {t : Nat} {new : List GotEntry} {a b : Demands} (h : Asks g t new a b) : Notes [(g,slotUse t)] new [] a b where
  honest := h.honest
  uses := by simpa using h.uses
  got := h.got
  grown := by have := h.grown; omega
  words := by rw [h.rest]; simp
  consumed := by rw [h.rest]
  named := by rw [h.rest]; exact Nat.le_succ _
  calls := by rw [h.rest]; exact Nat.le_succ _
  ifuncs := by constructor <;> rw [h.rest]

theorem adds_notes {g : Id} {ks : List ImportKind} {a b : Demands} (h : Adds g ks a b) (few : ks.length ≤ 2) : Notes (ks.map (g,·)) [] [] a b where
  honest := h.honest
  uses x := by
    rw [h.listed]
    simp only [List.mem_map]
    refine or_congr_right ⟨fun ⟨p,q⟩ => ⟨x.2,q,by rw [← p]⟩,?_⟩
    rintro ⟨k,q,rfl⟩
    exact ⟨rfl,q⟩
  got := by rw [h.rest]; simp
  grown := by have := h.grown; omega
  words := by rw [h.rest]; simp
  consumed := by rw [h.rest]
  named := by rw [h.rest]; exact Nat.le_succ _
  calls := by rw [h.rest]; exact Nat.le_succ _
  ifuncs := by constructor <;> rw [h.rest]

/-- The types of a distance from the code or the GOT, which such an executable checks if it has absolute symbols. -/
def moved : List Nat := [2,4,13,15,24,25,31]

/-- Without absolute symbols the table of a position-independent executable differs in the narrow types only. -/
theorem same_table (pie absolute : Bool) (n : Nat) (constants : pie = true → absolute = false ∨ n ∉ moved) (wide : pie = true → n ∉ narrow) :
    Scan.Classes.specOf pie false absolute n = Scan.Classes.spec n := by
  have small : n ∉ narrow → Scan.Classes.specOf pie false absolute n = Scan.Classes.spec n := by
    intro h
    simp only [narrow,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    cases pie <;> cases absolute <;> simp_all [Scan.Classes.specOf,moved]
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

theorem Notes.after {uses : List (Id × ImportKind)} {new : List GotEntry} {left : List bald_input_types.SectionRelocationId} {a a' b : Demands} (same : a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls})
    (few : called a' ≤ called a + 1) (n : Notes uses new left a' b) (kept : called b = called a') : Notes uses new left a b where
  honest := n.honest
  uses := by have := n.uses; rw [same] at this; exact this
  got := by have := n.got; rw [same] at this; exact this
  grown := by have := n.grown; rw [same] at this; exact this
  words := by have := n.words; rw [same] at this; exact this
  consumed := by have := n.consumed; rw [same] at this; exact this
  named := by have := n.named; rw [same] at this; exact this
  calls := by rw [kept]; exact few
  ifuncs := by have := n.ifuncs; rw [same] at this; exact this

/-- The class of a 64-bit word has a bit of its own. -/
theorem word_is (c : Std.U8) (n : Nat) (h : c.val &&& 2 = 0 ↔ n ≠ 1) (x : X86) :
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute x c = ok (decide (n = 1)) := by
  have abs64 : bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64 = ok 2#u8 := by
    simp only [bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RC_ABS64]; rw [Straight.shl _ _ (by decide)]; rfl
  have bit : c &&& 2#u8 = 0#u8 ↔ n ≠ 1 := by rw [masked]; exact h
  simp only [X86.Insts.Bald_reloc_scan_loopRelocScanU8.absolute,abs64,lift,bind_ok,bind_tc_ok]
  by_cases one : n = 1
  · have : ¬(c &&& 2#u8) = 0#u8 := fun z => bit.mp z one
    simp [one,this]
  · simp [one,bit.mpr one]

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

/-- What an address of a library's symbol adds, after a call may have been noted. -/
theorem address_notes {s : Full} {g : Id} {fn w : Bool} {a a' b : Demands} {site : bald_input_types.SectionRelocationId}
    (same : a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls}) (few : called a' ≤ called a + 1)
    (adds : if textual s fn || left s w fn then ∃ sites, sites.val = a'.absolute.val ++ [site] ∧
        Adds g (waiting (textual s fn)) {a' with has_pc_relative_imports := true, absolute := sites} b
      else Adds g (asks (barred s fn) w s.rtype.val) a' b) :
    Notes ((addressUses s.cx w fn s.rtype.val).map (g,·)) [] (if waits_ s.cx w fn s.rtype.val then [site] else []) a b := by
  change if waits_ s.cx w fn s.rtype.val then _ else _ at adds
  unfold addressUses
  refine Notes.after same few ?_ ?_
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
    rw [ite_eq_left yes,ite_eq_left yes]
    have n := adds_notes adds (by unfold waiting; split <;> simp)
    exact ⟨n.honest,n.uses,n.got,n.grown,by rw [adds.rest]; simp [is],n.consumed,n.named,n.calls,n.ifuncs⟩
  · rename_i no
    rw [ite_eq_right no,ite_eq_right no]
    refine adds_notes adds ?_
    unfold asks wants
    repeat' split
    all_goals simp

theorem far_notes {g : Id} {a a' b : Demands} {site : bald_input_types.SectionRelocationId} {sites : alloc.vec.Vec bald_input_types.SectionRelocationId}
    (same : a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls}) (few : called a' ≤ called a + 1) (is : sites.val = a'.absolute.val ++ [site])
    (adds : Adds g [.AbsRef] {a' with has_pc_relative_imports := true, absolute := sites} b) : Notes [(g,.AbsRef)] [] [site] a b := by
  refine Notes.after same few ?_ (by rw [adds.rest]; rfl)
  have n := adds_notes adds (by simp)
  exact ⟨n.honest,n.uses,n.got,n.grown,by rw [adds.rest]; simp [is],n.consumed,n.named,n.calls,n.ifuncs⟩

/-- An address of a symbol of a library, on the path of the types without a slot. -/
theorem address_site (x : X86) (ifuncs : x.options.symbolic_ifuncs = none) (z : Site) {s : Full} {g : Id} {fn : Bool} (at_ : Site_ z s) (l : Library s g fn)
    (wide : s.cx.obj.elf32 = false) (bound : Site.interposable z = ok (some g))
    (c : Std.U8) (class_ : c.val / 16 % 8 = sort s.rtype.val) (low : c &&& 12#u8 = 0#u8) (type_ : s.rtype.val ∈ addresses)
    (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (text : X86Section) {a a' : Demands} (quiet : Noted c z a a')
    (same : a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls}) (few : called a' ≤ called a + 1) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space : a.absolute.val.length < Std.Usize.max) :
    ∃ b, X86.site x c z text a = ok (.Ok 0#usize,b) ∧
      Notes ((addressUses s.cx text.writable fn s.rtype.val).map (g,·)) [] (if waits_ s.cx text.writable fn s.rtype.val then [ident z.shndx.val z.index.val] else []) a b := by
  have rid := named_ z.shndx z.index small.1 small.2
  obtain ⟨b,run,adds⟩ := library_need x.options ifuncs l wide c class_ type_ text _ a' (by rw [same]; exact h) (by rw [same]; exact room) (by rw [same]; exact space)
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
  · exact address_notes same few adds

/-- The symbol is not an absolute one, whose distance from the code changes with the place of the image. -/
def Moving (cx : FileCx) (r : bald_elf_abi.Rela) : Prop := ∀ s : Full, Reads s → s.cx = cx → s.rela = r → match s.gidx with
  | some _ => s.flags &&& 14#u8 ≠ 2#u8
  | none => ∀ x, s.cx.obj.symbols.val[s.si.val]? = some x → x.st_shndx.val ≠ 0xfff1

theorem stays_inside (x : X86) (s : Full) (soft : s.flags &&& WEAK = 0#u8 ∨ s.rtype.val ∈ [4,31] ∨ s.flags &&& 1#u8 ≠ 0#u8) (moving : match s.gidx with
    | some _ => s.flags &&& 14#u8 ≠ 2#u8
    | none => ∀ x, s.cx.obj.symbols.val[s.si.val]? = some x → x.st_shndx.val ≠ 0xfff1) : X86.leaves_image x s = ok false := by
  have weak (strong : s.flags &&& WEAK = 0#u8 ∨ s.flags &&& 1#u8 ≠ 0#u8) : local_zero_weak s.flags = ok false := by
    have : s.flags &&& 33#u8 ≠ 32#u8 := by
      have all : ∀ b : BitVec 8, b &&& 32#8 = 0#8 ∨ ¬b &&& 1#8 = 0#8 → b &&& 33#8 ≠ 32#8 := by decide +kernel
      intro h
      exact all s.flags.bv (strong.imp (UScalar.eq_equiv_bv_eq _ _).mp fun p q => p ((UScalar.eq_equiv_bv_eq _ _).mpr q)) ((UScalar.eq_equiv_bv_eq _ _).mp h)
    simp only [local_zero_weak,GF_UNDEFINED_WEAK,GF_INTERPOSABLE,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
      show (1#u8 <<< 0#i32 : Result Std.U8) = ok 1#u8 by rw [Straight.shl _ _ (by decide)]; rfl,show (32#u8 ||| 1#u8 : Std.U8) = 33#u8 from by decide,lift,bind_ok,bind_tc_ok,this,decide_false]
  unfold X86.leaves_image
  split
  swap
  · rfl
  obtain ⟨b,rb⟩ : ∃ b : Bool, (match s.rtype with
      | 2#uscalar => ok true | 4#uscalar => ok true | 24#uscalar => ok true | 13#uscalar => ok true | 15#uscalar => ok true | 25#uscalar => ok true
      | 31#uscalar => ok true | _ => ok false : Result Bool) = ok b := by split <;> exact ⟨_,rfl⟩
  refine (Straight.pass rb _).trans ?_
  cases b
  · rfl
  simp only [ite_true]
  cases gi : s.gidx with
  | some g =>
    simp only [gi] at moving
    have absolute : absolute_global s.flags = ok false := by
      simp only [absolute_global,GF_RELAXABLE,GF_BASE_REL,GF_DYNAMIC,show (1#u8 <<< 1#i32 : Result Std.U8) = ok 2#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
        show (1#u8 <<< 2#i32 : Result Std.U8) = ok 4#u8 by rw [Straight.shl _ _ (by decide)]; rfl,show (1#u8 <<< 3#i32 : Result Std.U8) = ok 8#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
        show (2#u8 ||| 4#u8 : Std.U8) = 6#u8 from by decide,show (6#u8 ||| 8#u8 : Std.U8) = 14#u8 from by decide,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,moving,decide_false]
    obtain ⟨w,rw_⟩ : ∃ w, local_zero_weak s.flags = ok w := by
      simp only [local_zero_weak,GF_UNDEFINED_WEAK,GF_INTERPOSABLE,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,
        show (1#u8 <<< 0#i32 : Result Std.U8) = ok 1#u8 by rw [Straight.shl _ _ (by decide)]; rfl,lift,bind_ok,bind_tc_ok]
      exact ⟨_,rfl⟩
    rcases soft with strong | call | strong
    rotate_left 2
    · simp only [weak (.inr strong),absolute,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · simp only [weak (.inl strong),absolute,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · simp only [rw_,absolute,bind_ok,bind_tc_ok]
      cases w
      · rfl
      simp only [List.mem_cons,List.not_mem_nil,or_false] at call
      rcases call with h | h
      · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq h]; exact (ite_eq_left rfl).trans ((Straight.pass (x := true) rfl _).trans rfl)
      · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq h]; exact (ite_eq_left rfl).trans ((Straight.pass (x := true) rfl _).trans rfl)
  | none =>
    simp only [gi] at moving
    have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Sym) s.cx.obj.symbols s.si = ok s.cx.obj.symbols.val[s.si.val]? := rfl
    simp only [get,bind_ok,bind_tc_ok]
    cases row_ : s.cx.obj.symbols.val[s.si.val]? with
    | none => rfl
    | some y =>
      have := moving y row_
      have other : ¬y.st_shndx = bald_elf_abi.SHN_ABS := by
        simp only [bald_elf_abi.SHN_ABS]
        exact fun h => this (by rw [h]; rfl)
      simp only [core.option.Option.is_some_and,X86.leaves_image.closure.Insts.CoreOpsFunctionFnOnceTupleShared3SymBool.call_once,bald_elf_abi.Sym.is_abs,other,decide_false]

/-- The full path of such a distance: the use of the symbol if the loader binds it, and no slot. -/
theorem moved_full (x : X86) (ifuncs : x.options.symbolic_ifuncs = none) (s : Full) (program : s.cx.shared = false) (text : X86Section)
    (soft : s.flags &&& WEAK = 0#u8 ∨ s.rtype.val ∈ [4,31] ∨ s.flags &&& 1#u8 ≠ 0#u8 ∧ text.executable = false) (stays : X86.leaves_image x s = ok false)
    (type_ : s.rtype.val ∈ moved) (a : Demands) (id : bald_input_types.SectionRelocationId) :
    (Full.interposable s = ok none → X86.full x s text a id = ok (.Ok 0#usize,a)) ∧
      ∀ g n b, Full.interposable s = ok (some g) → full_need s g text a id = ok (.Ok n,b) → X86.full x s text a id = ok (.Ok 0#usize,b) := by
  have no (n : Std.U32) (h : n.val ∉ moved) : s.rtype ≠ n := fun e => h (e ▸ type_)
  have shared : Full.shared s = ok false := by rw [← program]; rfl
  have reject : X86.reject_pie_absolute x s = ok (.Ok false) := by
    unfold X86.reject_pie_absolute
    split
    · split
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · rename_i h; exact absurd h (no _ (by decide))
      · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
    · rfl
  have weak : Full.settled_weak s text.executable = ok false := by
    unfold Full.settled_weak
    simp only [shared,bind_ok,bind_tc_ok,GF_UNDEFINED_WEAK,show (1#u8 <<< 5#i32 : Result Std.U8) = ok 32#u8 by rw [Straight.shl _ _ (by decide)]; rfl,lift]
    rcases soft with strong | call | ⟨_,data⟩
    rotate_left 2
    · simp only [data,Bool.false_eq_true,ite_false,ite_self]
    · simp only [show s.flags &&& 32#u8 = 0#u8 from strong,bne_self_eq_false,Bool.false_eq_true,ite_false,ite_self]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at call
      rcases call with h | h
      · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq h]
        repeat' split
        all_goals first | rfl | (rename_i h; exact absurd (congrArg (·.val) h) (by decide))
      · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq h]
        repeat' split
        all_goals first | rfl | (rename_i h; exact absurd (congrArg (·.val) h) (by decide))
  have plt (g) : FileCx.x86_pc64_uses_plt s.cx x.options g = ok false := by
    simp only [FileCx.x86_pc64_uses_plt,ifuncs,core.option.Option.is_some_and,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
  have none_ (b : Demands) : X86.record_got_need x s text b = ok (.Ok 0#usize,b) := by
    unfold X86.record_got_need
    simp only [moved,List.mem_cons,List.not_mem_nil,or_false] at type_
    rcases type_ with h | h | h | h | h | h | h
    · rw [show s.rtype = 2#u32 from UScalar.eq_of_val_eq h]; rfl
    · rw [show s.rtype = 4#u32 from UScalar.eq_of_val_eq h]; rfl
    · rw [show s.rtype = 13#u32 from UScalar.eq_of_val_eq h]; rfl
    · rw [show s.rtype = 15#u32 from UScalar.eq_of_val_eq h]; rfl
    · rw [show s.rtype = 24#u32 from UScalar.eq_of_val_eq h]; rfl
    · rw [show s.rtype = 25#u32 from UScalar.eq_of_val_eq h]; rfl
    · rw [show s.rtype = 31#u32 from UScalar.eq_of_val_eq h]; rfl
  constructor
  · intro free
    unfold X86.full
    simp only [shared,reject,stays,weak,free,plt,none_,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    repeat' split
    all_goals rfl
  · intro g n b bound need
    unfold X86.full
    simp only [shared,reject,stays,weak,bound,need,plt,none_,uncurry,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,ite_true]
    repeat' split
    all_goals rfl

/-- A type with a full class takes the full path, except for a call that an executable rewrites. -/
theorem full_path (x : X86) {z : Site} {s : Full} (at_ : Site_ z s) (text : X86Section) (weak : weak_without_plt z text = ok false) (c : Std.U8) (high : c &&& 12#u8 ≠ 0#u8)
    {a a' : Demands} (quiet : Noted c z a a') (away : s.rtype.val ∉ [19,20]) (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) :
    X86.site x c z text a = X86.full x s text a' (ident z.shndx.val z.index.val) := by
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
  have rewrites : X86.rewrites_call x z = ok false := by
    have n1 : s.rtype ≠ 19#u32 := fun e => away (by rw [e]; decide)
    have n2 : s.rtype ≠ 20#u32 := fun e => away (by rw [e]; decide)
    unfold X86.rewrites_call
    simp only [Site.shared,rtype,bind_ok,bind_tc_ok]
    split
    · simp only [n1,bald_elf_types.R_X86_64_TLSGD,ite_false]
    · split
      · rename_i h; exact absurd h n1
      · rename_i h; exact absurd h n2
      · rfl
  have rid := named_ z.shndx z.index small.1 small.2
  unfold Noted at quiet
  unfold X86.site
  simp only [(kind_exact c).1,(kind_exact c).2,lift,quiet,weak,shift.1,shift.2,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,
    show (8#u8 ||| 4#u8 : Std.U8) = 12#u8 from by decide,high,rid,rewrites,built]

/-- The scan reads one thing for each relocation. -/
theorem _root_.Scan.Slots.Site_.unique {z : Site} {s s' : Full} (a : Site_ z s) (b : Site_ z s') : s = s' := by
  obtain ⟨u,ru,su⟩ := a.symbol
  obtain ⟨v,rv,sv⟩ := b.symbol
  have ha := a.type_; have hb := b.type_
  rw [a.row] at ha ru; rw [b.row] at hb rv
  have e1 : s.rtype = s'.rtype := by have := ha.symm.trans hb; simpa using this
  have e0 : u = v := by have := ru.symm.trans rv; simpa using this
  have e2 : s.si = s'.si := by rw [← su,← sv,e0]
  have e3 : s.gidx = s'.gidx := by
    have ha := a.global; have hb := b.global
    rw [a.file,e2] at ha; rw [b.file] at hb
    have := ha.symm.trans hb; simpa using this
  have e4 : s.flags = s'.flags := by
    have ha := a.flags; have hb := b.flags
    rw [a.file,e3] at ha; rw [b.file] at hb
    have := ha.symm.trans hb; simpa using this
  have e5 : s.cx = s'.cx := a.file.trans b.file.symm
  have e6 : s.rela = s'.rela := a.row.trans b.row.symm
  cases s; cases s'
  simp only at e1 e2 e3 e4 e5 e6
  subst e1 e2 e3 e4 e5 e6
  rfl

/-- The flags that the scan reads for a global are those in the table. -/
theorem flags_at {z : Site} {s : Full} (at_ : Site_ z s) {g : Id} (gi : s.gidx = some g) : ∃ f, s.cx.global_flags.val[g.val]? = some f ∧ s.flags = f := by
  have h := at_.flags
  rw [gi] at h
  have same : (UScalar.cast .Usize g : Std.Usize).val = g.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have := g.hBounds; have : g.val < 2^32 := this; scalar_tac)
  simp only [core.option.Option.map_or,scan_tls_call.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,bald_input_types.GlobalId.index,
    Slice.index_usize,same,bind_ok,bind_tc_ok] at h
  cases e : s.cx.global_flags.val[g.val]? with
  | none => simp [e] at h
  | some f => exact ⟨f,rfl,by simpa [e] using h.symm⟩

/-- The scan notes what `Asked` says. -/
theorem asked_ready (x : X86) (own : x.options.initial_exec = none) (ifuncs : x.options.symbolic_ifuncs = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass x.options.pie false true false absolute = ok x.classes)
    (cx : FileCx) (program : Program cx) (machine : cx.obj.e_machine.val = 62) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (room : text.bytes.val.length + 32 ≤ Std.Usize.max) (i : Std.Usize) (r : bald_elf_abi.Rela) (lt : i.val < count rows)
    (inside : (row r).offset ≤ text.bytes.val.length) {uses new n late}
    (strong : cx.common.pic = true → (row r).code ∈ distances → Reachable cx text r) (wide : x.options.pie = true → (row r).code ∉ narrow)
    (constants : x.options.pie = true → absolute = false ∨ (row r).code ∉ moved) (asked : Asked x.options.pie cx text rows i r uses new n late) : Ready x cx shndx text rows i r uses new n late := by
  obtain ⟨table_,built,looks⟩ := Scan.Classes.every_table x.options.pie false true absolute
  have : table_ = x.classes := by rw [built] at table; simpa using table
  subst this
  replace looks := looks (row r).code
  rw [same_table _ _ _ constants wide] at looks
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
    | plt _ _ h => exact a _ (by revert h; generalize (row r).code = n; revert n; decide)
    | missing _ _ h => exact a _ h
    | word _ _ h => rw [h]; decide
    | far _ _ _ _ _ h => rcases h with h | ⟨h,_⟩ <;> rw [h] <;> decide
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
    swap
    · exact no_weak z text (by simpa using pic)
    by_cases far : (row r).code ∈ distances
    swap
    · exact near_weak z text far
    rcases strong pic far with strong | ⟨data,_⟩
    swap
    · exact data_weak z text data
    · obtain ⟨u,ru,vu⟩ := symbol r
      obtain ⟨g,rg,mem⟩ := listed cx (UScalar.cast .Usize u)
      obtain ⟨f,rf,_⟩ := flag_of cx program.known g mem (fun f => f &&& WEAK = 0#u8) (by decide) (fun k e => strong _ k (by
        rw [UScalar.cast_val_eq,← vu]; exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)) (e ▸ rg))
      refine strong_name z text (f := f) ?_ (by assumption)
      simp only [Site.flags,Site.gidx,Site.si,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
      exact rf
  refine ⟨⟨c,cls,word_is c _ (by
    have all : ∀ n ∈ plain ++ 19 :: 20 :: accesses ++ slots ++ offsets, ((Scan.Classes.spec n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 2 = 0 ↔ n ≠ 1) := by decide
    rw [is]; exact all _ legal) x,needs_symbol x cx c _ is legal,fun a honest r1 r2 r3 r4 r5 => ?_⟩,?_,?_,?_⟩
  · obtain ⟨a',noted,same,few⟩ := noted a r4
    have still : Notes [] [] [] a a' := Notes.after same few (Notes.none (by rw [same]; exact honest)) rfl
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
      obtain ⟨b,run,notes⟩ := got_site (m := x) (z := z) read (home_free program.known read home) own keep (pic := x.options.pie)
        (by rw [show z.cx.shared = false from program.shared,Bool.or_false]) c f1 f2 at_ text (by rw [code_]; exact type_)
        (by rw [read.row,read.file]; exact use) ⟨small.1,low_⟩ a honest r1
      rw [code_] at notes
      exact ⟨b,run,notes⟩
    | address names imported type_ _ =>
      obtain ⟨s,at_,l,vt,vs,gi,cxs,_,_,_,bound⟩ := reads program.shared imported z rfl names
      obtain ⟨b,run,notes⟩ := address_site x ifuncs z at_ l (by rw [cxs]; exact program.wide) bound c (by rw [vt]; exact (fixed type_).1) (fixed type_).2
        (by rw [vt]; exact type_) ⟨small.1,low_⟩ text noted same few honest r2 r3
      refine ⟨b,run,?_⟩
      rw [vt,cxs] at notes
      exact notes
    | plt names bound type_ =>
      obtain ⟨s,at_,vt,_,_,cxs,_,fx,_,j⟩ := reads_bound bound z rfl names
      obtain ⟨k1,k2⟩ := fixed (by revert type_; generalize (row r).code = n; revert n; decide)
      have k1 : c.val / 16 % 8 = 3 := by
        have : ∀ n ∈ [4,31], sort n = 3 := by decide
        rw [k1]; exact this _ type_
      obtain ⟨id,rid⟩ := site_id shndx i small.1 low_
      obtain ⟨b,run,adds⟩ := plt_need (g := _) x.options fx c k1 text id a' (by rw [same]; exact honest) (by rw [same]; exact Nat.lt_of_succ_lt r2)
      refine ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,Notes.after same few (adds_notes adds (by simp)) ?_⟩
      rw [adds.rest]; rfl
    | missing names bound type_ other zero =>
      obtain ⟨s,at_,vt,cxs,w,j⟩ := reads_missing bound z rfl names
      obtain ⟨k1,k2⟩ := fixed type_
      obtain ⟨id,rid⟩ := site_id shndx i small.1 low_
      obtain ⟨l,b,run,more,adds⟩ := zero_need (g := _) x.options (by rw [cxs]; exact program.shared) w text (by unfold ZeroHere; rw [cxs,vt]; exact zero) c (by rw [vt]; exact k1)
        (by rw [vt]; exact type_) (by rw [vt]; exact other) id a' (by rw [same]; exact honest) (by rw [same]; exact Nat.lt_of_succ_lt r2) (by rw [same]; exact r5)
      rw [cxs] at adds
      refine ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,Notes.after same few ?_ ?_⟩
      · have n := adds_notes adds (by split <;> simp)
        exact ⟨n.honest,n.uses,n.got,n.grown,n.words,n.consumed,by rw [adds.rest]; exact more,n.calls,n.ifuncs⟩
      · rw [adds.rest]; rfl
    | word names bound type_ pic data waits =>
      obtain ⟨s,at_,vt,_,gi,cxs,_,fx,_,j⟩ := reads_bound bound z rfl names
      obtain ⟨k1,k2⟩ := fixed (by rw [type_]; decide)
      obtain ⟨id,rid⟩ := site_id shndx i small.1 low_
      obtain ⟨b,run,adds⟩ := word_waits (g := _) x.options (by rw [cxs]; exact program.shared) (by rw [cxs]; exact pic) text (by rw [cxs]; exact data)
        (waits.imp (fun p => p) fun ⟨p,q⟩ => ⟨by rw [cxs]; exact p,by
          obtain ⟨f,at',_,_,_,w⟩ := q
          obtain ⟨f',at'',fs⟩ := flags_at at_ gi
          rw [cxs] at at''
          rw [fs,Option.some.inj (at''.symm.trans at')]
          exact w⟩) c (by rw [k1,type_]; decide) (by rw [vt]; exact type_)
        id a' (by rw [same]; exact honest) (by rw [same]; exact Nat.lt_of_succ_lt r2)
      refine ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,Notes.after same few (adds_notes adds (by simp)) ?_⟩
      rw [adds.rest]; rfl
    | far names bound pic gnu data type_ =>
      obtain ⟨s,at_,vt,cxs,l,j⟩ := reads_far program.shared bound z rfl names pic gnu data type_
      have near : (row r).code ∈ addresses ∧ sort (row r).code = 1 := by rcases type_ with h | ⟨h,_⟩ <;> rw [h] <;> decide
      obtain ⟨k1,k2⟩ := fixed near.1
      have rid := named_ shndx i small.1 low_
      obtain ⟨b,run,sites,is_,adds⟩ := far_need (g := _) x.options ifuncs l c (by rw [k1]; exact near.2) (ident shndx.val i.val) a' (by rw [same]; exact honest)
        (by rw [same]; exact Nat.lt_of_succ_lt r2) (by rw [same]; exact r3)
      exact ⟨b,(need_site x z at_ weak j c k2 noted rid).trans run,far_notes same few is_ adds⟩
    | slot names imported type_ read thread =>
      obtain ⟨s,at_,vt,vs,gi,cxs,_,fx,bound,_⟩ := reads_bound imported z rfl names
      obtain ⟨f1,f2⟩ := through (by rw [List.cons_append]; exact List.mem_cons_of_mem _ type_)
      obtain ⟨b,run,asks⟩ := slot_site (m := x) at_ ⟨gi,bound,fx,by rw [vs,cxs]; exact read,own⟩ c f1 f2 (.inl (by rw [vt]; exact type_))
        (fun no => by rw [cxs]; exact thread (by rw [vt] at no; exact no) _ vs) ⟨small.1,low_⟩ text a honest r2 r1
      rw [vt] at asks
      exact ⟨b,run,asks_notes asks⟩
    | call y names imported type_ read after same =>
      obtain ⟨s,at_,vt,vs,gi,cxs,rs,fx,bound,_⟩ := reads_bound imported z rfl names
      obtain ⟨f1,f2⟩ := through (by rw [type_]; decide)
      obtain ⟨b,run,asks⟩ := slot_pair (m := x) at_ ⟨gi,bound,fx,by rw [vs,cxs]; exact read,own⟩ (by rw [cxs]; exact program.shared) c f1 f2 (by rw [vt]; exact type_) (by rw [cxs]; exact program.wide)
        ⟨small.1,low_⟩ up y after text (by rw [rs]; exact inside) room (by rw [rs,cxs]; exact same) a honest r2 r1
      exact ⟨b,run,asks_notes asks⟩
  · cases asked with
    | load => exact gotSlots_few _ _ _ _ _ _
    | _ => simp
  · cases asked with
    | address => intro one; simp [waits_,rewrites,one]
    | far _ _ _ _ _ h => intro one; rw [one] at h; simp at h
    | _ => exact fun _ => rfl
  · cases asked with
    | own _ _ _ => exact .inl rfl
    | address _ _ _ _ => exact .inl rfl
    | load _ _ _ _ _ => exact .inl rfl
    | plt _ _ _ => exact .inl rfl
    | missing _ _ _ _ _ => exact .inl rfl
    | word _ _ _ _ _ _ => exact .inl rfl
    | far _ _ _ _ _ _ => exact .inl rfl
    | slot _ _ _ _ _ => exact .inl rfl
    | own_call y _ after _ => exact .inr ⟨rfl,next y after⟩
    | call y _ _ _ _ after _ => exact .inr ⟨rfl,next y after⟩

/-- The scan also notes what `Asked` says for a distance that it checks on the full path. -/
theorem checked_ready (x : X86) (ifuncs : x.options.symbolic_ifuncs = none)
    (table : bald_reloc_scan_x86_64_classes.build_rclass true false true false true = ok x.classes)
    (cx : FileCx) (pic : cx.common.pic = true) (program : Program cx) (machine : cx.obj.e_machine.val = 62) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (i : Std.Usize) (r : bald_elf_abi.Rela) (lt : i.val < count rows) {uses new n late}
    (strong : (row r).code ∈ distances → Reachable cx text r) (type_ : (row r).code ∈ moved) (moving : Moving cx r) (asked : Asked x.options.pie cx text rows i r uses new n late) :
    Ready x cx shndx text rows i r uses new n late := by
  obtain ⟨table_,built,looks⟩ := Scan.Classes.every_table true false true true
  have : table_ = x.classes := by rw [built] at table; simpa using table
  subst this
  have bits : ∀ n ∈ moved, (Scan.Classes.specOf true false true n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) % 2 = 1 ∧
      ¬(Scan.Classes.specOf true false true n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 140 = 0 ∧
        ¬(Scan.Classes.specOf true false true n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 12 = 0 ∧
          ((Scan.Classes.specOf true false true n + if Scan.Classes.spec n ≠ 0 ∧ true then 128 else 0) &&& 2 = 0 ↔ n ≠ 1) := by decide
  obtain ⟨b1,b2,b3,b4⟩ := bits _ type_
  obtain ⟨c,cls,is⟩ := known x cx.obj r (by rw [looks]; exact b1)
  rw [looks] at is
  have low_ : i.val < 2^32 := by omega
  let z : Site := ⟨cx,shndx,rows,i,r,true⟩
  obtain ⟨u,ru,vu⟩ := symbol r
  obtain ⟨t,rt,vt⟩ := code r
  obtain ⟨g,rg,mem⟩ := listed cx (UScalar.cast .Usize u)
  have cast : (UScalar.cast .Usize u : Std.Usize).val = (row r).symbol := by
    rw [UScalar.cast_val_eq,← vu]
    exact Nat.mod_eq_of_lt (by have := u.hBounds; have : u.val < 2^32 := this; scalar_tac)
  obtain ⟨f,rf,found⟩ := flag_of cx program.known g mem (fun f => f &&& WEAK = 0#u8 ∨ (row r).code ∈ [4,31] ∨ f &&& 1#u8 ≠ 0#u8 ∧ text.executable = false) (.inl (by decide)) (fun k e f' at' => by
    by_cases call : (row r).code ∈ [4,31]
    · exact .inr (.inl call)
    have near : (row r).code ∈ distances := by
      have : ∀ n ∈ moved, n ∉ [4,31] → n ∈ distances := by decide
      exact this _ type_ call
    rcases strong near with strong | ⟨data,k',names,f'',at'',on,_⟩
    · exact .inl (strong _ k cast (e ▸ rg) f' at')
    · have : k = k' := by have := (e ▸ rg).symm.trans (names _ cast); simpa using this
      subst this
      have : f' = f'' := by have := at'.symm.trans at''; simpa using this
      subst this
      exact .inr (.inr ⟨on,data⟩))
  let s : Full := ⟨cx,r,t,UScalar.cast .Usize u,g,f⟩
  have at_ : Site_ z s := ⟨⟨rt,⟨u,ru,rfl⟩,rg,rf⟩,rfl,rfl⟩
  have flags_ : Site.flags z = ok f := by
    simp only [Site.flags,Site.gidx,Site.si,z,ru,bald_input_types.SymbolId.from_u32,bald_input_types.SymbolId.index,bind_ok,bind_tc_ok,rg]
    exact rf
  have weak : weak_without_plt z text = ok false := by
    rcases found with strong | call | ⟨_,data⟩
    rotate_left 2
    · exact data_weak z text data
    · exact strong_name z text flags_ strong
    · exact near_weak z text (by have : ∀ n ∈ [4,31], n ∉ [2,13,15,24,25] := by decide
                                 exact this _ call)
  replace found : s.flags &&& WEAK = 0#u8 ∨ s.rtype.val ∈ [4,31] ∨ s.flags &&& 1#u8 ≠ 0#u8 ∧ text.executable = false := found.imp (fun p => p) (Or.imp (fun p => by rw [show s.rtype.val = (row r).code from vt]; exact p) fun p => p)
  have sort_ : s.rtype.val ∈ moved := by rw [show s.rtype.val = (row r).code from vt]; exact type_
  have away : s.rtype.val ∉ [19,20] := by
    have : ∀ n ∈ moved, n ∉ [19,20] := by decide
    exact this _ sort_
  have stays := stays_inside x s (found.imp (fun p => p) (Or.imp (fun p => p) fun p => p.1)) (moving s at_.toReads rfl rfl)
  refine ⟨⟨c,cls,word_is c _ (by rw [is]; exact b4) x,some_bits x cx c (by rw [masked,is]; exact b2),fun a honest r1 r2 r3 r4 _ => ?_⟩,?_,?_,?_⟩
  · obtain ⟨a',noted,same,few⟩ : ∃ a', Noted c z a a' ∧ a' = {a with gnu_hidden_calls := a'.gnu_hidden_calls} ∧ called a' ≤ called a + 1 := by
      unfold Noted
      split
      · exact call_noted z ⟨program.known,program.named⟩ machine a r4
      · exact ⟨a,rfl,rfl,by omega⟩
    have path := full_path x at_ text weak c (by rw [ne_eq,masked,is]; exact b3) noted away ⟨small.1,low_⟩
    obtain ⟨free,bound⟩ := moved_full x ifuncs s program.shared text found stays sort_ a' (ident shndx.val i.val)
    have honest' : Honest a' := by rw [same]; exact honest
    cases asked with
    | own home _ _ =>
      exact ⟨a',path.trans (free (Scan.Static.interposable s (by
        obtain ⟨f',rf',even⟩ := flags cx program.known g mem (home.even vu rg)
        have : f' = f := by have := rf'.symm.trans rf; simpa using this
        rw [show s.flags = f' from this.symm]; exact even))),Notes.after same few (Notes.none honest') rfl⟩
    | @address k fn names imported type' _ =>
      obtain ⟨s',a1,l,_,_,_,_,_,_,j1,_⟩ := reads program.shared imported z rfl names
      rw [a1.unique at_] at j1 l
      have wide : s.rtype.val ∈ addresses ++ slots ++ threads := by
        have : ∀ n ∈ moved, n ∈ addresses ++ slots ++ threads := by decide
        exact this _ sort_
      obtain ⟨b,run,adds⟩ := library_full l wide text _ a' honest' (by rw [same]; exact r2) (by rw [same]; exact r3)
      refine ⟨b,path.trans (bound k _ b j1 run),?_⟩
      rw [show (row r).code = s.rtype.val from vt.symm]
      exact address_notes same few adds
    | @plt k names bound' type' =>
      obtain ⟨s',a1,_,_,_,_,_,fx,j1,_⟩ := reads_bound bound' z rfl names
      rw [a1.unique at_] at j1 fx
      obtain ⟨b,run,adds⟩ := plt_full (g := k) fx (by rw [show s.rtype.val = (row r).code from vt]; exact type') text _ a' honest' (by rw [same]; exact Nat.lt_of_succ_lt r2)
      refine ⟨b,path.trans (bound k _ b j1 run),Notes.after same few (adds_notes adds (by simp)) ?_⟩
      rw [adds.rest]; rfl
    | missing _ _ _ _ zero => exact absurd zero (by
        rintro (p | ⟨_,_,p⟩)
        · rw [pic] at p; exact absurd p (by decide)
        · rw [p] at type_; exact absurd type_ (by decide))
    | word _ _ h _ _ _ => rw [h] at type_; exact absurd type_ (by decide)
    | @far k names bound' pic' gnu data type' =>
      obtain ⟨s',a1,_,_,l,j1⟩ := reads_far program.shared bound' z rfl names pic' gnu data type'
      rw [a1.unique at_] at l
      obtain ⟨f1,at1,on1,_,plain1,_⟩ := bound'
      obtain ⟨s2,a2,_,_,_,_,_,_,j2,_⟩ := reads_flags z rfl names at1 on1 plain1
      rw [a2.unique at_] at j2
      obtain ⟨b,run,sites,is_,adds⟩ := far_full (g := k) l (ident shndx.val i.val) a' honest' (by rw [same]; exact Nat.lt_of_succ_lt r2) (by rw [same]; exact r3)
      exact ⟨b,path.trans (bound k _ b j2 run),far_notes same few is_ adds⟩
    | own_call y _ _ h => obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h <;> rw [h] at type_ <;> exact absurd type_ (by decide)
    | load _ _ _ h _ => exact absurd h (by have : ∀ n ∈ moved, n ∉ kept ++ relaxed := by decide
                                           exact this _ type_)
    | slot _ _ h => exact absurd h (by have : ∀ n ∈ moved, n ∉ slots ++ offsets := by decide
                                       exact this _ type_)
    | call _ _ _ h => rw [h] at type_; exact absurd type_ (by decide)
  · cases asked with
    | load => exact gotSlots_few _ _ _ _ _ _
    | _ => simp
  · cases asked with
    | address => intro one; simp [waits_,rewrites,one]
    | far _ _ _ _ _ h => intro one; rw [one] at h; simp at h
    | _ => exact fun _ => rfl
  · cases asked with
    | own _ _ _ => exact .inl rfl
    | address _ _ _ _ => exact .inl rfl
    | load _ _ _ _ _ => exact .inl rfl
    | plt _ _ _ => exact .inl rfl
    | missing _ _ _ _ _ => exact .inl rfl
    | word _ _ _ _ _ _ => exact .inl rfl
    | far _ _ _ _ _ _ => exact .inl rfl
    | slot _ _ _ _ _ => exact .inl rfl
    | own_call y _ _ h => obtain ⟨_,_,⟨h,_⟩ | ⟨h,_⟩,_⟩ := h <;> rw [h] at type_ <;> exact absurd type_ (by decide)
    | call _ _ _ h => rw [h] at type_; exact absurd type_ (by decide)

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
    (table : bald_reloc_scan_x86_64_classes.build_rclass x.options.pie false true false absolute = ok x.classes)
    (cx : FileCx) (image : x.options.pie = true → cx.common.pic = true) (program : Program cx) (machine : cx.obj.e_machine.val = 62) (once : cx.common.all_errors = false)
    (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (space : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (n : Nat → Std.Usize) (left : Nat → Bool) (named stub : Nat → List GotTarget)
    (asked : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (∀ j, j + 1 = i.val → (n j).val = 0) →
      (row r).offset ≤ text.bytes.val.length ∧ (cx.common.pic = true → (row r).code ∈ distances → Reachable cx text r) ∧
        (x.options.pie = true → (row r).code ∉ narrow ∧ (absolute = true → (row r).code ∈ moved → Moving cx r)) ∧
        ∃ late, left i.val = (decide ((row r).code = 1) || late) ∧ Asked x.options.pie cx text rows i r (uses i.val) (new i.val) (n i.val) late ∧
          named i.val = (if cx.has_ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if cx.has_ifuncs then stubsOf cx head r else []))
    (quiet : ∀ i, (n i).val = 1 → uses (i + 1) = [] ∧ new (i + 1) = [] ∧ (n (i + 1)).val = 0 ∧ left (i + 1) = false ∧ named (i + 1) = [] ∧ stub (i + 1) = [])
    (out : Demands) (honest : Honest out) (more : Nat) (room : Room out (count rows + more)) :
    ∃ b, scan_relocations cx.has_ifuncs (target (σ := σ)) x cx shndx rows true text out = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields shndx.val left)) (whole rows named) (whole rows stub) more out b := by
  refine section_notes cx.has_ifuncs x cx ⟨program.known,program.named⟩ machine once shndx text rows head is loaded small uses new n left named stub (fun i r here before => ?_) quiet out honest more room
  have lt : i.val < count rows := by
    by_contra over
    have := (past rows i over).symm.trans here
    simp at this
  obtain ⟨inside,strong,wide,late,is_,asked,isNamed,isStub⟩ := asked i r here before
  refine ⟨late,is_,?_,isNamed,isStub⟩
  by_cases checked : x.options.pie = true ∧ absolute = true ∧ (row r).code ∈ moved
  · obtain ⟨pie,yes,type_⟩ := checked
    rw [pie,yes] at table
    exact checked_ready x ifuncs table cx (image pie) program machine shndx text rows small i r lt (strong (image pie)) type_ ((wide pie).2 yes type_) asked
  · refine asked_ready x own ifuncs keep absolute table cx program machine shndx text rows small space i r lt inside strong (fun p => (wide p).1) (fun p => ?_) asked
    by_cases q : absolute = true
    · exact .inr fun m => checked ⟨p,q,m⟩
    · exact .inl (by simpa using q)

#print axioms stays_inside
#print axioms slot_kinds
#print axioms asked_ready
#print axioms program_section
end Scan.Loop
