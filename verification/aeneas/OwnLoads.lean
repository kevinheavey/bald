import OwnSlots
import LoopNotes
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-! When an image needs a GOT slot for a load of the address of a symbol of its own. The linker can compute the address in the code instead,
unless the instruction has no such form, or the image is position-independent and the address does not move with it. -/
namespace Scan.Slots
open bald_got_key (GotEntry GotTarget)
open bald_x86_got_relax (GotUse)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The code can compute the address of the symbol: the image defines it, not as an IFUNC, and, if it is position-independent (`pic`), in one of its sections.
`x` is the row of the symbol in its file. -/
def moves (pic : Bool) (s : Full) (x : bald_elf_abi.Sym) : Bool := match s.gidx with
  | some _ => decide (s.flags &&& 2#u8 ≠ 0#u8 ∧ (pic = true → s.flags &&& 4#u8 ≠ 0#u8) ∧ (s.cx.common.has_ifuncs = true → s.flags &&& 16#u8 = 0#u8))
  | none => decide (s.si.val < s.cx.obj.first_global.val ∧ x.st_shndx.val ≠ 0 ∧ (pic = true → x.st_shndx.val ≠ 0xfff1) ∧ (s.cx.common.has_ifuncs = true → x.st_info &&& 15#u8 ≠ 10#u8))

/-- The uses that still read the slot. An operand of an ALU instruction has to become a constant. -/
def reads (pic : Bool) : GotUse → Bool
  | .Slot => true
  | .RelaxAluToImmediate | .RelaxAlu32ToImmediate => pic
  | _ => false

/-- What the scan makes of a load: `f` is the use that its instruction allows. -/
def loadSlots (pic : Bool) (s : Full) (x : bald_elf_abi.Sym) (f : GotUse) (t : GotTarget) : List GotEntry := if moves pic s x && !reads pic f then [] else [.Addr t]

private theorem same (f : GotUse) : bald_x86_got_relax.GotUse.Insts.CoreCmpPartialEqGotUse.eq f .Slot = ok (match f with | .Slot => true | _ => false) := by
  cases f <;> simp [bald_x86_got_relax.GotUse.Insts.CoreCmpPartialEqGotUse.eq,Discriminant.read_discriminant,GotUse.read_discriminant]

variable {m : X86} {s : Full} {t : GotTarget}

theorem own_load (target : Full.got_target s = ok t) {pic : Bool} (is_pic : (m.options.pie || s.cx.shared) = pic)
    (free : m.options.keep_slots = false) {x : bald_elf_abi.Sym} (at_ : s.cx.obj.symbols.val[s.si.val]? = some x) (text : X86Section) (a : Demands)
    (room : a.got.val.length < Std.Usize.max) (type_ : s.rtype.val ∈ relaxed) {f : GotUse}
    (use : bald_x86_got_relax.classify_gotpcrel_for s.rtype text.bytes s.rela.r_offset s.rela.r_addend text.executable s.cx.common.lld = ok f) :
    ∃ v, v.val = a.got.val ++ loadSlots pic s x f t ∧ X86.record_got_need m s text a = ok (.Ok 0#usize,{a with got := v, relaxable_got := true}) := by
  obtain ⟨v,push,is⟩ := Straight.result (alloc.vec.Vec.push_spec a.got (GotEntry.Addr t) (by scalar_tac))
  have read : Slice.index_usize s.cx.obj.symbols s.si = ok x := by simp [Slice.index_usize,at_]
  have moving : (if m.options.pie = true then ok true else Full.shared s : Result Bool) = ok pic := by
    rw [← is_pic]
    simp only [Full.shared]
    cases m.options.pie <;> rfl
  have two : GF_RELAXABLE = ok 2#u8 := by simp only [GF_RELAXABLE]; rw [Straight.shl _ _ (by decide)]; rfl
  have four : GF_BASE_REL = ok 4#u8 := by simp only [GF_BASE_REL]; rw [Straight.shl _ _ (by decide)]; rfl
  have sixteen : GF_IFUNC = ok 16#u8 := by simp only [GF_IFUNC]; rw [Straight.shl _ _ (by decide)]; rfl
  have may : (if core.option.Option.is_some s.gidx then (do
      let o ← core.option.Option.map X86.record_got_need.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 s.gidx s.flags
      let s1 ← Slice.index_usize s.cx.obj.symbols s.si
      let b1 : Bool ← if m.options.pie then ok true else Full.shared s
      gotpcrel_relaxable o s1 b1 s.cx.common.has_ifuncs)
    else if s.si < s.cx.obj.first_global then (do
      let o ← core.option.Option.map X86.record_got_need.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8 s.gidx s.flags
      let s1 ← Slice.index_usize s.cx.obj.symbols s.si
      let b1 : Bool ← if m.options.pie then ok true else Full.shared s
      gotpcrel_relaxable o s1 b1 s.cx.common.has_ifuncs)
    else ok false : Result Bool) = ok (moves pic s x) := by
    cases gi : s.gidx with
    | some g =>
      simp only [core.option.Option.is_some,Option.isSome_some,ite_true,core.option.Option.map,X86.record_got_need.closure.Insts.CoreOpsFunctionFnOnceTupleGlobalIdU8.call_once,
        read,moving,gotpcrel_relaxable,two,four,sixteen,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,moves,gi]
      by_cases p : s.flags &&& 2#u8 = 0#u8 <;> by_cases q : s.flags &&& 4#u8 = 0#u8 <;> by_cases w : s.flags &&& 16#u8 = 0#u8 <;> cases pic <;> cases s.cx.common.has_ifuncs <;> simp [p,q,w]
    | none =>
      have undef : bald_elf_abi.Sym.is_undef x = ok (decide (x.st_shndx.val = 0)) := by
        simp only [bald_elf_abi.Sym.is_undef,bald_elf_abi.SHN_UNDEF,UScalar.eq_equiv]; rfl
      have abs : bald_elf_abi.Sym.is_abs x = ok (decide (x.st_shndx.val = 0xfff1)) := by
        simp only [bald_elf_abi.Sym.is_abs,bald_elf_abi.SHN_ABS,UScalar.eq_equiv]; rfl
      simp only [core.option.Option.is_some,Option.isSome_none,ite_true,core.option.Option.map,
        read,moving,gotpcrel_relaxable,undef,abs,bald_elf_abi.Sym.sym_type,bald_elf_types.STT_GNU_IFUNC,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,moves,gi]
      change (if s.si.val < s.cx.obj.first_global.val then _ else _) = _
      by_cases l : s.si.val < s.cx.obj.first_global.val <;> by_cases p : x.st_shndx.val = 0 <;> by_cases q : x.st_shndx.val = 0xfff1 <;> by_cases w : x.st_info &&& 15#u8 = 10#u8 <;> cases pic <;> cases s.cx.common.has_ifuncs <;> simp [l,p,q,w]
  refine ⟨if moves pic s x && !reads pic f then a.got else v,?_,?_⟩
  · unfold loadSlots
    split
    · simp
    · simpa using is
  unfold X86.record_got_need
  simp only [relaxed,List.mem_cons,List.not_mem_nil,or_false] at type_
  rcases type_ with h | h | h | h | h | h
  · rw [show s.rtype = 9#u32 from UScalar.eq_of_val_eq h] at use ⊢
    refine (Straight.pass may _).trans ?_
    cases moves pic s x <;> cases f <;> subst is_pic <;> cases pie : m.options.pie <;> cases lib : s.cx.shared <;>
      simp [use,reads,same,target,push,free,pie,Full.shared,lib]
  · rw [show s.rtype = 41#u32 from UScalar.eq_of_val_eq h] at use ⊢
    refine (Straight.pass may _).trans ?_
    cases moves pic s x <;> cases f <;> subst is_pic <;> cases pie : m.options.pie <;> cases lib : s.cx.shared <;>
      simp [use,reads,same,target,push,free,pie,Full.shared,lib]
  · rw [show s.rtype = 42#u32 from UScalar.eq_of_val_eq h] at use ⊢
    refine (Straight.pass may _).trans ?_
    cases moves pic s x <;> cases f <;> subst is_pic <;> cases pie : m.options.pie <;> cases lib : s.cx.shared <;>
      simp [use,reads,same,target,push,free,pie,Full.shared,lib]
  · rw [show s.rtype = 43#u32 from UScalar.eq_of_val_eq h] at use ⊢
    refine (Straight.pass may _).trans ?_
    cases moves pic s x <;> cases f <;> subst is_pic <;> cases pie : m.options.pie <;> cases lib : s.cx.shared <;>
      simp [use,reads,same,target,push,free,pie,Full.shared,lib]
  · rw [show s.rtype = 46#u32 from UScalar.eq_of_val_eq h] at use ⊢
    refine (Straight.pass may _).trans ?_
    cases moves pic s x <;> cases f <;> subst is_pic <;> cases pie : m.options.pie <;> cases lib : s.cx.shared <;>
      simp [use,reads,same,target,push,free,pie,Full.shared,lib]
  · rw [show s.rtype = 49#u32 from UScalar.eq_of_val_eq h] at use ⊢
    refine (Straight.pass may _).trans ?_
    cases moves pic s x <;> cases f <;> subst is_pic <;> cases pie : m.options.pie <;> cases lib : s.cx.shared <;>
      simp [use,reads,same,target,push,free,pie,Full.shared,lib]

/-- What the scan has read about a relocation, and the key `t` for the slot of its symbol. -/
structure Read (cx : bald_reloc_scan_loop.FileCx) (r : bald_elf_abi.Rela) (s : Full) (t : GotTarget) : Prop extends Reads s where
  file : s.cx = cx
  row : s.rela = r
  target : Full.got_target s = ok t

theorem Read.code {cx : bald_reloc_scan_loop.FileCx} {r : bald_elf_abi.Rela} (read : Read cx r s t) : s.rtype.val = (Scan.Static.row r).code := by
  obtain ⟨c,rc,vc⟩ := Scan.Static.code r
  have : s.rtype = c := by have := read.type_.symm.trans (read.row ▸ rc); simpa using this
  rw [this,vc]

/-- The slots of a reference through the GOT to a symbol of the image's own: one if the linker cannot change the code of the type `n`. -/
def gotSlots (pic : Bool) (s : Full) (x : bald_elf_abi.Sym) (f : GotUse) (t : GotTarget) (n : Nat) : List GotEntry :=
  if n ∈ kept then [.Addr t] else loadSlots pic s x f t

theorem gotSlots_few (pic : Bool) (s : Full) (x : bald_elf_abi.Sym) (f : GotUse) (t : GotTarget) (n : Nat) : (gotSlots pic s x f t n).length ≤ 1 := by
  unfold gotSlots loadSlots
  repeat' split
  all_goals simp

theorem home_free {cx : bald_reloc_scan_loop.FileCx} {r : bald_elf_abi.Rela} (known : ∀ g ∈ cx.globals.val, g.val < cx.global_flags.val.length)
    (read : Read cx r s t) (home : Scan.Static.Home cx (Scan.Static.row r).symbol) : Full.interposable s = ok none := by
  obtain ⟨u,ru,si⟩ := read.symbol
  obtain ⟨u',ru',vu⟩ := Scan.Static.symbol r
  have : u = u' := by have := ru.symm.trans (read.row ▸ ru'); simpa using this
  subst this
  obtain ⟨g,rg,mem⟩ := Scan.Static.listed cx (UScalar.cast .Usize u)
  have same : g = s.gidx := by have := rg.symm.trans (si ▸ read.file ▸ read.global); simpa using this
  subst same
  obtain ⟨f,rf,even⟩ := Scan.Static.flags cx known s.gidx mem (home.even vu rg)
  have : f = s.flags := by have := rf.symm.trans (read.file ▸ read.flags); simpa using this
  exact Scan.Static.interposable s (this ▸ even)

/-- One reference through the GOT to a symbol of the image's own. -/
theorem got_site {z : bald_reloc_scan_loop.Site} (read : Read z.cx z.rela s t) (free : Full.interposable s = ok none) (own : m.options.initial_exec = none)
    (keep : m.options.keep_slots = false) {pic : Bool} (is_pic : (m.options.pie || z.cx.shared) = pic)
    (c : Std.U8) (class_ : c &&& 12#u8 ≠ 0#u8)
    (call : Scan.Static.kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL)
    {x : bald_elf_abi.Sym} (at_ : s.cx.obj.symbols.val[s.si.val]? = some x) (text : X86Section) (type_ : s.rtype.val ∈ kept ++ relaxed) {f : GotUse}
    (use : bald_x86_got_relax.classify_gotpcrel_for s.rtype text.bytes s.rela.r_offset s.rela.r_addend text.executable s.cx.common.lld = ok f)
    (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (a : Demands) (honest : Imports.Honest a) (room : a.got.val.length < Std.Usize.max) :
    ∃ b, X86.site m c z text a = ok (.Ok 0#usize,b) ∧ Scan.Loop.Notes [] (gotSlots pic s x f t s.rtype.val) [] a b := by
  have wide : s.rtype.val ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors := List.mem_append_left _ (List.mem_append_left _ type_)
  have away : s.rtype.val ∉ [19,20] := by
    have : ∀ n ∈ kept ++ relaxed, n ∉ [19,20] := by decide
    exact this _ type_
  obtain ⟨id,run,_⟩ := site_full ⟨read.toReads,read.file,read.row⟩ own c class_ call wide small text a
  rw [run (.inr away),own_full free text a id wide]
  by_cases k : s.rtype.val ∈ kept
  · obtain ⟨v,is,slot⟩ := own_address (m := m) read.target text a room k
    refine ⟨_,slot,honest,by simp,?_,by simp,by simp,rfl,Nat.le_succ _,Nat.le_succ _,rfl,rfl⟩
    rw [is]
    simp only [gotSlots,ownSlot,k,ite_true]
  · obtain ⟨v,is,slot⟩ := own_load (m := m) (pic := pic) read.target (by rw [read.file]; exact is_pic) keep at_ text a room ((List.mem_append.mp type_).resolve_left k) use
    refine ⟨_,slot,honest,by simp,?_,by simp,by simp,rfl,Nat.le_succ _,Nat.le_succ _,rfl,rfl⟩
    rw [is]
    simp only [gotSlots,k,ite_false]

#print axioms own_load
#print axioms got_site
end Scan.Slots
