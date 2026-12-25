import LayoutAssignAddresses
import Straight

/-! The way into `bald_layout_default_addresses` and back. `ordinary::options` gives an x86-64 link this layout exactly if none of the options
below asks for another one. `ordinary::addresses` passes the results on. -/
open Aeneas Aeneas.Std Result bald_layout_assign_addresses
namespace OrdinaryRoute
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

abbrev Segment := bald_layout_placement.Segment
abbrev Section (σ : Type) [Foreign σ] := bald_layout_merge_types.OutputSection (σ := σ)

/-- No linker script, no address for a section or for a segment other than code and data, GNU mode, headers in the image, neither `-n` nor `-N`,
code in pages of its own, and a first segment that is not writable. -/
structure Plain (i : AddressInputs (σ := σ)) (segments : Slice Segment) : Prop where
  script : i.script = none
  starts : i.section_start.val = []
  rodata : i.control.rodata_segment = none
  ldata : i.control.ldata_segment = none
  gnu : i.control.ld_lld = false
  headers : i.headerless = false
  relro : i.ld_relro = false
  magic : i.magic = .Normal
  separate : i.separate ≠ .Off
  first : ∃ g, segments.val[0]? = some g ∧ g.flags.val.testBit 1 = false

/-- RELRO ends at a page of this size. A larger `-z max-page-size` than 64 KiB only counts for LOADs. -/
def guard (i : AddressInputs (σ := σ)) : Std.U64 :=
  if ∃ m, i.control.max_page_size = some m ∧ 65536 < m.val then core.cmp.impls.OrdU64.min i.page 65536#u64 else i.page

/-- What the layout gets to know about the link. A lazy GOT begins with three words. -/
def link (i : AddressInputs (σ := σ)) : bald_layout_default_addresses.Link :=
  { base := i.base, headers := i.headers_size, page := i.page, relro_page := guard i, separate := i.separate, relro := i.relro_enabled,
    now := i.now, reserved := 24#u64, word := 8#u64, apart := i.headers_apart }

omit [Calls σ] in
private theorem page (i : AddressInputs (σ := σ)) :
    bald_layout_control.LayoutControl.relro_page i.control .X86_64 i.page = ok (guard i) := by
  have big : core.cmp.impls.OrdU64.max 4096#u64 65536#u64 = 65536#u64 := by decide
  have other : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Sparc64 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  unfold bald_layout_control.LayoutControl.relro_page guard
  simp only [other,bald_elf_types.Arch.default_max_page_size,bind_ok,lift,big]
  cases h : i.control.max_page_size with
  | none => simp [core.option.Option.is_some_and]
  | some m =>
    simp only [core.option.Option.is_some_and,
      bald_layout_control.LayoutControl.relro_page.closure.Insts.CoreOpsFunctionFnOnceTupleU64Bool.call_once,bind_ok,Option.some.injEq,
      exists_eq_left']
    by_cases c : 65536 < m.val
    · have : m > 65536#u64 := by scalar_tac
      simp [this,c]
    · have : ¬ m > 65536#u64 := by scalar_tac
      simp [this,c]

private theorem slots : bald_elf_types.Arch.got_plt_reserved .X86_64 = ok 3#u64 := by
  simp [bald_elf_types.Arch.got_plt_reserved,bald_elf_types.Arch.is_riscv,bald_elf_types.Arch.is_loongarch]
private theorem word : bald_elf_types.Arch.word_size .X86_64 = ok 8#u64 := by
  simp [bald_elf_types.Arch.word_size,bald_elf_types.Arch.is_32bit]
private theorem slot : bald_elf_types.Arch.got_entry_size .X86_64 = ok 8#u64 := by
  simp [bald_elf_types.Arch.got_entry_size,word]
private theorem product : ∃ z : Std.U64, (3#u64 * 8#u64 : Result Std.U64) = ok z ∧ Std.U64.wrapping_mul 3#u64 8#u64 = z ∧ z = 24#u64 := by
  obtain ⟨z,e,w,v⟩ := Straight.times64 3#u64 8#u64 (by rw [Std.U64.max_eq]; decide)
  exact ⟨z,e,w,UScalar.eq_of_val_eq v⟩

private theorem bound {α β : Type} {x : Result α} {f : α → Result β} {y : β} (run : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x <;> simp_all

private theorem writes : bald_elf_types.PF_W = ok 2#u32 := by
  unfold bald_elf_types.PF_W; rw [Straight.shl _ _ (by decide)]; rfl

private theorem flag (x : Std.U32) : (x &&& 2#u32 = 0#u32) ↔ x.val.testBit 1 = false := by
  rw [UScalar.eq_equiv,UScalar.val_and]
  have t : x.val &&& 2 = if x.val.testBit 1 then 2 else 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,show (2 : Nat) = 2^1 from rfl,Nat.testBit_two_pow]
    by_cases h : 1 = i
    · subst h; cases x.val.testBit 1 <;> decide
    · have k : Nat.testBit 2 i = false := by
        rw [show (2 : Nat) = 2^1 from rfl,Nat.testBit_two_pow]; simp [h]
      cases x.val.testBit 1 <;> simp [h,k]
  change x.val &&& 2 = 0 ↔ _
  rw [t]; cases x.val.testBit 1 <;> simp

private theorem kept (g : Option Segment) :
    core.option.Option.is_some_and ordinary.options.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SegmentBool g () =
      ok (decide (∃ h, g = some h ∧ h.flags.val.testBit 1 = false)) := by
  cases g with
  | none => simp [core.option.Option.is_some_and]
  | some g =>
    simp only [core.option.Option.is_some_and,ordinary.options.closure.Insts.CoreOpsFunctionFnOnceTupleShared6SegmentBool.call_once,
      writes,bind_ok,lift,Option.some.injEq,exists_eq_left',flag]

open Classical in
/-- **Which links get the layout, and what it learns of them.** -/
theorem options_route (i : AddressInputs (σ := σ)) (segments : Slice Segment) (outs : Slice (Section σ)) (arch : i.arch = .X86_64) :
    ordinary.options i segments outs =
      if Plain i segments then bald_layout_default_addresses.options (link i) outs else ok none := by
  have unlike : bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq i.magic .Normal = ok (decide (i.magic = .Normal)) := by
    cases i.magic <;> simp [bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq,Discriminant.read_discriminant,bald_args_elf.Magic.read_discriminant]
  have apart : core.cmp.PartialEq.ne.trait_default bald_layout_control.SeparateCode.Insts.CoreCmpPartialEqSeparateCode i.separate .Off =
      ok (decide (i.separate ≠ .Off)) := by
    cases i.separate <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
      bald_layout_control.SeparateCode.Insts.CoreCmpPartialEqSeparateCode.eq,Discriminant.read_discriminant,
      bald_layout_control.SeparateCode.read_discriminant]
  have none_ {α : Type} (x : Option α) : core.option.Option.is_none x = decide (x = none) := by cases x <;> simp
  have empty : core.slice.Slice.is_empty i.section_start = ok (decide (i.section_start.val = [])) := by
    unfold core.slice.Slice.is_empty; cases h : i.section_start.val <;> simp [h]
  have head : core.slice.Slice.first segments = ok segments.val[0]? := by
    unfold core.slice.Slice.first; simp [List.head?_eq_getElem?]
  obtain ⟨three,times,wraps,rfl⟩ := product
  unfold ordinary.options
  simp only [none_,empty,unlike,apart,head,kept,bind_ok,decide_eq_true_eq]
  by_cases plain : Plain i segments
  · simp only [plain,ite_true]
    obtain ⟨a,b,c,d,e,f,g,h,k,l⟩ := plain
    simp only [a,b,c,d,e,f,g,h,k,l,ite_true,ite_false,bind_ok,arch,page,slots,slot,word,times,wraps,lift,ne_eq,not_false_eq_true,Bool.false_eq_true,
      decide_true]
    rfl
  · simp only [plain,ite_false]
    by_cases a : i.script = none
    on_goal 2 => simp only [a,ite_false,bind_ok,Bool.false_eq_true]
    by_cases b : i.section_start.val = []
    on_goal 2 => simp only [a,b,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    by_cases c : i.control.rodata_segment = none
    on_goal 2 => simp only [a,b,c,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    by_cases d : i.control.ldata_segment = none
    on_goal 2 => simp only [a,b,c,d,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    cases e : i.control.ld_lld
    on_goal 2 => simp only [a,b,c,d,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    cases f : i.headerless
    on_goal 2 => simp only [a,b,c,d,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    cases g : i.ld_relro
    on_goal 2 => simp only [a,b,c,d,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    by_cases h : i.magic = .Normal
    on_goal 2 => simp only [a,b,c,d,h,ite_true,ite_false,bind_ok,Bool.false_eq_true]
    by_cases k : i.separate = .Off
    · simp only [a,b,c,d,h,k,ite_true,ite_false,bind_ok,Bool.false_eq_true,ne_eq,not_true_eq_false]
    · have l : ¬ ∃ q, segments.val[0]? = some q ∧ q.flags.val.testBit 1 = false := fun l => plain ⟨a,b,c,d,e,f,g,h,k,l⟩
      simp only [a,b,c,d,h,k,l,ite_true,ite_false,bind_ok,Bool.false_eq_true,ne_eq,not_false_eq_true,decide_false]

/-- What a link keeps of its addresses. -/
structure Carried (i : AddressInputs (σ := σ)) (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := σ)))
    (a : bald_layout_default_addresses.Addresses) (r : AssignedAddresses (σ := σ)) : Prop where
  segments : r.segments = a.segments
  memory : r.vaddr = a.memory
  file : r.file_data_end = a.file
  relro : r.relro_addr = a.relro.address ∧ r.relro_offset = a.relro.offset ∧ r.relro_size = a.relro.size
  base : r.headers_addr.getD i.base = a.base
  order : r.order = none
  headers : r.adjusted_phnum = none ∧ r.unused_phdrs = 0#u64
  writes : r.script.script_writes = writes

/-- **The addresses of `assign` are those of the link.** It gets the sections in the order of the link, and an error of `assign` remains one. The
empty tables of a link without a script are taken to exist. -/
theorem addresses_route (i : AddressInputs (σ := σ)) (o : bald_layout_default_addresses.Options) (outs outs' : Slice (Section σ))
    (segments : alloc.vec.Vec Segment) (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := σ)))
    {result : core.result.Result bald_layout_default_addresses.Addresses bald_layout_default_addresses.Overflow}
    (run : bald_layout_default_addresses.assign outs i.order segments o = ok (result,outs')) :
    (∀ a, result = .Ok a →
      (∃ t, bald_layout_script_types.BlockBases.Insts.CoreDefaultDefault.default (σ := σ) = ok t) →
      (∃ t, bald_layout_assign_state.PreparedScript.Insts.CoreDefaultDefault.default (σ := σ) = ok t) →
      (∀ (K V : Type), ∃ t, std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default (σ := σ) K V
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault = ok t) →
      ∃ r, ordinary.addresses i o outs segments writes = ok (.Ok r,outs') ∧ Carried i writes a r) ∧
    (∀ e, result = .Err e → ∀ r after, ordinary.addresses i o outs segments writes ≠ ok (.Ok r,after)) := by
  constructor
  · rintro a rfl ⟨blocks,x⟩ ⟨script,y⟩ maps
    obtain ⟨m,p⟩ := maps (alloc.vec.Vec Std.U8) Std.U64
    obtain ⟨n,q⟩ := maps (alloc.vec.Vec Std.U8) (bald_script_expr.eval.SymbolSection (σ := σ))
    refine ⟨{ headers_addr := if a.base != i.base then some a.base else none, adjusted_phnum := none, unused_phdrs := 0#u64, order := none
              segments := a.segments, vaddr := a.memory, file_data_end := a.file, block_bases := blocks
              script := { script with script_writes := writes }, script_syms := m, script_sym_sections := n
              relro_addr := a.relro.address, relro_offset := a.relro.offset, relro_size := a.relro.size },?_,
      ⟨rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,?_,rfl,⟨rfl,rfl⟩,rfl⟩⟩
    · unfold ordinary.addresses
      exact (Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans
        ((Straight.pass x _).trans ((Straight.pass y _).trans ((Straight.pass p _).trans (Straight.pass q _)))))))
    · by_cases same : a.base = i.base <;> simp [same]
  · rintro e rfl r after h
    unfold ordinary.addresses at h
    simp only [run,bind_ok,core.result.Result.map_err] at h
    obtain ⟨w,made,h⟩ := bound h
    obtain ⟨_,-,made⟩ := bound made
    obtain rfl : _ = w := by simpa using made
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame,core.convert.FromSame.from] at h

/-- **Which links get the layout, and that they keep its results.** The driver passes on the vectors, and `route` leaves them empty. Other links go
on with everything as it was. -/
theorem link_route (i : AddressInputs (σ := σ)) (planned : Bool) (outs : Slice (Section σ)) (segments : alloc.vec.Vec Segment)
    (writes : alloc.vec.Vec (bald_layout_script_types.ScriptWrite (σ := σ))) (arch : i.arch = .X86_64) :
    (planned = true ∨ ¬ Plain i (alloc.vec.Vec.deref segments) → ordinary.route i planned outs segments writes = ok (none,outs,segments,writes)) ∧
    (planned = false → Plain i (alloc.vec.Vec.deref segments) → ∀ o r outs',
      bald_layout_default_addresses.options (link i) outs = ok (some o) → ordinary.addresses i o outs segments writes = ok (r,outs') →
      ∃ s w, ordinary.route i planned outs segments writes = ok (some r,outs',s,w)) := by
  have at_ := options_route i (alloc.vec.Vec.deref segments) outs arch
  constructor
  · intro h
    unfold ordinary.route
    cases planned with
    | true => rfl
    | false =>
      have h : ¬ Plain i (alloc.vec.Vec.deref segments) := h.resolve_left (by decide)
      rw [ite_eq_right h] at at_
      simp [at_,core.option.Try.branch,core.option.FromResidual.from_residual]
  · rintro rfl plain o r outs' some_ run
    rw [ite_eq_left plain,some_] at at_
    unfold ordinary.route core.mem.take
    simp [at_,core.option.Try.branch,alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,run]

#print axioms link_route
#print axioms options_route
#print axioms addresses_route
end OrdinaryRoute
