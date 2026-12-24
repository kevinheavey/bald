import SlotCalls
import ImportShared
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
/-! What one relocation with a GOT slot notes if the loader binds its symbol, without an assumption about the use of the symbol. -/
namespace Scan.Slots
open Scan.Forms Scan.Static Imports
open bald_got_key (GotEntry)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]
variable {m : X86} {s : Full} {g : bald_input_types.GlobalId}

/-- How a relocation with a slot uses its symbol: for its address, or for its place in thread-local storage. -/
def slotUse (t : Nat) : ImportKind := if t ∈ slots then .Got else .Tls

/-- The slot that each type asks for. -/
def slotOf (g : bald_input_types.GlobalId) (t : Nat) : GotEntry := if t ∈ slots then .Addr (.Global g) else threadSlot g t

/-- What a relocation adds to the demands `a`: a use of its symbol, and these slots. -/
structure Asks (g : bald_input_types.GlobalId) (t : Nat) (new : List GotEntry) (a b : Demands) : Prop where
  honest : Honest b
  uses : ∀ x, x ∈ b.imports.val ↔ x ∈ a.imports.val ∨ x = (g,slotUse t)
  got : b.got.val = a.got.val ++ new
  rest : b = {a with imports := b.imports, filter := b.filter, got := b.got, relaxable_got := a.relaxable_got || decide (t ∈ relaxed)}
  grown : b.imports.val.length ≤ a.imports.val.length + 1

/-- The use of the symbol. -/
theorem slot_use (type_ : s.rtype.val ∈ slots ++ threads) (text : X86Section) (a : Demands) (h : Honest a)
    (room : a.imports.val.length < Std.Usize.max) (id : bald_input_types.SectionRelocationId) :
    ∃ d, full_need s g text a id = ok (.Ok 0#usize,d) ∧ Adds g [slotUse s.rtype.val] a d := by
  obtain ⟨d,run,is⟩ := import_adds a h room g (slotUse s.rtype.val)
  refine ⟨d,?_,is⟩
  unfold full_need
  have pick (k : ImportKind) {n : Nat} (v : s.rtype.val = n) (w : slotUse n = k) :
      (do let o ← Demands.import a g k; ok (core.result.Result.Ok 0#usize,o) : Result (core.result.Result Std.Usize anyhow.Error × Demands)) = ok (.Ok 0#usize,d) := by
    rw [v,w] at run
    simp only [run,bind_ok,bind_tc_ok]
  simp only [slots,threads,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at type_
  rcases type_ with t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t | t
  · rw [show s.rtype = 3#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 9#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 27#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 28#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 30#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 41#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 42#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 43#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 46#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 49#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Got rfl rfl
  · rw [show s.rtype = 19#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 22#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 34#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 44#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 45#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 47#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 48#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 50#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl
  · rw [show s.rtype = 51#u32 from UScalar.eq_of_val_eq t] at pick ⊢; exact pick .Tls rfl rfl

/-- One relocation of a type with a slot notes the use of its symbol and the slot, unless an executable rewrites its code. -/
theorem slot_site {z : bald_reloc_scan_loop.Site} (at_ : Site_ z s) (l : Loaded m s g) (c : Std.U8) (class_ : c &&& 12#u8 ≠ 0#u8)
    (call : kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL)
    (type_ : s.rtype.val ∈ slots ++ offsets ∨ s.cx.shared = true ∧ s.rtype.val ∈ 19 :: descriptors)
    (thread : s.rtype.val ∉ slots → Scan.Static.Local s.cx.obj s.si)
    (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (text : X86Section) (a : Demands) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (space' : a.got.val.length < Std.Usize.max) :
    ∃ b, X86.site m c z text a = ok (.Ok 0#usize,b) ∧ Asks g s.rtype.val [slotOf g s.rtype.val] a b := by
  have sorts : ∀ t, (t ∈ slots ++ offsets → t ∈ slots ++ threads ∧ t ∉ [19,20] ∧ t ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) ∧
      (t ∈ 19 :: descriptors → t ∈ slots ++ threads ∧ t ∉ slots ∧ t ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors) ∧
      (t ∈ slots → t ∈ kept ++ relaxed) ∧ (t ∈ slots ++ offsets → t ∉ slots → t ∈ offsets) ∧ (t ∈ 19 :: descriptors → t ∈ 19 :: 20 :: descriptors) ∧
      (t ∈ threads → t ∉ relaxed) := by
    intro t
    simp only [slots,threads,kept,relaxed,offsets,descriptors,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨s1,s2,s3,s4,s5,s6⟩ := sorts s.rtype.val
  obtain ⟨some_,wider,other⟩ : s.rtype.val ∈ slots ++ threads ∧ s.rtype.val ∈ (kept ++ relaxed) ++ offsets ++ 19 :: 20 :: descriptors ∧
      (s.cx.shared = true ∨ s.rtype.val ∉ [19,20]) := by
    rcases type_ with t | ⟨lib,t⟩
    · exact ⟨(s1 t).1,(s1 t).2.2,.inr (s1 t).2.1⟩
    · exact ⟨(s2 t).1,(s2 t).2.2,.inl lib⟩
  obtain ⟨id,run,_⟩ := site_full at_ l.own c class_ call wider small text a
  obtain ⟨d,need,adds⟩ := slot_use (g := g) some_ text a h (by omega) id
  have same : d.got = a.got ∧ d.relaxable_got = a.relaxable_got := by
    have r := adds.rest
    constructor <;> rw [r]
  have uses (x) : x ∈ d.imports.val ↔ x ∈ a.imports.val ∨ x = (g,slotUse s.rtype.val) := by
    rw [adds.listed]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff]
  rw [run other,(full_slot l text a id wider).2 _ d need]
  by_cases address : s.rtype.val ∈ slots
  · obtain ⟨v,is,slot⟩ := address_slot l text d (by rw [same.1]; exact space') (s3 address)
    refine ⟨_,slot,adds.honest,uses,?_,?_,adds.grown⟩
    · simp only [is,same.1,slotOf,address,ite_true]
    · rw [adds.rest]
  · have type_ : s.rtype.val ∈ offsets ∨ s.cx.shared = true ∧ s.rtype.val ∈ 19 :: 20 :: descriptors := by
      rcases type_ with t | ⟨lib,t⟩
      · exact .inl (s4 t address)
      · exact .inr ⟨lib,s5 t⟩
    obtain ⟨v,is,slot⟩ := thread_slot l (thread address) text d (by rw [same.1]; exact space') type_
    have tight : decide (s.rtype.val ∈ relaxed) = false := decide_eq_false (s6 ((List.mem_append.mp some_).resolve_left address))
    refine ⟨_,slot,adds.honest,uses,?_,?_,adds.grown⟩
    · simp only [is,same.1,slotOf,address,ite_false]
    · rw [adds.rest,tight,Bool.or_false]

/-- An executable rewrites a general-dynamic access together with its call. It notes the use of the variable and the slot with its offset from the
thread pointer. -/
theorem slot_pair {z : bald_reloc_scan_loop.Site} (at_ : Site_ z s) (l : Loaded m s g) (program : s.cx.shared = false) (c : Std.U8) (class_ : c &&& 12#u8 ≠ 0#u8)
    (call : kind c &&& bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_MASK ≠ bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_classes.RK_PLTCALL)
    (type_ : s.rtype.val = 19) (wide : s.cx.obj.elf32 = false)
    (small : z.shndx.val < 2^32 ∧ z.index.val < 2^32) (more : z.index.val + 1 ≤ Std.Usize.max) (y : bald_elf_abi.Rela)
    (next : ∀ i : Std.Usize, i.val = z.index.val + 1 → bald_reloc_records.Relocations.get z.relas i = ok (some y)) (text : X86Section)
    (inside : (row s.rela).offset ≤ text.bytes.val.length) (space : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (same : Call (nats text.bytes) s.cx.obj (row s.rela) (row y)) (a : Demands) (h : Honest a)
    (room : a.imports.val.length + 1 < Std.Usize.max) (few' : a.got.val.length < Std.Usize.max) :
    ∃ b, X86.site m c z text a = ok (.Ok 1#usize,b) ∧ Asks g 19 [.TpOff (.Global g)] a b := by
  obtain ⟨id,_,run⟩ := site_full at_ l.own c class_ call (by rw [type_]; decide) small text a
  obtain ⟨i,ri,wi,vi⟩ := Straight.plusSize z.index 1#usize more
  obtain ⟨d,need,adds⟩ := slot_use (g := g) (by rw [type_]; decide) text a h (by omega) id
  have got : d.got = a.got := by rw [adds.rest]
  obtain ⟨v,is,slot⟩ := call_slot l at_.toReads y text a d id program wide inside space (by rw [got]; exact few') type_ same need
  refine ⟨{d with got := v},?_,adds.honest,?_,?_,?_,adds.grown⟩
  · rw [run program (by rw [type_]; decide) i ri wi]
    simp only [next i vi,core.option.Option.as_ref,bind_ok,bind_tc_ok,slot]
  · intro x
    change x ∈ d.imports.val ↔ _
    rw [adds.listed]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.ext_iff,type_]
  · simp only [is,got]
  · rw [adds.rest]
    simp only [show decide (19 ∈ relaxed) = false from rfl,Bool.or_false]

#print axioms slot_site
#print axioms slot_pair
end Scan.Slots
