import HeaderPlan
import AlignUp

/-! The ELF64 section-header path of bald-output::write. The caller is not
in the catalog. Compose the extracted callees with its argument arithmetic.
Counts come from symbol gathering, name totals include each trailing NUL.
The caller supplies file_data_end, which need not be the loaded end. -/
open Aeneas Aeneas.Std Result
namespace DriverProductionExtent
open bald_output_section_headers

structure Request where
  tail : TailLayout
  dataEnd : Std.U64
  strip : Bool
  locals : Nat
  globals : Nat
  localGlobals : Nat
  localNames : List Nat
  globalNames : List Nat

namespace Request

def headers (r : Request) := !r.strip || !r.tail.emit_relocs.val.isEmpty
def symbols (r : Request) := if r.strip then 0 else 1 + r.locals + r.globals
def strings (r : Request) := if r.strip then 0 else 1 + (r.localNames.sum + r.globalNames.sum)
def first (r : Request) := if r.strip then 0 else 1 + r.locals + r.localGlobals
def start (r : Request) := RunPacking.up 8 r.dataEnd.val
def last (r : Request) := r.start + r.symbols * 24 + r.strings

/-- Sufficient preflight budget, including worst-case extended indices,
alignment, section names and five non-output rows. -/
def budget (r : Request) :=
  r.last + 4 * r.symbols + 12 + (SectionNames.room r.tail.outsecs.val r.tail.order.val + 48) +
    64 * (r.tail.order.val.length + 5)

structure Limits (r : Request) : Prop where
  arch : r.tail.arch = .X86_64
  few : r.tail.order.val.length < 2 ^ 31
  sources : r.tail.emit_relocs.val.length + r.tail.link_order_targets.val.length ≤ Std.Usize.max
  short : SectionNames.room r.tail.outsecs.val r.tail.order.val + 48 < 2 ^ 32
  small : r.last + 4 * r.symbols < 2 ^ 62
  machine : r.budget ≤ Std.Usize.max
  index : r.first < 2 ^ 32

structure Ready (r : Request) (a : BaldStage.Addresses) : Prop extends Limits r where
  loaded : a.finish ≤ r.dataEnd.val
  valid : ∀ id ∈ r.tail.order.val, SectionRows.number id < r.tail.outsecs.val.length
  /-- Match the two extractions on the file coordinates. The layout must
  also bound debug and relocation sections, even outside all LOADs. -/
  sections : ∀ id ∈ r.tail.order.val, ∀ s, r.tail.outsecs.val[SectionRows.number id]? = some s →
    (s.sh_type.val ≠ 8 ∨ ∃ x ∈ r.tail.emit_relocs.val, SectionRows.number x.section = SectionRows.number id) →
    ∃ o, a.outputs[SectionRows.number id]? = some o ∧ o.offset.val = s.offset.val ∧
      o.size.val = s.size.val ∧ o.offset.val + o.size.val ≤ r.dataEnd.val

end Request

def word (n : Nat) : Std.U64 := ⟨BitVec.ofNat _ n⟩

theorem val_word {n : Nat} (lt : n < 2 ^ 64) : (word n).val = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt lt)

-- The debug assertion and subtraction differ between the two builds.
set_option linter.unusedSimpArgs false in
theorem aligned (x : Std.U64) (room : x.val + 7 < 2^64) :
    bald_output_notes.bald_arithmetic.align_up_pow2 x 8#u64 = ok (word (RunPacking.up 8 x.val)) := by
  have power : (8#u64 : Std.U64).val.isPowerOfTwo := ⟨3,rfl⟩
  obtain ⟨m,sub,wrap,mv⟩ := Straight.minus64 8#u64 1#u64 (by decide)
  have seven : m.val = 7 := mv
  obtain ⟨s,-,add,sv⟩ := Straight.plus64 x m (by rw [Std.U64.max_eq]; omega)
  have eq : s &&& ~~~m = word (RunPacking.up 8 x.val) := by
    apply UScalar.eq_of_val_eq
    rw [AlignUp.masked ((AlignUp.power_iff _).mp power) mv sv,
      val_word (by unfold RunPacking.up; omega)]
    rfl
  unfold bald_output_notes.bald_arithmetic.align_up_pow2
  simp only [core.num.U64.is_power_of_two,UScalar.is_power_of_two,power,decide_true,massert,ite_true,bind_ok,sub,wrap,lift]
  rw [← eq]
  exact congrArg (fun a => ok (a &&& ~~~m)) add

structure Sized where
  tables : SymbolTables
  plan : SectionHeaderPlan
  count : Std.U64
  size : Std.U64

def tables (r : Request) (base width : Std.U64) : SymbolTables :=
  ⟨base,word (r.symbols * width.val),word (base.val + r.symbols * width.val),
    word r.strings,⟨BitVec.ofNat _ r.first⟩⟩

/-- The functions in this expression are catalog translations. Only the
glue (including narrowing to Rust words) is supplied here. -/
def run (r : Request) : Result Sized := do
  let names ← section_names r.tail.outsecs r.tail.order r.headers
  let width ← bald_layout_placement.sym_size r.tail.arch
  let base ← bald_output_notes.bald_arithmetic.align_up_pow2 r.dataEnd 8#u64
  let t := tables r base width
  let last ← t.strtab_off + t.strtab_size
  let p ← SectionNames.headers names last (word (t.symtab_size.val / width.val)) false
  let count ← SectionHeaderPlan.count p (Slice.len r.tail.order)
  let size ← SectionHeaderPlan.file_size p r.tail.arch base (Slice.len r.tail.order)
  ok ⟨t,p,count,size⟩

def Sized.work (z : Sized) (r : Request) (notes : bald_output_notes.NoteLayout)
    (own : Slice NoteBytes.Own) (layout : HeaderStage.Layout) : HeaderStage.Work :=
  ⟨notes,own,layout,z.plan.shoff,z.count,z.tables.symtab_off,r.tail,z.plan,z.tables⟩

structure Exact (r : Request) (z : Sized) : Prop where
  base : z.tables.symtab_off.val = r.start
  symbols : z.tables.symtab_size.val = r.symbols * 24
  strings : z.tables.strtab_off.val = r.start + r.symbols * 24
  names : z.tables.strtab_size.val = r.strings
  first : z.tables.first_global.val = r.first
  before : r.last ≤ z.plan.shstrtab_off.val
  rows : z.size.val = z.plan.shoff.val + 64 * z.count.val
  count : 0 < z.count.val ∧ z.count.val < 2^32
  split : r.last ≤ z.size.val
  positive : 0 < z.plan.shoff.val
  budget : z.size.val ≤ r.budget
  fits : z.size.val ≤ Std.Usize.max ∧ z.size.val < 2^63
  shaped : ∀ notes own layout, HeaderPlan.Shaped (z.work r notes own layout) z.size.val

variable {r : Request} {a : BaldStage.Addresses}

theorem plan (h : r.Ready a) : ∃ z, run r = ok z ∧ Exact r z := by
  have lo : r.dataEnd.val ≤ r.start := (RunPacking.up_spec (by decide : 0 < 8) _).1
  have small := h.small
  unfold Request.last at small
  have arch := h.arch
  have width : bald_layout_placement.sym_size r.tail.arch = ok 24#u64 := by
    simp [arch,bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit]
  obtain ⟨n,rn,named⟩ := SectionNames.names r.tail.outsecs r.tail.order r.headers h.valid h.short
  have rb := aligned r.dataEnd (by omega)
  let t := tables r (word r.start) 24#u64
  have base : t.symtab_off.val = r.start := val_word (by omega)
  have sy : t.symtab_size.val = r.symbols * 24 := val_word (n := r.symbols * 24) (by omega)
  have st : t.strtab_off.val = r.start + r.symbols * 24 := by
    change (word ((word r.start).val + r.symbols * 24)).val = _
    rw [val_word (n := r.start) (by omega),val_word (by omega)]
  have ns : t.strtab_size.val = r.strings := val_word (by omega)
  have first : t.first_global.val = r.first := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h.index)
  obtain ⟨last,rl,-,vl⟩ := Straight.plus64 t.strtab_off t.strtab_size (by rw [st,ns,Std.U64.max_eq]; omega)
  have vl : last.val = r.last := by rw [vl,st,ns]; rfl
  have vs : (word (t.symtab_size.val / 24)).val = r.symbols := by
    rw [sy,Nat.mul_div_cancel _ (by decide),val_word (by omega)]
  have few := h.few
  have short := h.short
  have bound := named.size
  have fit := h.small
  obtain ⟨p,rp,bare,placed⟩ := SectionPlan.planned n last (word (t.symtab_size.val / 24)) false
    (by rw [vl,vs]; omega)
  have start : r.last ≤ p.shstrtab_off.val ∧ p.shstrtab_off.val < r.last + 4 * r.symbols + 4 := by
    cases e : p.symtab_shndx with
    | none => rw [placed.adjacent e]; omega
    | some v => obtain ⟨l,u,-,s,d⟩ := placed.indices v e; omega
  obtain ⟨lower,upper,-⟩ := placed.rows bare
  rw [placed.bytes] at lower upper
  have len : (Slice.len r.tail.order).val = r.tail.order.val.length := by simp
  obtain ⟨size,rs,total,many⟩ := SectionPlan.sized p (word r.start) (Slice.len r.tail.order)
    (by rw [len]; omega)
  obtain ⟨c,rc,vc⟩ := many bare
  simp only [bare,Bool.false_eq_true,ite_false,← vc] at total
  have extra : 2 ≤ SectionPlan.extra p ∧ SectionPlan.extra p ≤ 5 := by
    unfold SectionPlan.extra SectionRows.one
    split_ifs <;> omega
  have machine := h.machine
  unfold Request.budget at machine
  have pos := named.small
  have splitAt : r.last ≤ size.val := by omega
  refine ⟨⟨t,p,c,size⟩,?_,base,sy,st,ns,first,start.1,total,by change 0 < c.val ∧ c.val < _; omega,
    splitAt,by change 0 < p.shoff.val; omega,by change size.val ≤ r.budget; unfold Request.budget; omega,
    by change size.val ≤ _ ∧ size.val < _; omega,?_⟩
  · rw [← arch] at rs
    unfold run
    simp only [rn,width,rb,bind_ok]
    change (do
      let end_ ← t.strtab_off + t.strtab_size
      let plan_ ← SectionNames.headers n end_ (word (t.symtab_size.val / 24)) false
      let count ← SectionHeaderPlan.count plan_ (Slice.len r.tail.order)
      let size_ ← SectionHeaderPlan.file_size plan_ r.tail.arch (word r.start) (Slice.len r.tail.order)
      ok (Sized.mk t plan_ count size_)) = _
    simp only [rl,rp,rc,rs,bind_tc_ok]
  · intro notes own layout
    refine ⟨arch,h.valid,few,h.sources,short,⟨r.headers,n,last,word (t.symtab_size.val / 24),
      word r.start,size,?_,by rw [vl,vs]; exact fit,rn,rp,rc,by rw [← arch] at rs; exact rs,rfl⟩,rfl,?_⟩
    · change t.symtab_off.val ≤ last.val
      rw [base,vl]; unfold Request.last; omega
    · intro id mem s at_ filed
      obtain ⟨o,_,off,sz,room⟩ := h.sections id mem s at_ filed
      change s.offset.val + s.size.val ≤ size.val
      rw [← off,← sz]
      unfold Request.last at splitAt
      omega

#print axioms aligned
#print axioms plan
end DriverProductionExtent
