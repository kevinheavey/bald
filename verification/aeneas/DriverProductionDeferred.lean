import ApplyDeferred
import ApplyImage
import OutputApplyMerge
import DriverFieldTransfer
import DriverProductionDeferredSlot

/-! The allocated GNU arm of dispatch_ordered, with inspection disabled.
The catalog starts at Section.new and run. It does not extract the caller
that obtains the relocation view and binds Caches to the job. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverFieldTransfer (localOff)
namespace DriverProductionDeferred
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Both halves of r_info are decoded by the writer, including the checked
shift in debug builds. -/
theorem decode {r : bald_elf_abi.Rela} {n : Std.U32}
    (code : r.r_info.val % 2^32 = 2) (sym : r.r_info.val / 2^32 = n.val) :
    r.rtype = ok 2#u32 ∧ r.sym = ok n := by
  have narrow (v : Std.U64) (k : Std.U32) (same : v.val = k.val) :
      core.convert.num.TryFromU32U64.try_from v = ok (.Ok k) := by
    obtain ⟨_,ran,small,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
    obtain ⟨x,rfl,h⟩ := small (by rw [same]; scalar_tac)
    rwa [show x = k from UScalar.eq_of_val_eq (h.trans same)] at ran
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val =
      (2#u32 : Std.U32).val := by
    change r.r_info.val &&& (2^32-1) = 2
    rw [Nat.and_two_pow_sub_one_eq_mod,code]
  have high : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = n.val := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; exact sym
  have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
  have pure_ {α : Type} (x : α) : lift x = ok x := rfl
  have shifts := And.intro shift (And.intro (Straight.shrU64 r.r_info 32#i32 (by decide))
    (And.intro (show (32#i32).toNat = 32 from rfl) @pure_))
  constructor
  · simp only [bald_elf_abi.Rela.rtype,lift,bind_ok,narrow _ _ low,core.result.Result.expect]
  · simp only [bald_elf_abi.Rela.sym,shifts,narrow _ _ high,core.result.Result.expect,bind_ok]

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]

structure Part (σ L : Type) [Foreign σ] where
  job : bald_output_apply_types.Job
  obj : bald_input_types.ObjectFile
  resolution : bald_resolve_types.Resolution (σ := σ)
  layout : bald_output_apply_types.RelocationLayout (σ := σ)
  src : Slice Std.U8
  base : Std.Usize
  callbacks : Lookups L
  Model : Type
  [foreign : _root_.bald_output_apply_merge.Foreign Model]
  cache : L → _root_.bald_output_apply_merge.Cache (σ := Model) false
  state : L
  dst : Slice Std.U8
  relas : bald_reloc_records.Relocations
  first : Std.Usize
  stop : Std.Usize

/-- Caches::merges delegates through MergeState to Cache::cached_symbol.
Leave the two mutating callbacks arbitrary. -/
def Part.look (p : Part σ L) : Lookups L :=
  letI := p.foreign
  { p.callbacks with merges := fun l i => _root_.bald_output_apply_merge.Cache.cached_symbol (p.cache l) i }

def Part.make (p : Part σ L) :=
  Section.new false false p.job p.obj p.resolution p.layout p.src p.base

def Part.execute (p : Part σ L) := do
  let s ← p.make
  run false false false p.look s p.state p.dst p.relas p.first p.stop

omit [ForeignCalls σ] in
/-- Even after other lookups, an unprepared cache cannot claim the symbol.
This uses the implementation of MergeState's callee for every query. -/
theorem miss (p : Part σ L) (l : L) (i : Std.Usize) :
    p.look.merges l i = ok false := by
  rfl

/-- The values and flags here are the returned slices, before the
translated constructor restricts the flags to the symbol guard. -/
structure Input (p : Part σ L) (a : Assignment) (n : Std.U32) (r : bald_elf_abi.Rela) : Prop where
  file : a.file = UScalar.cast .Usize p.job.section.file
  tables : ∀ vs fs, a.run = ok (vs,fs) → Apply.Tables p.job p.obj p.layout vs fs
  code : r.r_info.val % 2^32 = 2
  sym : r.r_info.val / 2^32 = n.val
  lo : p.base.val ≤ r.r_offset.val
  hi : p.base.val + p.dst.val.length < UScalar.size .Usize
  inside : r.r_offset.val + 4 ≤ p.base.val + p.dst.val.length
  alloc : p.dst.val.length ≤ Std.Usize.max / 2

variable {p : Part σ L} {a : Assignment} {n : Std.U32} {r : bald_elf_abi.Rela}
  {id : Slots.bald_input_types.GlobalId} {g : Slots.bald_resolve_types.Global}

theorem prepare (m : Mapped a n id g) (absent : g.def = .DeferredUndef) (h : Input p a n r) :
    ∃ s, p.make = ok s ∧ Apply.Settled s ∧ Apply.Roomy p.dst ∧
      (localOff r p.base).val + 4 ≤ p.dst.val.length ∧
      ∀ l, Apply.Deferred p.look l s r 2#u32 n (localOff r p.base) := by
  obtain ⟨vs,fs,f,assigned_,value,flag,set_⟩ := assigned m absent
  obtain ⟨s,made,settled,_,_,base,values,flags⟩ :=
    Apply.new_settled false p.job p.obj p.resolution p.layout p.src p.base (h.tables vs fs assigned_)
  obtain ⟨_,inside,room,_⟩ := DriverFieldTransfer.checked r p.base p.dst h.lo h.hi h.inside h.alloc
  obtain ⟨kind,sym⟩ := decode h.code h.sym
  have lt := (List.getElem?_eq_some_iff.mp value).1
  refine ⟨s,made,settled,room,inside,fun l =>
    ⟨⟨kind,sym,by rw [base]; rfl⟩,by unfold bald_elf_types.R_X86_64_NONE; decide,by rw [values]; exact lt,settled.live,
      ⟨f,?_,by simpa only [Slots.bald_input_types.symbol_flags.DEFERRED,
        bald_input_types.symbol_flags.DEFERRED] using set_⟩,miss p l _,.inr ⟨.inl settled.kept,.inl settled.flip⟩⟩⟩
  rw [flags,List.getElem?_take_of_lt lt,flag]

/-- A prefix of recognized rows cannot turn this share into a success.
A range failure in the prefix may have priority. -/
theorem rejected (m : Mapped a n id g) (absent : g.def = .DeferredUndef) (h : Input p a n r)
    (speaks : Apply.Speaks σ) (rs : List bald_elf_abi.Rela)
    (prior : ∀ s, p.make = ok s → ∃ xs l,
      Apply.Follows false p.look s p.dst.val.length rs xs p.state l ∧ ∀ x ∈ xs, Apply.Checked s x)
    (count : p.first.val + rs.length < p.stop.val)
    (read : ∀ j (hj : j < rs.length) (i : Std.Usize), i.val = p.first.val + j →
      p.relas.at i = ok rs[j])
    (here : ∀ i : Std.Usize, i.val = p.first.val + rs.length → p.relas.at i = ok r) :
    ∃ e l u, p.execute = ok (.Err e,l,u) := by
  obtain ⟨s,made,settled,room,inside,all⟩ := prepare m absent h
  obtain ⟨xs,l,follow,checked⟩ := prior s made
  simp only [Part.execute,made,bind_tc_ok]
  exact Apply.section_deferred false speaks settled.guard p.relas p.first p.stop p.dst
    follow checked (all l) (by omega) count read here room

#print axioms decode
#print axioms miss
#print axioms prepare
#print axioms rejected
end DriverProductionDeferred
