import FastStore

/-! Bald's short path for relocations that touch only their field gives the
field that the reference linker gives, with the same base relocation, or
leaves everything to the full path. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc
open PeBytes (raw)
open PeStore (part store)
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Place Target extend low x64 Dialect)
open FastStore
namespace FastRelocs
set_option linter.unusedSimpArgs false

/-- The rule and the target that a short form stands for. -/
def Means (p : Place) (t : Target) : Fast → Rule → Prop
  | .No, _ => False
  | .Add32 a, r => r = ⟨.sectionOffset,.bytes 4 .either⟩ ∧ ∃ o, t.origin = some o ∧ t.rva-o = a.val
  | .Add64 a, r => r = ⟨.address,.bytes 8 .wrap⟩ ∧ a.val = low 64 (p.base+t.rva)
  | .Rel32 a, r => ∃ n ≤ 9, r = ⟨.relative n,.bytes 4 .signed⟩ ∧ a.val = t.rva-n ∧ 0 ≤ t.rva ∧ t.rva < 2^32
  | .Address64 a, r => r = ⟨.address,.bytes 8 .wrap⟩ ∧ a.val = low 64 (p.base+t.rva) ∧ t.absolute = false
  | .Rva32 a, r => r = ⟨.rva,.bytes 4 .either⟩ ∧ t.rva = a.val ∧ t.absolute = false

/-- The base relocation that goes with a field. The loader never sees a debug
section, so the forms for those have none. -/
def moved (f : Fast) (site : Std.U64) : List (Std.U64 × Std.U16) :=
  match f with | .Address64 _ => [(site,10#u16)] | _ => []

/-- What the short path may do. Its second case hands the field to the full
path, which reports errors and handles a sum below zero. -/
def Good (f : Fast) (r : Rule) (p : Place) (t : Target) (file : Slice Std.U8) (at_ : Nat)
    (relocs : List (Std.U64 × Std.U16)) (site : Std.U64) (out : Bool × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16)) : Prop :=
  let w := word file.val at_ r.field.width
  (out.1 = true ∧ ∃ v, r.apply p t 0 w = .ok v ∧
    raw out.2.1.val = store (raw file.val) at_ (leBytes r.field.width v) ∧ out.2.2.val = relocs ++ moved f site) ∨
  (out.1 = false ∧ out.2.1 = file ∧ out.2.2.val = relocs ∧
    ((∃ e, r.apply p t 0 w = .error e) ∨ ∃ v, r.value p t 0 w = .ok v ∧ v < 0))

private theorem narrow {s : Std.U64} (h : s.val < 2^32) :
    ∃ v, core.convert.num.TryFromU32U64.try_from s = ok (.Ok v) ∧ v.val = s.val := by
  obtain ⟨r,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec s)
  obtain ⟨v,rfl,is⟩ := fits (by scalar_tac)
  exact ⟨v,run,is⟩

private theorem word_lt {file : List Std.U8} {k n : Nat} (room : k+n ≤ file.length) : word file k n < 2^(8*n) := by
  have := unsigned_lt (part file k n)
  rwa [PeStore.field_length room] at this

private theorem extend_bound {n v : Nat} (h : v < 2^n) : -(2^n : Nat) ≤ 2*extend n v ∧ 2*extend n v < (2^n : Nat) := by
  unfold extend; split_ifs <;> omega

private theorem low_wrap (a : Nat) (b : Nat) (z : Int) (h : a = low 64 z) :
    (b+a) % 2^64 = low 64 (z+extend 64 b) := by
  apply Int.ofNat.inj
  change (((b+a)%2^64 : Nat) : Int) = (low 64 (z+extend 64 b) : Int)
  rw [PeLink.Reloc.low_cast,h]
  push_cast
  rw [PeLink.Reloc.low_cast]
  unfold extend
  split_ifs <;> push_cast <;> omega

private theorem low_small {v : Int} (n : Nat) (pos : 0 ≤ v) (small : v < (2^n : Nat)) : (low n v : Int) = v := by
  rw [PeLink.Reloc.low_cast]; exact Int.emod_eq_of_lt pos small

/-- A field of whole bytes takes the value of its formula. -/
private theorem applied {r : Rule} {p : Place} {t : Target} {x v : Int} {w n : Nat} {fit : PeLink.Reloc.Fit}
    (field : r.field = .bytes n fit) (val : r.value p t x w = .ok v) :
    r.apply p t x w = PeLink.Reloc.Field.write (.bytes n fit) w v := by
  have none_ : r.constant p t x w = none := by simp [Rule.constant,field]
  simp only [Rule.apply,val,none_,field]
  show (match PeLink.Reloc.Field.write _ _ _ with | .ok out => Except.ok out | .error e => Except.error e) = _
  cases PeLink.Reloc.Field.write (.bytes n fit) w v <;> rfl

/-- The short path does what the reference linker does, or nothing. -/
theorem apply_refines {f : Fast} {r : Rule} {p : Place} {t : Target} (means : Means p t f r) (file : Slice Std.U8)
    (k : Std.Usize) (site : Std.U64) (relocs : alloc.vec.Vec (Std.U64 × Std.U16)) (place : p.field = site.val)
    (near : site.val < 2^32) (room : k.val+r.field.width ≤ file.val.length)
    (space : relocs.val.length < Std.Usize.max) :
    ∃ out, apply_fast f file k site relocs = ok out ∧ Good f r p t file k.val relocs.val site out := by
  have signed (a : Std.U32) (z : Int) (is : (a.val : Int) = z) (roomy : k.val+4 ≤ file.val.length)
      (val : ∀ w, r.value p t 0 w = .ok (z+extend 32 w)) (field : r.field = .bytes 4 .either) (none_ : moved f site = [])
      (e : apply_fast f file k site relocs = apply_fast (.Add32 a) file k site relocs) :
      ∃ out, apply_fast f file k site relocs = ok out ∧ Good f r p t file k.val relocs.val site out := by
    have rd := read32 file k
    rw [ite_eq_left roomy] at rd
    obtain ⟨v,rd,isv⟩ := rd
    have go (w : Nat) := applied field (val w)
    have wide : r.field.width = 4 := by rw [field]; rfl
    have wl := extend_bound (word_lt roomy)
    have top : (UScalar.max .U32 : Nat) = 2^32-1 := by simp [UScalar.max_def]
    have spec := UScalar.checked_add_signed_spec a v
    simp only at spec
    rw [e]
    simp only [apply_fast,rd,bind_ok,lift,Std.U32.checked_add_signed]
    cases c : UScalar.checked_add_signed a v with
    | none =>
      rw [c] at spec
      refine ⟨(false,file,relocs),rfl,.inr ⟨rfl,rfl,rfl,?_⟩⟩
      rw [go,val,wide]
      by_cases neg : z+extend 32 (word file.val k.val 4) < 0
      · exact .inr ⟨_,rfl,neg⟩
      · refine .inl ?_
        have big : ¬ z+extend 32 (word file.val k.val 4) < 2^32 := by
          simp only at spec; omega
        simp only [PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
        rw [show decide _ = false from decide_eq_false (by intro h; exact big (by simpa using h.2))]
        exact ⟨_,rfl⟩
    | some o =>
      rw [c] at spec
      obtain ⟨out,put,are⟩ := put32 file k o roomy
      simp only [put,bind_ok]
      refine ⟨_,rfl,.inl ⟨rfl,o.val,?_,by rw [wide]; exact are,by simp [none_]⟩⟩
      have small : (o.val : Int) < 2^32 := by exact_mod_cast o.hmax
      have eq : z+extend 32 (word file.val k.val 4) = o.val := by simp only at spec; omega
      rw [go,wide,eq]
      simp only [PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
      rw [show decide _ = true from decide_eq_true (by constructor <;> push_cast <;> omega)]
      have : low (8*4) (o.val : Int) = o.val := Int.ofNat.inj (low_small 32 (by omega) (by exact_mod_cast small))
      simp only [CoreLink.require,ite_true,this]; rfl
  have wide64 (a : Std.U64) (is : a.val = low 64 (p.base+t.rva)) (rule : r = ⟨.address,.bytes 8 .wrap⟩) :
      ∃ v o out, bald_binary_read.endian.Endian.read U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError .Little file k
          = ok (some v) ∧ core.num.U64.wrapping_add v a = o ∧
        bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
          U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError
          (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) file k o = ok out ∧
        ∃ z, r.apply p t 0 (word file.val k.val r.field.width) = .ok z ∧
          raw out.val = store (raw file.val) k.val (leBytes r.field.width z) := by
    subst rule
    have roomy : k.val+8 ≤ file.val.length := room
    have rd := read64 file k
    rw [ite_eq_left roomy] at rd
    obtain ⟨v,rd,isv⟩ := rd
    obtain ⟨out,put,are⟩ := put64 file k (core.num.U64.wrapping_add v a) roomy
    refine ⟨v,_,out,rd,rfl,put,_,rfl,?_⟩
    rw [are]
    congr 2
    have := low_wrap a.val v.val (p.base+t.rva) is
    rw [isv] at this
    have sum : (core.num.U64.wrapping_add v a).val = (v.val+a.val) % 2^64 := by
      simp only [core.num.U64.wrapping_add_val_eq,show UScalar.size .U64 = 2^64 by simp [UScalar.size_def]]
    rw [sum,isv,this]
    simp only [PeLink.Reloc.Field.read,Int.add_zero]; rfl
  cases f with
  | No => exact means.elim
  | Add32 a =>
    obtain ⟨rfl,o,origin,is⟩ := means
    refine signed a (t.rva-o) (by omega) room (fun w => ?_) rfl rfl rfl
    simp only [Rule.value,PeLink.Reloc.Formula.compute,PeLink.Reloc.section?,origin,Option.elim,PeLink.Reloc.Field.read]
    exact congrArg Except.ok (by show t.rva+(extend 32 w+0)-o = _; omega)
  | Rva32 a =>
    obtain ⟨rfl,is,moves⟩ := means
    refine signed a t.rva is.symm room (fun w => ?_) rfl rfl rfl
    simp only [Rule.value,PeLink.Reloc.Formula.compute,moves,true_or,CoreLink.require,ite_true,PeLink.Reloc.Field.read]
    exact congrArg Except.ok (by show t.rva+(extend 32 w+0) = _; omega)
  | Add64 a =>
    obtain ⟨rule,is⟩ := means
    obtain ⟨v,o,out,rd,add,put,z,go,are⟩ := wide64 a is rule
    simp only [apply_fast,rd,bind_ok,lift,add,put]
    exact ⟨_,rfl,.inl ⟨rfl,z,go,are,by simp [moved]⟩⟩
  | Address64 a =>
    obtain ⟨rule,is,_⟩ := means
    obtain ⟨v,o,out,rd,add,put,z,go,are⟩ := wide64 a is rule
    obtain ⟨w,push,has⟩ := Straight.result (alloc.vec.Vec.push_spec relocs (site,10#u16) (by scalar_tac))
    simp only [apply_fast,rd,bind_ok,lift,add,put,bald_pe_write_plan.IMAGE_REL_BASED_DIR64,push]
    exact ⟨_,rfl,.inl ⟨rfl,z,go,are,by simp [moved,has]⟩⟩
  | Rel32 a =>
    obtain ⟨n,small,rfl,is,low_,high⟩ := means
    have roomy : k.val+4 ≤ file.val.length := room
    have rd := read32 file k
    rw [ite_eq_left roomy] at rd
    obtain ⟨v,rd,isv⟩ := rd
    obtain ⟨s,thin,iss⟩ := narrow near
    have hv : -2^31 ≤ v.val ∧ v.val < 2^31 := ⟨by scalar_tac,by scalar_tac⟩
    have wide_s : (core.convert.num.FromI64U32.from s).val = (s.val : Int) := by simp
    have wide_v : (core.convert.num.FromI64I32.from v).val = v.val := by simp
    obtain ⟨d,sub,wsub,isd⟩ := Straight.minusI64 a (core.convert.num.FromI64U32.from s) (by omega) (by omega)
    obtain ⟨e,add,wadd,ise⟩ := Straight.plusI64 d (core.convert.num.FromI64I32.from v) (by omega) (by omega)
    have val : Rule.value ⟨.relative n,.bytes 4 .signed⟩ p t 0 (word file.val k.val 4) = .ok e.val := by
      simp only [Rule.value,PeLink.Reloc.Formula.compute,PeLink.Reloc.Field.read]
      exact congrArg Except.ok (by show t.rva+(extend 32 _+0)-(p.field+n) = _; rw [← isv]; omega)
    have go := applied rfl val
    simp only [apply_fast,thin,rd,bind_ok,lift,sub,wsub,add,wadd,core.convert.num.TryFromI32I64.try_from]
    split_ifs with fits <;> simp only [bind_ok]
    · obtain ⟨out,put,are⟩ := put_signed file k (.ofIntCore e.val fits) roomy
      simp only [put,bind_ok]
      refine ⟨_,rfl,.inl ⟨rfl,low 32 e.val,?_,?_,by simp [moved]⟩⟩
      · refine Eq.trans go ?_
        simp only [PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
        rw [show decide _ = true from decide_eq_true (by constructor <;> push_cast <;> omega)]
        rfl
      · exact are.trans (by rw [show (I32.ofIntCore e.val fits).val = e.val from I32.ofInt_val_eq fits]; rfl)
    · refine ⟨(false,file,relocs),rfl,.inr ⟨rfl,rfl,rfl,.inl ?_⟩⟩
      show ∃ e, Rule.apply _ p t 0 (word file.val k.val 4) = _
      rw [go]
      simp only [PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
      rw [show decide _ = false from decide_eq_false (by intro h; push_cast at h; omega)]
      exact ⟨_,rfl⟩

/-- A form that fits nothing, or a field outside the section, changes nothing. -/
theorem apply_total (f : Fast) (file : Slice Std.U8) (k : Std.Usize) (site : Std.U64)
    (relocs : alloc.vec.Vec (Std.U64 × Std.U16)) (idle : f = .No ∨ file.val.length < k.val+4) :
    apply_fast f file k site relocs = ok (false,file,relocs) := by
  by_cases no : f = .No
  · subst no; rfl
  have out := idle.resolve_left no
  have a := read32 file k
  have b := read64 file k
  rw [ite_eq_right (by omega)] at a b
  cases f with
  | No => exact absurd rfl no
  | Add32 _ | Rva32 _ => simp only [apply_fast,a,bind_ok]
  | Add64 _ | Address64 _ => simp only [apply_fast,b,bind_ok]
  | Rel32 _ =>
    obtain ⟨r,run,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec site)
    cases r <;> simp only [apply_fast,run,a,bind_ok]

/-- The short form of a loaded field is the one of its relocation type. There
is one for the types of ordinary code and data, whenever the target is below
4 GiB or the field holds a full address. -/
theorem loaded_means (d : Dialect) (kind : Std.U16) (rva base : Std.U64) (p : Place) (t : Target)
    (same : p.base = base.val) (is : t.rva = rva.val) (moves : t.absolute = false) :
    ∃ f, loaded_amd64 kind rva base = ok f ∧
      ((kind.val = 1 ∨ (kind.val = 3 ∨ 4 ≤ kind.val ∧ kind.val ≤ 9) ∧ rva.val < 2^32) →
        ∃ r, x64 d kind.val = .rule r ∧ Means p t f r) ∧
      (¬ (kind.val = 1 ∨ (kind.val = 3 ∨ 4 ≤ kind.val ∧ kind.val ≤ 9) ∧ rva.val < 2^32) → f = .No) := by
  have is1 (a b : Std.U16) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b
  by_cases one : kind.val = 1
  · have eq : kind = 1#u16 := (is1 _ _).mpr one
    subst eq
    refine ⟨.Address64 (core.num.U64.wrapping_add rva base),?_,fun _ => ⟨_,rfl,rfl,?_,moves⟩,fun h => absurd (.inl one) h⟩
    · simp only [loaded_amd64,bald_coff_types.IMAGE_REL_AMD64_ADDR64,ite_true,lift,bind_ok]
    · apply Int.ofNat.inj
      change ((core.num.U64.wrapping_add rva base).val : Int) = (low 64 _ : Int)
      rw [PeLink.Reloc.low_cast,core.num.U64.wrapping_add_val_eq,show UScalar.size .U64 = 2^64 by simp [UScalar.size_def],
        same,is]
      push_cast; omega
  have not1 : kind ≠ 1#u16 := fun h => one ((is1 _ _).mp h)
  obtain ⟨n,run,fits,wide⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec rva)
  by_cases far : rva.val < 2^32
  case neg =>
    obtain rfl := wide (by scalar_tac)
    clear fits wide
    refine ⟨.No,?_,fun h => absurd h (by omega),fun _ => rfl⟩
    simp only [loaded_amd64,bald_coff_types.IMAGE_REL_AMD64_ADDR64,not1,ite_false,run,bind_ok]
  obtain ⟨v,rfl,isv⟩ := fits (by scalar_tac)
  clear fits wide
  obtain ⟨ri,made,inside⟩ : ∃ ri, core.ops.range.RangeInclusive.new (4#u16 : Std.U16) 9#u16 = ok ri ∧
      core.ops.range.RangeInclusive.contains core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 core.cmp.PartialOrdU16 ri kind =
        ok (decide (4 ≤ kind.val ∧ kind.val ≤ 9)) := by
    refine ⟨_,rfl,?_⟩
    simp only [core.ops.range.RangeInclusive.contains]
    by_cases a : 4 ≤ kind.val <;> by_cases b : kind.val ≤ 9 <;>
      simp [core.cmp.PartialOrdU16,core.cmp.impls.PartialOrdU16.le,a,b,UScalar.le_equiv]
  by_cases rel : 4 ≤ kind.val ∧ kind.val ≤ 9
  · have wv : (core.convert.num.FromI64U32.from v).val = (v.val : Int) := by simp
    obtain ⟨x,s1,w1,i1⟩ := Straight.minusI64 (core.convert.num.FromI64U32.from v) 4#i64 (by simp; omega) (by simp; omega)
    obtain ⟨y,s2,w2,i2⟩ := Straight.minus16 kind 4#u16 rel.1
    have wy : (UScalar.hcast .I64 y).val = (y.val : Int) := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by scalar_tac) (by have := y.hmax; simp only [UScalarTy.U16_numBits_eq,IScalarTy.I64_numBits_eq] at *; omega)
    have i2' : y.val = kind.val-4 := i2
    have i1' : x.val = (v.val : Int)-4 := by rw [i1,wv]; rfl
    obtain ⟨z,s3,w3,i3⟩ := Straight.minusI64 x (UScalar.hcast .I64 y) (by omega) (by omega)
    refine ⟨.Rel32 z,?_,fun _ => ?_,fun h => absurd (.inr ⟨.inr rel,far⟩) h⟩
    · simp only [loaded_amd64,bald_coff_types.IMAGE_REL_AMD64_ADDR64,not1,ite_false,run,bind_ok,
        bald_coff_types.IMAGE_REL_AMD64_REL32,bald_coff_types.IMAGE_REL_AMD64_REL32_5]
      simp only [core.convert.num.FromI64U16.from,made,inside,bind_ok,rel,and_self,decide_true,ite_true,lift,s1,w1,s2,w2,s3,w3]
    · refine ⟨⟨.relative kind.val,.bytes 4 .signed⟩,?_,kind.val,rel.2,rfl,by omega,by omega,by omega⟩
      obtain ⟨lo,hi⟩ := rel
      generalize kind.val = k at lo hi
      interval_cases k <;> rfl
  · by_cases three : kind.val = 3
    · have eq : kind = 3#u16 := (is1 _ _).mpr three
      subst eq
      refine ⟨.Rva32 v,?_,fun _ => ⟨_,rfl,rfl,by omega,moves⟩,fun h => absurd (.inr ⟨.inl three,far⟩) h⟩
      simp only [loaded_amd64,bald_coff_types.IMAGE_REL_AMD64_ADDR64,not1,ite_false,run,bind_ok,
        bald_coff_types.IMAGE_REL_AMD64_REL32,bald_coff_types.IMAGE_REL_AMD64_REL32_5]
      simp only [made,inside,bind_ok,rel,decide_false,Bool.false_eq_true,ite_false,bald_coff_types.IMAGE_REL_AMD64_ADDR32NB,ite_true]
    · refine ⟨.No,?_,fun h => absurd h (by omega),fun _ => rfl⟩
      have not3 : kind ≠ 3#u16 := fun h => three ((is1 _ _).mp h)
      simp only [loaded_amd64,bald_coff_types.IMAGE_REL_AMD64_ADDR64,not1,ite_false,run,bind_ok,
        bald_coff_types.IMAGE_REL_AMD64_REL32,bald_coff_types.IMAGE_REL_AMD64_REL32_5]
      simp only [made,inside,bind_ok,rel,decide_false,Bool.false_eq_true,ite_false,bald_coff_types.IMAGE_REL_AMD64_ADDR32NB,not3]

/-! The field of a SECTION relocation to an absolute symbol holds the number
after the last section. The first pass does not count `.reloc`. -/

/-- One more section adds one to the field. -/
theorem one_more {p : Place} {t : Target} {n w v : Nat} (first : t.number = some n)
    (h : Rule.apply ⟨.sectionNumber,.bytes 2 .wrap⟩ p t 0 w = .ok v) :
    Rule.apply ⟨.sectionNumber,.bytes 2 .wrap⟩ p {t with number := some (n+1)} 0 w = .ok ((v+1)%2^16) := by
  have val (m : Nat) : Rule.value ⟨.sectionNumber,.bytes 2 .wrap⟩ p {t with number := some m} 0 w =
    .ok (m+(extend 16 w+0)) := rfl
  have self : {t with number := some n} = t := by cases t; cases first; rfl
  have go := applied rfl (val n)
  rw [self,h] at go
  rw [applied rfl (val (n+1))]
  have eq : v = low 16 (n+(extend 16 w+0)) := by injection go
  show Except.ok (low 16 _) = _
  congr 1
  apply Int.ofNat.inj
  change (low 16 _ : Int) = (((v+1)%2^16 : Nat) : Int)
  rw [PeLink.Reloc.low_cast,eq]
  push_cast
  rw [PeLink.Reloc.low_cast]
  push_cast
  omega

/-- The pass adds one to each field and changes no other byte. -/
theorem finish_counts (file : Slice Std.U8) (sites : Slice Std.Usize)
    (room : ∀ k ∈ sites.val, k.val+2 ≤ file.val.length)
    (clear : sites.val.Pairwise fun j k => j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val) :
    ∃ out, finish_absolute_sections file sites true = ok out ∧ out.val.length = file.val.length ∧
      (∀ k ∈ sites.val, part (raw out.val) k.val 2 = leBytes 2 ((word file.val k.val 2+1)%2^16)) ∧
      ∀ j n, (∀ k ∈ sites.val, k.val+2 ≤ j ∨ j+n ≤ k.val) → part (raw out.val) j n = part (raw file.val) j n := by
  apply Straight.result
  unfold finish_absolute_sections finish_absolute_sections_loop
  simp only [ite_true,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine loop.spec_decr_nat (measure := fun x => sites.val.length-x.1.i)
    (inv := fun x => x.1.slice = sites ∧ x.1.i ≤ sites.val.length ∧ x.2.val.length = file.val.length ∧
      (∀ k ∈ sites.val.take x.1.i, part (raw x.2.val) k.val 2 = leBytes 2 ((word file.val k.val 2+1)%2^16)) ∧
      ∀ j n, (∀ k ∈ sites.val.take x.1.i, k.val+2 ≤ j ∨ j+n ≤ k.val) → part (raw x.2.val) j n = part (raw file.val) j n)
    _ _ _ ?_ ⟨rfl,Nat.zero_le _,rfl,by simp,by simp⟩
  rintro ⟨⟨sl,i⟩,cur⟩ ⟨same,high,len,did,kept⟩
  simp only at same high len did kept
  subst same
  unfold finish_absolute_sections_loop.body
  by_cases more : i < sl.val.length
  · have next : core.slice.iter.IteratorSliceIter.next ⟨sl,i⟩ = ok (some sl.val[i],⟨sl,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]; rfl
    generalize hk : sl.val[i] = k at next
    have at_ : sl.val[i]? = some k := by rw [← hk]; exact List.getElem?_eq_getElem more
    have grown : sl.val.take (i+1) = sl.val.take i ++ [k] := by rw [List.take_add_one,at_]; rfl
    have fits := room k (List.mem_of_getElem? at_)
    have away : ∀ j ∈ sl.val.take i, j.val+2 ≤ k.val ∨ k.val+2 ≤ j.val := by
      have sub : (sl.val.take (i+1)).Pairwise _ := clear.sublist (List.take_sublist _ _)
      rw [grown,List.pairwise_append] at sub
      exact fun j hj => sub.2.2 j hj k (by simp)
    obtain ⟨v,get,isv⟩ := get16 cur k (by omega)
    obtain ⟨out,put,are⟩ := put16 cur k (core.num.U16.wrapping_add v 1#u16) (by omega)
    have old : part (raw cur.val) k.val 2 = part (raw file.val) k.val 2 := kept _ _ fun j hj => away j hj
    have same_word : word cur.val k.val 2 = word file.val k.val 2 := by
      have c (l : List Std.U8) : raw (part l k.val 2) = part (raw l) k.val 2 := by simp [raw,part,List.map_take,List.map_drop]
      have same_byte : Function.Injective fun b : Std.U8 => (⟨b.bv⟩ : UInt8) := fun a b h => by
        cases a; cases b; simpa using h
      exact congrArg Stub.unsigned (List.map_injective_iff.mpr same_byte (((c _).trans old).trans (c _).symm))
    have value : (core.num.U16.wrapping_add v 1#u16).val = (word file.val k.val 2+1)%2^16 := by
      rw [core.num.U16.wrapping_add_val_eq,isv,same_word]; simp [UScalar.size_def]
    rw [value] at are
    have width (x : Nat) : (leBytes 2 x).length = 2 := PeLink.Tables.leBytes_length ..
    have space : k.val+(leBytes 2 ((word file.val k.val 2+1)%2^16)).length ≤ (raw cur.val).length := by
      rw [width,PeBytes.raw_length]; omega
    simp only [next,bind_ok,uncurry_apply_pair,get,lift,put,WP.spec_ok]
    refine ⟨⟨trivial,more,?_,?_,?_⟩,by omega⟩
    · rw [← PeBytes.raw_length,are,PeStore.store_length space,PeBytes.raw_length,len]
    · rw [grown,are]
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · rw [PeStore.field_apart space (by rw [width]; have := away j hj; omega)]; exact did j hj
      · have self := PeStore.field_self space
        rw [width] at self
        rw [List.mem_singleton.mp hj]; exact self
    · rw [grown,are]
      intro j n h
      have := h k (by simp)
      rw [PeStore.field_apart space (by rw [width]; omega)]
      exact kept j n fun j hj => h j (by simp [hj])
  · have next : core.slice.iter.IteratorSliceIter.next ⟨sl,i⟩ = ok (none,⟨sl,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]
    simp only [next,bind_ok,uncurry_apply_pair,WP.spec_ok]
    rw [List.take_of_length_le (by omega)] at did kept
    exact ⟨len,did,kept⟩

#print axioms apply_refines
#print axioms loaded_means
#print axioms one_more
#print axioms finish_counts

end FastRelocs
