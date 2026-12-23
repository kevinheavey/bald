import ImportStore

/-! The writes of an import table in order, whatever takes them. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_import
open PeBytes (raw)
open ImportStore (effect)
open PeParts
namespace ImportWrites
set_option linter.unusedSimpArgs false

/-- What an import's lookup and address table entries hold. -/
def value (w rva : Nat) (i : ImportPlan) : Nat :=
  if i.by_ordinal then 2^(8*w-1)+i.hint.val else rva+i.hint_name_off.val

def entryParts (w rva : Nat) (d : DllPlan) (k : Nat) (i : ImportPlan) : List Part :=
  [⟨false,d.ilt_off.val+k*w,PeLink.Tables.leBytes w (value w rva i),false⟩,
   ⟨true,d.iat_off.val+k*w,PeLink.Tables.leBytes w (value w rva i),false⟩]

def nameParts (i : ImportPlan) : List Part :=
  if i.by_ordinal then [] else
  [⟨false,i.hint_name_off.val,PeLink.Tables.leBytes 2 i.hint.val,false⟩,
   ⟨false,i.hint_name_off.val+2,raw i.name.bytes.val,false⟩,
   ⟨false,i.hint_name_off.val+2+i.name.bytes.val.length,[0],true⟩]

def importParts (w rva : Nat) (d : DllPlan) (p : ImportPlan × Nat) : List Part :=
  entryParts w rva d p.2 p.1 ++ nameParts p.1

def rowParts (rva iatRva : Nat) (d : DllPlan) : List Part :=
  [⟨false,d.descriptor_off.val,PeLink.Tables.leBytes 4 (rva+d.ilt_off.val),false⟩,
   ⟨false,d.descriptor_off.val+4,PeLink.Tables.leBytes 4 0,false⟩,
   ⟨false,d.descriptor_off.val+8,PeLink.Tables.leBytes 4 0,false⟩,
   ⟨false,d.descriptor_off.val+12,PeLink.Tables.leBytes 4 (rva+d.name_rva_off.val),false⟩,
   ⟨false,d.descriptor_off.val+16,PeLink.Tables.leBytes 4 (iatRva+d.iat_off.val),false⟩]

def endParts (w : Nat) (d : DllPlan) : List Part :=
  [⟨false,d.name_rva_off.val,raw d.name.bytes.val,false⟩,
   ⟨false,d.name_rva_off.val+d.name.bytes.val.length,[0],true⟩,
   ⟨false,d.ilt_off.val+d.imports.val.length*w,List.replicate w 0,true⟩,
   ⟨true,d.iat_off.val+d.imports.val.length*w,List.replicate w 0,true⟩]

/-- Everything that belongs to one library. -/
def dllParts (w rva iatRva : Nat) (d : DllPlan) : List Part :=
  rowParts rva iatRva d ++ d.imports.val.zipIdx.flatMap (importParts w rva d) ++ endParts w d

/-- What a sink does with a write, seen through `view`. -/
structure Takes {S σ : Type} (I : Sink S) (view : S → σ) (step : σ → Bool → Nat → List UInt8 → σ)
    (good : σ → Prop) (planned iats : Nat) : Prop where
  put : ∀ s w b, good (view s) → (effect w).1+(effect w).2.length ≤ (if b then iats else planned) →
    ∃ s', I.put s w b = ok s' ∧ view s' = step (view s) b (effect w).1 (effect w).2 ∧ good (view s')

section
variable {S σ : Type} {I : Sink S} {view : S → σ} {step : σ → Bool → Nat → List UInt8 → σ}
  {good : σ → Prop} {planned iats : Std.Usize}

/-- A step of the writer either checks `C` and makes the writes `ps`, or finds
that `R` does not hold. -/
def Did (view : S → σ) (step : σ → Bool → Nat → List UInt8 → σ) (good : σ → Prop) (R C : Prop)
    (x : Result (core.result.Result Unit Fault × S)) (s : S) (ps : List Part) : Prop :=
  ∃ r s', x = ok (r,s') ∧
    match r with
    | .Ok _ => view s' = run step (view s) ps ∧ good (view s') ∧ C
    | .Err _ => ¬ R

/-- An import's entries and name are inside the table. -/
def EntryRoom (planned iats w rva : Nat) (d : DllPlan) (p : ImportPlan × Nat) : Prop :=
  d.ilt_off.val+p.2*w+w ≤ planned ∧ d.iat_off.val+p.2*w+w ≤ iats ∧
    (p.1.by_ordinal = false → rva+p.1.hint_name_off.val < 2^32 ∧
      p.1.hint_name_off.val+p.1.name.bytes.val.length+3 ≤ planned)

def RowRoom (planned rva iatRva : Nat) (d : DllPlan) : Prop :=
  d.descriptor_off.val+20 ≤ planned ∧ rva+d.ilt_off.val < 2^32 ∧ rva+d.name_rva_off.val < 2^32 ∧
    iatRva+d.iat_off.val < 2^32

def EndRoom (planned iats w : Nat) (d : DllPlan) : Prop :=
  d.ilt_off.val+d.imports.val.length*w+w ≤ planned ∧ d.iat_off.val+d.imports.val.length*w+w ≤ iats

/-- Everything of a library is inside the table, at addresses of 32 bits. -/
structure Room (planned iats w rva iatRva : Nat) (d : DllPlan) : Prop where
  row : RowRoom planned rva iatRva d
  entries : ∀ p ∈ d.imports.val.zipIdx, EntryRoom planned iats w rva d p
  label : d.name_rva_off.val+d.name.bytes.val.length+1 ≤ planned
  ends : EndRoom planned iats w d

theorem planned_small (n : Std.Usize) : n.val < 2^64 := by
  rw [← PeParts.widen]; exact (UScalar.cast .U64 n).hmax

theorem row_run (T : Takes I view step good planned iats) {w : Nat} (d : DllPlan)
    (rva iatRva : Std.U64) (s : S) (hs : good (view s)) (o : Bool) :
    Did view step good (Room planned iats w rva iatRva d) (RowRoom planned rva iatRva d) (visit_descriptor I d rva iatRva planned s) s
      (written o (rowParts rva iatRva d)) := by
  unfold visit_descriptor
  have small := planned_small planned
  have small' := planned_small iats
  obtain ⟨r0,run0,post0⟩ := ImportStore.range_ok d.descriptor_off 20#usize planned (toStr "descriptor")
  obtain ⟨r1,run1,post1⟩ := ImportStore.rva_ok rva d.ilt_off (toStr "lookup table")
  obtain ⟨r2,run2,post2⟩ := ImportStore.rva_ok rva d.name_rva_off (toStr "DLL name")
  obtain ⟨r3,run3,post3⟩ := ImportStore.rva_ok iatRva d.iat_off (toStr "address table")
  simp only [run0,bind_ok]
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.row; simp only [RowRoom] at this
    change planned.val < d.descriptor_off.val+20 at post0
    omega
  | Ok k =>
  obtain ⟨isk,room⟩ := post0
  replace room : d.descriptor_off.val+20 ≤ planned.val := room
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run1]
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.row; simp only [RowRoom] at this
    simp only at post1
    omega
  | Ok lookup =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run2]
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.row; simp only [RowRoom] at this
    simp only at post2
    omega
  | Ok label =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run3]
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.row; simp only [RowRoom] at this
    simp only at post3
    omega
  | Ok address =>
  simp only at post1 post2 post3
  have top : planned.val ≤ Std.Usize.max := by scalar_tac
  obtain ⟨k4,a4,w4,is4⟩ := Straight.plusSize k 4#usize (by change k.val+4 ≤ _; omega)
  obtain ⟨k8,a8,w8,is8⟩ := Straight.plusSize k 8#usize (by change k.val+8 ≤ _; omega)
  obtain ⟨k12,a12,w12,is12⟩ := Straight.plusSize k 12#usize (by change k.val+12 ≤ _; omega)
  obtain ⟨k16,a16,w16,is16⟩ := Straight.plusSize k 16#usize (by change k.val+16 ≤ _; omega)
  replace is4 : k4.val = k.val+4 := is4
  replace is8 : k8.val = k.val+8 := is8
  replace is12 : k12.val = k.val+12 := is12
  replace is16 : k16.val = k.val+16 := is16
  obtain ⟨s1,p1,v1,g1⟩ := T.put s (.U32 k lookup) false hs (by simp [effect]; omega)
  obtain ⟨s2,p2,v2,g2⟩ := T.put s1 (.U32 k4 0#u32) false g1 (by simp [effect]; omega)
  obtain ⟨s3,p3,v3,g3⟩ := T.put s2 (.U32 k8 0#u32) false g2 (by simp [effect]; omega)
  obtain ⟨s4,p4,v4,g4⟩ := T.put s3 (.U32 k12 label) false g3 (by simp [effect]; omega)
  obtain ⟨s5,p5,v5,g5⟩ := T.put s4 (.U32 k16 address) false g4 (by simp [effect]; omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,a4,a8,a12,a16,w4,w8,w12,w16,p1,p2,p3,p4,p5]
  refine ⟨_,_,rfl,?_,g5,room,by rw [← post1]; exact lookup.hmax,by rw [← post2]; exact label.hmax,
    by rw [← post3]; exact address.hmax⟩
  rw [v5,v4,v3,v2,v1]
  simp only [effect,is4,is8,is12,is16,isk,post1,post2,post3]
  cases o <;> rfl

theorem entry_fits {planned iats w rva iatRva : Nat} {d : DllPlan} (h : Room planned iats w rva iatRva d)
    {k : Nat} {i : ImportPlan} (at_ : d.imports.val[k]? = some i) :
    d.ilt_off.val+k*w+w ≤ planned ∧ d.iat_off.val+k*w+w ≤ iats ∧
      (i.by_ordinal = false → rva+i.hint_name_off.val < 2^32 ∧
        i.hint_name_off.val+i.name.bytes.val.length+3 ≤ planned) :=
  h.entries (i,k) (by rw [List.mem_zipIdx_iff_getElem?]; exact at_)

private theorem flag32 (h : Std.U16) :
    ((⟨(1#u32).bv <<< (31#i32).toNat⟩ : Std.U32) ||| core.convert.num.FromU32U16.from h).val = 2^31+h.val := by
  have low : (core.convert.num.FromU32U16.from h).val = h.val := by simp
  have : h.val < 2^31 := by scalar_tac
  have high : (⟨(1#u32).bv <<< (31#i32).toNat⟩ : Std.U32).val = 2^31*1 := by decide
  rw [UScalar.val_or,high,low,← Nat.two_pow_add_eq_or_of_lt this,Nat.mul_one]

private theorem flag64 (h : Std.U16) :
    ((⟨(1#u64).bv <<< (63#i32).toNat⟩ : Std.U64) ||| core.convert.num.FromU64U16.from h).val = 2^63+h.val := by
  have low : (core.convert.num.FromU64U16.from h).val = h.val := by simp
  have : h.val < 2^63 := by scalar_tac
  have high : (⟨(1#u64).bv <<< (63#i32).toNat⟩ : Std.U64).val = 2^63*1 := by decide
  rw [UScalar.val_or,high,low,← Nat.two_pow_add_eq_or_of_lt this,Nat.mul_one]

theorem narrow {w : Std.U64} (h : w.val = 4 ∨ w.val = 8) : (UScalar.cast .Usize w).val = w.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : 2^32 ≤ 2^UScalarTy.Usize.numBits := by
    apply Nat.pow_le_pow_right (by decide)
    change 32 ≤ System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> omega
  omega

theorem entry_run (T : Takes I view step good planned iats) (d : DllPlan) (i : ImportPlan) (k : Nat)
    (offset w rva iatRva : Std.U64) (s : S) (hs : good (view s)) (o : Bool) (hw : w.val = 4 ∨ w.val = 8)
    (at_ : d.imports.val[k]? = some i) (iso : offset.val = k*w.val) :
    Did view step good (Room planned iats w rva iatRva d)
      (d.ilt_off.val+k*w+w ≤ planned ∧ d.iat_off.val+k*w+w ≤ iats ∧ (i.by_ordinal = false → rva+i.hint_name_off.val < 2^32))
      (visit_entry I d i offset w rva iats planned s) s
      (written o (entryParts w rva d k i)) := by
  unfold visit_entry
  have small := planned_small planned
  have small' := planned_small iats
  obtain ⟨r0,run0,post0⟩ := ImportStore.add_ok d.ilt_off offset
  obtain ⟨r2,run2,post2⟩ := ImportStore.add_ok d.iat_off offset
  rw [iso] at post0 post2
  simp only [run0,bind_ok]
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := entry_fits h at_
    simp only at post0
    omega
  | Ok a =>
  simp only at post0
  obtain ⟨r1,run1,post1⟩ := ImportStore.range_ok a (UScalar.cast .Usize w) planned (toStr "lookup entry")
  rw [narrow hw,post0] at post1
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,lift,run1]
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := entry_fits h at_
    simp only at post1
    omega
  | Ok lookup =>
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run2]
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := entry_fits h at_
    simp only at post2
    omega
  | Ok b =>
  simp only at post2
  obtain ⟨r3,run3,post3⟩ := ImportStore.range_ok b (UScalar.cast .Usize w) iats (toStr "address entry")
  rw [narrow hw,post2] at post3
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run3]
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := entry_fits h at_
    simp only at post3
    omega
  | Ok address =>
  simp only at post1 post3
  obtain ⟨isl,rooml⟩ := post1
  obtain ⟨isa,rooma⟩ := post3
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
  have both32 (v : Std.U32) (four : w.val = 4) (is : v.val = value w rva i) :
      ∃ s1 s2, I.put s (.U32 lookup v) false = ok s1 ∧ I.put s1 (.U32 address v) true = ok s2 ∧
        view s2 = run step (view s) (written o (entryParts w rva d k i)) ∧ good (view s2) := by
    obtain ⟨s1,p1,v1,g1⟩ := T.put s (.U32 lookup v) false hs (by simp [effect]; omega)
    obtain ⟨s2,p2,v2,g2⟩ := T.put s1 (.U32 address v) true g1 (by simp [effect]; omega)
    refine ⟨s1,s2,p1,p2,?_,g2⟩
    rw [v2,v1]
    simp only [effect,isl,isa,is,entryParts,four]
    cases o <;> rfl
  have both64 (v : Std.U64) (eight : w.val = 8) (is : v.val = value w rva i) :
      ∃ s1 s2, I.put s (.U64 lookup v) false = ok s1 ∧ I.put s1 (.U64 address v) true = ok s2 ∧
        view s2 = run step (view s) (written o (entryParts w rva d k i)) ∧ good (view s2) := by
    obtain ⟨s1,p1,v1,g1⟩ := T.put s (.U64 lookup v) false hs (by simp [effect]; omega)
    obtain ⟨s2,p2,v2,g2⟩ := T.put s1 (.U64 address v) true g1 (by simp [effect]; omega)
    refine ⟨s1,s2,p1,p2,?_,g2⟩
    rw [v2,v1]
    simp only [effect,isl,isa,is,entryParts,eight]
    cases o <;> rfl
  obtain ⟨r4,run4,post4⟩ := ImportStore.rva_ok rva i.hint_name_off (toStr "hint/name")
  by_cases four : w = 4#u64
  · have four' : w.val = 4 := by rw [four]; rfl
    simp only [four,ite_true]
    rw [four] at both32 rooml rooma
    cases ord : i.by_ordinal with
    | true =>
      obtain ⟨s1,s2,p1,p2,v2,g2⟩ := both32 _ rfl
        ((flag32 i.hint).trans (by simp only [value,ord,ite_true]; rfl))
      simp only [ite_true,Straight.shl 1#u32 31#i32 (by decide),Straight.shlU32 1#u32 31#i32 (by decide),bind_ok,p1,p2]
      exact ⟨_,_,rfl,v2,g2,rooml,rooma,fun h => by simp [ord] at h⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false,run4,bind_ok]
      cases r4 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
        refine ⟨_,_,rfl,fun h => ?_⟩
        have := (entry_fits h at_).2.2 ord
        simp only at post4
        omega
      | Ok v =>
        simp only at post4
        obtain ⟨s1,s2,p1,p2,v2,g2⟩ := both32 v rfl (by simp only [value,ord,Bool.false_eq_true,ite_false]; exact post4)
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,p1,p2]
        exact ⟨_,_,rfl,v2,g2,rooml,rooma,fun _ => by rw [← post4]; exact v.hmax⟩
  · have eight : w.val = 8 := by
      rcases hw with h | h
      · exact absurd (UScalar.eq_of_val_eq h) four
      · exact h
    simp only [four,ite_false]
    cases ord : i.by_ordinal with
    | true =>
      obtain ⟨s1,s2,p1,p2,v2,g2⟩ := both64 _ eight
        ((flag64 i.hint).trans (by simp only [value,ord,ite_true,eight]))
      simp only [ite_true,Straight.shl 1#u64 63#i32 (by decide),Straight.shlU64 1#u64 63#i32 (by decide),bind_ok,p1,p2]
      exact ⟨_,_,rfl,v2,g2,rooml,rooma,fun h => by simp [ord] at h⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false,run4,bind_ok]
      cases r4 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
        refine ⟨_,_,rfl,fun h => ?_⟩
        have := (entry_fits h at_).2.2 ord
        simp only at post4
        omega
      | Ok v =>
        simp only at post4
        obtain ⟨s1,s2,p1,p2,v2,g2⟩ := both64 (core.convert.num.FromU64U32.from v) eight (by
          simp only [value,ord,Bool.false_eq_true,ite_false]
          rw [← post4]; simp)
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,p1,p2]
        exact ⟨_,_,rfl,v2,g2,rooml,rooma,fun _ => by rw [← post4]; exact v.hmax⟩

theorem name_run (T : Takes I view step good planned iats) (d : DllPlan) (i : ImportPlan) (k : Nat)
    {w rva iatRva : Nat} (s : S) (hs : good (view s)) (o : Bool)
    (at_ : d.imports.val[k]? = some i) (named : i.by_ordinal = false) :
    Did view step good (Room planned iats w rva iatRva d)
      (i.hint_name_off.val+i.name.bytes.val.length+3 ≤ planned) (visit_hint_name o I i planned s) s
      (written o (nameParts i)) := by
  unfold visit_hint_name
  have deref : bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref i.name = ok i.name.bytes := rfl
  have len : (Slice.len i.name.bytes.deref).val = i.name.bytes.val.length := by simp [alloc.vec.Vec.deref]
  have sum := Std.Usize.checked_add_bv_spec (Slice.len i.name.bytes.deref) 3#usize
  have top : planned.val ≤ Std.Usize.max := by scalar_tac
  simp only [deref,bind_ok,lift]
  cases h : Std.Usize.checked_add (Slice.len i.name.bytes.deref) 3#usize with
  | none =>
    rw [h] at sum
    replace sum : Std.Usize.max < (Slice.len i.name.bytes.deref).val+3 := sum
    simp only [h]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := (entry_fits h at_).2.2 named
    omega
  | some width =>
  rw [h] at sum
  have isw : width.val = i.name.bytes.val.length+3 := by rw [← len]; exact sum.2.1
  obtain ⟨r0,run0,post0⟩ := ImportStore.range_ok i.hint_name_off width planned (toStr "hint/name")
  simp only [h,run0,bind_ok]
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := (entry_fits h at_).2.2 named
    simp only at post0
    omega
  | Ok a =>
  obtain ⟨isa,room⟩ := post0
  obtain ⟨b,add,wadd,isb⟩ := Straight.plusSize a 2#usize (by change a.val+2 ≤ _; omega)
  replace isb : b.val = a.val+2 := isb
  obtain ⟨c,add',wadd',isc⟩ := Straight.plusSize b (Slice.len i.name.bytes.deref) (by omega)
  obtain ⟨s1,p1,v1,g1⟩ := T.put s (.U16 a i.hint) false hs (by simp [effect]; omega)
  obtain ⟨s2,p2,v2,g2⟩ := T.put s1 (.Bytes b i.name.bytes.deref) false g1 (by
    simp only [effect,PeBytes.raw_length,PeBytes.viewed]; simp; omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,p1,add,wadd,p2]
  cases o with
  | true =>
    obtain ⟨s3,p3,v3,g3⟩ := T.put s2 (.Zero c 1#usize) false g2 (by simp [effect]; omega)
    simp only [ite_true,add',wadd',bind_ok,p3]
    refine ⟨_,_,rfl,?_,g3,by omega⟩
    rw [v3,v2,v1]
    simp only [effect,isa,isb,isc,len,PeBytes.viewed,nameParts,named]
    rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨_,_,rfl,?_,g2,by omega⟩
    rw [v2,v1]
    simp only [effect,isa,isb,PeBytes.viewed,nameParts,named]
    rfl

theorem ends_run (T : Takes I view step good planned iats) (d : DllPlan) (w rva iatRva : Std.U64) (s : S)
    (hs : good (view s)) (o : Bool) (joint : o = true → iats = planned) (hw : w.val = 4 ∨ w.val = 8) :
    Did view step good (Room planned iats w rva iatRva d)
      (d.name_rva_off.val+d.name.bytes.val.length+1 ≤ planned ∧ (o = true → EndRoom planned iats w d)) (visit_ends o I d w planned s) s
      (written o (endParts w d)) := by
  unfold visit_ends
  have small := planned_small planned
  have small' := planned_small iats
  have deref : bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref d.name = ok d.name.bytes := rfl
  have len : (Slice.len d.name.bytes.deref).val = d.name.bytes.val.length := by simp [alloc.vec.Vec.deref]
  have sum := Std.Usize.checked_add_bv_spec (Slice.len d.name.bytes.deref) 1#usize
  have top : planned.val ≤ Std.Usize.max := by scalar_tac
  simp only [deref,bind_ok,lift]
  cases h : Std.Usize.checked_add (Slice.len d.name.bytes.deref) 1#usize with
  | none =>
    rw [h] at sum
    replace sum : Std.Usize.max < (Slice.len d.name.bytes.deref).val+1 := sum
    simp only [h]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    omega
  | some width =>
  rw [h] at sum
  have isw : width.val = d.name.bytes.val.length+1 := by rw [← len]; exact sum.2.1
  obtain ⟨r0,run0,post0⟩ := ImportStore.range_ok d.name_rva_off width planned (toStr "DLL name")
  simp only [h,run0,bind_ok]
  cases r0 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    simp only at post0
    omega
  | Ok a =>
  obtain ⟨isa,room⟩ := post0
  obtain ⟨s1,p1,v1,g1⟩ := T.put s (.Bytes a d.name.bytes.deref) false hs (by
    simp only [effect,PeBytes.raw_length,PeBytes.viewed]; simp; omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,p1]
  cases o with
  | false =>
    simp only [Bool.false_eq_true,ite_false]
    refine ⟨_,_,rfl,?_,g1,by omega,fun h => by cases h⟩
    rw [v1]
    simp only [effect,isa,PeBytes.viewed]
    rfl
  | true =>
  cases joint rfl
  obtain ⟨c,add,wadd,isc⟩ := Straight.plusSize a (Slice.len d.name.bytes.deref) (by omega)
  obtain ⟨s2,p2,v2,g2⟩ := T.put s1 (.Zero c 1#usize) false g1 (by simp [effect]; omega)
  obtain ⟨r1,run1,post1⟩ := ImportStore.bytes_ok 0#u64 (alloc.vec.Vec.len d.imports) w (by omega)
  have count : ((alloc.vec.Vec.len d.imports).val+(0#u64).val)*w.val = d.imports.val.length*w.val := by simp
  rw [count] at post1
  simp only [ite_true,add,wadd,bind_ok,p2,run1]
  cases r1 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    simp only at post1
    omega
  | Ok n =>
  simp only at post1
  obtain ⟨r2,run2,post2⟩ := ImportStore.add_ok d.ilt_off n
  obtain ⟨r4,run4,post4⟩ := ImportStore.add_ok d.iat_off n
  rw [post1] at post2 post4
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run2]
  cases r2 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    simp only at post2
    omega
  | Ok l =>
  simp only at post2
  obtain ⟨r3,run3,post3⟩ := ImportStore.range_ok l (UScalar.cast .Usize w) planned (toStr "null thunk")
  rw [narrow hw,post2] at post3
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run3]
  cases r3 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    simp only at post3
    omega
  | Ok lookup =>
  obtain ⟨isl,rooml⟩ := post3
  obtain ⟨s3,p3,v3,g3⟩ := T.put s2 (.Zero lookup (UScalar.cast .Usize w)) false g2 (by
    simp only [effect,List.length_replicate,narrow hw,Bool.false_eq_true,ite_false]; omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,p3,run4]
  cases r4 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    simp only at post4
    omega
  | Ok b =>
  simp only at post4
  obtain ⟨r5,run5,post5⟩ := ImportStore.range_ok b (UScalar.cast .Usize w) planned (toStr "null thunk")
  rw [narrow hw,post4] at post5
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,run5]
  cases r5 with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails]
    refine ⟨_,_,rfl,fun h => ?_⟩
    have := h.label; have := h.ends; simp only [EndRoom] at this
    simp only at post5
    omega
  | Ok address =>
  obtain ⟨isb,roomb⟩ := post5
  obtain ⟨s4,p4,v4,g4⟩ := T.put s3 (.Zero address (UScalar.cast .Usize w)) true g3 (by
    simp only [effect,List.length_replicate,narrow hw,ite_true]; omega)
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,p4]
  refine ⟨_,_,rfl,?_,g4,by omega,fun _ => ⟨rooml,roomb⟩⟩
  rw [v4,v3,v2,v1]
  simp only [effect,isa,isc,isl,isb,len,PeBytes.viewed,narrow hw]
  rfl

theorem imports_run (T : Takes I view step good planned iats) (d : DllPlan) (w rva iatRva : Std.U64) (s : S)
    (hs : good (view s)) (o : Bool) (hw : w.val = 4 ∨ w.val = 8) :
    Did view step good (Room planned iats w rva iatRva d)
      (∀ p ∈ d.imports.val.zipIdx, EntryRoom planned iats w rva d p) (visit_imports o I d w rva iats planned s) s
      (written o (d.imports.val.zipIdx.flatMap (importParts w rva d))) := by
  have slice : core.slice.Slice.iter d.imports.deref = ok ⟨d.imports.deref,0⟩ := rfl
  have number (i : core.slice.iter.Iter ImportPlan) : core.iter.traits.iterator.Iterator.enumerate.trait_default
      (core.iter.traits.iterator.IteratorSliceIter ImportPlan) i = ok ⟨i,0#usize⟩ := rfl
  have top : d.imports.val.length ≤ Std.Usize.max := d.imports.property
  have view_ : d.imports.deref.val = d.imports.val := PeBytes.viewed _
  suffices visit_imports o I d w rva iats planned s ⦃ x => match x.1 with
      | .Ok _ => view x.2 = run step (view s) (written o (d.imports.val.zipIdx.flatMap (importParts w rva d))) ∧ good (view x.2) ∧
          ∀ p ∈ d.imports.val.zipIdx, EntryRoom planned iats w rva d p
      | .Err _ => ¬ Room planned iats w rva iatRva d ⦄ by
    obtain ⟨⟨r,s'⟩,go,post⟩ := Straight.result this
    exact ⟨r,s',go,post⟩
  unfold visit_imports visit_imports_loop
  simp only [slice,number,bind_ok]
  refine loop.spec_decr_nat (measure := fun x => d.imports.val.length-x.1.iter.i)
    (inv := fun x => x.1.iter.slice = d.imports.deref ∧ x.1.count.val = x.1.iter.i ∧ x.1.iter.i ≤ d.imports.val.length ∧
      good (view x.2) ∧ view x.2 = run step (view s)
        (written o ((d.imports.val.zipIdx.take x.1.iter.i).flatMap (importParts w rva d))) ∧
      ∀ p ∈ d.imports.val.zipIdx.take x.1.iter.i, EntryRoom planned iats w rva d p)
    _ _ _ ?_ ⟨rfl,rfl,Nat.zero_le _,hs,by cases o <;> rfl,by simp⟩
  rintro ⟨⟨⟨sl,i⟩,n⟩,s1⟩ ⟨same,isn,high,g1,v1,fit⟩
  simp only at same isn high g1 v1 fit
  subst same
  unfold visit_imports_loop.body
  by_cases more : i < d.imports.val.length
  · have more' : i < d.imports.deref.val.length := by rw [view_]; exact more
    obtain ⟨⟨op,⟨it,m⟩⟩,next,isop,isit,ism⟩ := Straight.result
      (core.iter.adapters.enumerate.IteratorEnumerate.next_some_spec
        (core.iter.traits.iterator.IteratorSliceIter ImportPlan) ⟨⟨d.imports.deref,i⟩,n⟩ d.imports.deref.val[i]
        ⟨d.imports.deref,i+1⟩ (by simp [core.slice.iter.IteratorSliceIter.next,more']; rfl)
        (by change n.val+1 ≤ _; omega))
    simp only at isop isit ism
    subst isop isit
    generalize hp : d.imports.deref.val[i] = p at next
    have at_ : d.imports.val[i]? = some p := by
      rw [← hp,← view_]; exact List.getElem?_eq_getElem more'
    have grown : d.imports.val.zipIdx.take (i+1) = d.imports.val.zipIdx.take i ++ [(p,i)] := by
      rw [List.take_add_one,List.getElem?_zipIdx,at_]; simp
    have prod := ImportStore.mul_ok (UScalar.cast .U64 n) w
    rw [PeParts.widen,isn] at prod
    have small := planned_small planned
    simp only [next,bind_ok,uncurry_apply_pair,lift]
    cases h : Std.U64.checked_mul (UScalar.cast .U64 n) w with
    | none =>
      rw [h] at prod
      simp only [h,WP.spec_ok]
      intro h
      have := entry_fits h at_
      simp only at prod
      omega
    | some offset =>
      rw [h] at prod
      obtain ⟨r2,s2,run2,post2⟩ := entry_run T d p i offset w rva iatRva s1 g1 o hw at_ prod
      simp only [h,run2,bind_ok,uncurry_apply_pair]
      cases r2 with
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
        exact post2
      | Ok u =>
        obtain ⟨v2,g2,c2⟩ := post2
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
        cases ord : p.by_ordinal with
        | true =>
          simp only [ite_true,WP.spec_ok]
          refine ⟨⟨trivial,by rw [ism,isn],by omega,g2,?_,by
            rw [grown]; intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · exact fit q hq
            · rw [List.mem_singleton.mp hq]; exact ⟨c2.1,c2.2.1,fun h => by simp [ord] at h⟩⟩,by omega⟩
          rw [grown,List.flatMap_append,written_append,run_append,← v1,v2]
          simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,importParts,nameParts,ord,ite_true]
        | false =>
          obtain ⟨r3,s3,run3,post3⟩ := name_run (w := w) (rva := rva) (iatRva := iatRva) T d p i s2 g2 o at_ ord
          simp only [Bool.false_eq_true,ite_false,run3,bind_ok,uncurry_apply_pair]
          cases r3 with
          | Err e =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
            exact post3
          | Ok u =>
            obtain ⟨v3,g3,c3⟩ := post3
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WP.spec_ok]
            refine ⟨⟨trivial,by rw [ism,isn],by omega,g3,?_,by
              rw [grown]; intro q hq
              rcases List.mem_append.mp hq with hq | hq
              · exact fit q hq
              · rw [List.mem_singleton.mp hq]; exact ⟨c2.1,c2.2.1,fun h => ⟨c2.2.2 h,c3⟩⟩⟩,by omega⟩
            rw [grown,List.flatMap_append,written_append,run_append,← v1,v3,v2,← run_append,← written_append]
            simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,importParts]
  · have more' : ¬ i < d.imports.deref.val.length := by rw [view_]; exact more
    obtain ⟨⟨op,it⟩,next,isop,_⟩ := Straight.result
      (core.iter.adapters.enumerate.IteratorEnumerate.next_none_spec
        (core.iter.traits.iterator.IteratorSliceIter ImportPlan) ⟨⟨d.imports.deref,i⟩,n⟩
        ⟨d.imports.deref,i⟩ (by simp [core.slice.iter.IteratorSliceIter.next,more']))
    subst isop
    simp only [next,bind_ok,uncurry_apply_pair,WP.spec_ok]
    have all : d.imports.val.zipIdx.take i = d.imports.val.zipIdx := List.take_of_length_le (by simp; omega)
    rw [all] at v1 fit
    exact ⟨v1,g1,fit⟩

/-- The parts of every library. -/
def parts (w rva iatRva : Nat) (ds : List DllPlan) : List Part := ds.flatMap (dllParts w rva iatRva)

theorem width_is (t : Idata) : ∃ w : Std.U64, t.entry_width = ok w ∧ (w.val = 4 ∨ w.val = 8) := by
  unfold Idata.entry_width
  cases t.entry
  · exact ⟨_,rfl,.inl (by decide)⟩
  · exact ⟨_,rfl,.inr (by decide)⟩

theorem writes_run (T : Takes I view step good planned iats) (t : Idata) (w rva iatRva : Std.U64) (s : S)
    (hs : good (view s)) (o : Bool) (joint : o = true → iats = planned) (hw : w.val = 4 ∨ w.val = 8)
    (isw : t.entry_width = ok w) :
    Did view step good (∀ d ∈ t.dlls.val, Room planned iats w rva iatRva d)
      (o = true → ∀ d ∈ t.dlls.val, Room planned iats w rva iatRva d)
      (visit_writes o I t rva (iatRva,iats) planned s) s (written o (parts w rva iatRva t.dlls.val)) := by
  have view_ : t.dlls.deref.val = t.dlls.val := PeBytes.viewed _
  have iter : alloc.vec.IntoIteratorSharedVec.into_iter t.dlls = ok ⟨t.dlls.deref,0⟩ := rfl
  suffices visit_writes o I t rva (iatRva,iats) planned s ⦃ x => match x.1 with
      | .Ok _ => view x.2 = run step (view s) (written o (parts w rva iatRva t.dlls.val)) ∧ good (view x.2) ∧
          (o = true → ∀ d ∈ t.dlls.val, Room planned iats w rva iatRva d)
      | .Err _ => ¬ ∀ d ∈ t.dlls.val, Room planned iats w rva iatRva d ⦄ by
    obtain ⟨⟨r,s'⟩,go,post⟩ := Straight.result this
    exact ⟨r,s',go,post⟩
  unfold visit_writes visit_writes_loop
  simp only [uncurry_apply_pair,isw,iter,bind_ok]
  refine loop.spec_decr_nat (measure := fun x => t.dlls.val.length-x.1.i)
    (inv := fun x => x.1.slice = t.dlls.deref ∧ x.1.i ≤ t.dlls.val.length ∧ good (view x.2) ∧
      view x.2 = run step (view s) (written o (parts w rva iatRva (t.dlls.val.take x.1.i))) ∧
      (o = true → ∀ d ∈ t.dlls.val.take x.1.i, Room planned iats w rva iatRva d))
    _ _ _ ?_ ⟨rfl,Nat.zero_le _,hs,by cases o <;> rfl,by simp⟩
  rintro ⟨⟨sl,i⟩,s0⟩ ⟨same,high,g0,v0,fit⟩
  simp only at same high g0 v0 fit
  subst same
  unfold visit_writes_loop.body
  by_cases more : i < t.dlls.val.length
  · have more' : i < t.dlls.deref.val.length := by rw [view_]; exact more
    have next : core.slice.iter.IteratorSliceIter.next ⟨t.dlls.deref,i⟩ =
        ok (some t.dlls.deref.val[i],⟨t.dlls.deref,i+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more']; rfl
    generalize hd : t.dlls.deref.val[i] = d at next
    have at_ : t.dlls.val[i]? = some d := by
      rw [← hd,← view_]; exact List.getElem?_eq_getElem more'
    have mem : d ∈ t.dlls.val := List.mem_of_getElem? at_
    obtain ⟨r1,s1,run1,post1⟩ := row_run T (w := w) d rva iatRva s0 g0 o
    simp only [next,bind_ok,uncurry_apply_pair,run1]
    cases r1 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
      exact fun h => post1 (h d mem)
    | Ok u =>
    obtain ⟨v1,g1,c1⟩ := post1
    obtain ⟨r2,s2,run2,post2⟩ := imports_run T d w rva iatRva s1 g1 o hw
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry_apply_pair,run2]
    cases r2 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
      exact fun h => post2 (h d mem)
    | Ok u =>
    obtain ⟨v2,g2,c2⟩ := post2
    obtain ⟨r3,s3,run3,post3⟩ := ends_run T d w rva iatRva s2 g2 o joint hw
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,uncurry_apply_pair,run3]
    cases r3 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,PeBytes.fails,WP.spec_ok]
      exact fun h => post3 (h d mem)
    | Ok u =>
    obtain ⟨v3,g3,c3⟩ := post3
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,WP.spec_ok]
    refine ⟨⟨trivial,by omega,g3,?_,fun h q hq => ?_⟩,by omega⟩
    rotate_left
    · rw [List.take_add_one,at_] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact fit h q hq
      · rw [Option.toList_some,List.mem_singleton] at hq
        rw [hq]; exact ⟨c1,c2,c3.1,c3.2 h⟩
    rw [List.take_add_one,at_,parts,List.flatMap_append,written_append,run_append,← parts,← v0,v3,v2,v1]
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil,dllParts,written_append,run_append]
  · have more' : ¬ i < t.dlls.deref.val.length := by rw [view_]; exact more
    have next : core.slice.iter.IteratorSliceIter.next ⟨t.dlls.deref,i⟩ = ok (none,⟨t.dlls.deref,i⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more']
    simp only [next,bind_ok,uncurry_apply_pair,WP.spec_ok]
    rw [List.take_of_length_le (by omega)] at v0 fit
    exact ⟨v0,g0,fit⟩

end
#print axioms row_run
#print axioms entry_run
#print axioms name_run

end ImportWrites
