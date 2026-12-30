import MachoPointerSpots
import MachoLinkRelocRecord
import MachoLinkExported
import MachoOctets

/-! What each pointer needs from dyld, by the names that Bald has given a meaning. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open PartialLoop ParFold
open MachoPointerFound hiding Row
open MachoLink.Read (Row)
open MachoLink.Reloc (Record)
open MachoLink.Bald (Selected Sense)
open MachoOctets (octets)
namespace MachoPointerNeeds
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

abbrev Info := bald_macho_types.RelocationInfo
abbrev Entry := bald_macho_types.Nlist64

/-- A relocation record as `Record.decode` reads it. -/
def record (r : Info) : Record :=
  ⟨r.r_address.val.toNat,r.r_info.val % 2^24,r.r_info.val/2^24 % 2 == 1,r.r_info.val/2^25 % 4,r.r_info.val/2^27 % 2 == 1,r.r_info.val/2^28⟩

def nameOf (s : Slice Std.U8) : String := MachoLink.Image.letters (octets s.val)

/-- A row of a symbol table. -/
def rowOf (s : Slice Std.U8) (y : Entry) : Row := ⟨nameOf s,y.n_type.val,y.n_sect.val,y.n_desc.val,y.n_value.val,none⟩

theorem extern_is (r : Info) : bald_macho_types.RelocationInfo.is_extern r = ok (record r).external := by
  obtain ⟨b,run,is⟩ : ∃ b, bald_macho_types.RelocationInfo.is_extern r = ok b ∧ b = (((r.r_info.bv >>> 27) &&& 1#32) != 0#32) :=
    ⟨_,by straight [bald_macho_types.RelocationInfo.is_extern],by
      rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv_bv_eq]; rfl⟩
  rw [run,is]
  have value : ((r.r_info.bv >>> 27) &&& 1#32).toNat = r.r_info.val/2^27 % 2 := by
    rw [BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,show (1#32).toNat = 2^1-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    rfl
  congr 1
  rw [Bool.eq_iff_iff,bne_iff_ne,ne_eq,← BitVec.toNat_inj,value]
  simp only [record,beq_iff_eq,BitVec.toNat_ofNat,Nat.zero_mod]
  omega

theorem number_is (r : Info) : ∃ k : Std.U32, bald_macho_types.RelocationInfo.symbolnum r = ok k ∧ k.val = (record r).number := by
  refine ⟨_,rfl,?_⟩
  rw [UScalar.val_and,show (16777215#u32 : Std.U32).val = 2^24-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  rfl

private theorem same_ {t} (x y : UScalar t) : (x != y) = (x.val != y.val) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv]

theorem ext_is (s) (y : Entry) : bald_macho_types.Nlist64.is_ext y = ok (rowOf s y).external := by
  simp only [bald_macho_types.Nlist64.is_ext,lift,bind_ok,Row.external,rowOf,same_,UScalar.val_and,bald_macho_types.N_EXT]
  rfl
theorem absolute_is (s) (y : Entry) : bald_macho_types.Nlist64.is_absolute y = ok (decide ((rowOf s y).kind = 2)) := by
  simp only [bald_macho_types.Nlist64.is_absolute,bald_macho_types.Nlist64.n_type_field,lift,bind_ok,Row.kind,rowOf,UScalar.eq_equiv,UScalar.val_and,
    bald_macho_types.N_TYPE,bald_macho_types.N_ABS]
  rfl
theorem defined_is (s) (y : Entry) : bald_macho_types.Nlist64.is_defined_sect y = ok (decide ((rowOf s y).kind = 0xe)) := by
  simp only [bald_macho_types.Nlist64.is_defined_sect,bald_macho_types.Nlist64.n_type_field,lift,bind_ok,Row.kind,rowOf,UScalar.eq_equiv,UScalar.val_and,
    bald_macho_types.N_TYPE,bald_macho_types.N_SECT]
  rfl
theorem weak_is (s) (y : Entry) : bald_macho_types.Nlist64.is_weak_def y = ok (rowOf s y).weak := by
  simp only [bald_macho_types.Nlist64.is_weak_def,defined_is s,bind_ok,lift]
  by_cases kind : (rowOf s y).kind = 0xe
  · simp only [kind,decide_true,ite_true,Row.weak,beq_self_eq_true,Bool.true_and,same_,UScalar.val_and,bald_macho_types.N_WEAK_DEF]
    rfl
  · have : ((rowOf s y).kind == 0xe) = false := by simpa using kind
    simp only [Row.weak,this,kind,decide_false,Bool.false_eq_true,ite_false,Bool.false_and]

/-- **What Bald's tables have for symbol `k` of object `o`**, whose entry is `y`. `shared` says which definitions of this image others may replace,
and `final` what an alias stands for in the end. Only names that others may see have an entry. -/
structure Named (input : PointerInputs) (x : Selected) (shared : String → Bool) (final : String → String) (o : Std.Usize) (k : Std.U32)
    (obj : bald_macho_input.MachoObject) (y : Entry) (s : Slice Std.U8) : Prop where
  object : input.objects.val[o.val]? = some obj
  symbol : obj.symbols.val[k.val]? = some y
  called : bald_macho_input.MachoObject.sym_name obj y = ok s
  local_ : (rowOf s y).external = false → (rowOf s y).kind = 2 ∨ (rowOf s y).kind = 0xe
  definition : (rowOf s y).external = true → ∀ i n, bald_macho_ids.ObjectId.from_usize_unchecked o = ok i →
    bald_macho_names.ObjectNames.get input.object_names ⟨i,k⟩ = ok n → ∃ d g,
      bald_macho_name_map.NameMap.get input.globals n = ok d ∧ bald_macho_name_map.NameMap.get input.imports n = ok g ∧
      bald_macho_name_map.NameSet.contains input.weak_defs n = ok (shared (nameOf s)) ∧
      ((∃ v, d = some (.Absolute v)) ↔ ∃ v, x.names (nameOf s) = some (.number v)) ∧ (g.isSome = true ↔ ∃ p, x.names (nameOf s) = some (.import_ p)) ∧
      (g.isSome = true → ∃ c, bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names n = ok c ∧ nameOf c = final (nameOf s))
  /-- A number is the only definition of its name, and so is a strong definition. No other image has a name that this one defines. -/
  number : (rowOf s y).external = true → (rowOf s y).kind = 2 → ∃ v, x.names (nameOf s) = some (.number v)
  strong : (rowOf s y).external = true → (rowOf s y).kind = 0xe → (rowOf s y).weak = false → ∀ v, x.names (nameOf s) ≠ some (.number v)
  own : (rowOf s y).external = true → (rowOf s y).kind = 0xe → ∀ p, x.names (nameOf s) ≠ some (.import_ p)

/-- What a pointer to a symbol needs. -/
def Needs (input : PointerInputs) (x : Selected) (shared : String → Bool) (final : String → String) (r : Row) : Need → Prop
  | .Constant => if r.external then ∃ v, x.names r.name = some (.number v) else r.kind = 2
  | .Import n g => r.external = true ∧ (∃ p, x.names r.name = some (.import_ p)) ∧ bald_macho_name_map.NameMap.get input.imports n = ok (some g) ∧
      ∃ c, bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index input.names n = ok c ∧ nameOf c = final r.name
  | .Shared => r.external = true ∧ (∀ v, x.names r.name ≠ some (.number v)) ∧ (∀ p, x.names r.name ≠ some (.import_ p)) ∧ shared r.name = true
  | .Own => if r.external then (∀ v, x.names r.name ≠ some (.number v)) ∧ (∀ p, x.names r.name ≠ some (.import_ p)) ∧ shared r.name = false
      else r.kind ≠ 2

/-- A record that names a section is for an address of this image. -/
theorem need_section {input : PointerInputs} {o : Std.Usize} {r : Info} {asks} (ext : (record r).external = false) (run : need input o r = ok asks) :
    asks = .Own := by
  unfold need at run
  simp only [extern_is,ext,bind_ok,Bool.false_eq_true,ite_false] at run
  exact (same run).symm

/-- **What Bald thinks a pointer to a symbol needs** is right. -/
theorem need_symbol {input : PointerInputs} {x : Selected} {shared : String → Bool} {final : String → String} {o : Std.Usize} {k : Std.U32} {obj y s} {r : Info} {asks}
    (h : Named input x shared final o k obj y s) (ext : (record r).external = true) (num : bald_macho_types.RelocationInfo.symbolnum r = ok k)
    (run : need input o r = ok asks) : Needs input x shared final (rowOf s y) asks := by
  have at_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_types.Nlist64) obj.symbols (UScalar.cast .Usize k) = ok y := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
    have w : (UScalar.cast .Usize k : Std.Usize).val = k.val := by rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]; scalar_tac
    rw [show obj.symbols.slice[(UScalar.cast .Usize k : Std.Usize)]? = some y from by have := h.symbol; rw [← w] at this; exact this]
  have object : Slice.index_usize input.objects o = ok obj := by simp only [Slice.index_usize,Slice.getElem?_Usize_eq,h.object]
  unfold need at run
  simp only [extern_is,ext,bind_ok,ite_true,num,bald_macho_ids.SymbolId.from_raw,bald_macho_ids.SymbolId.from_u32,object,bald_macho_ids.SymbolId.index,at_] at run
  obtain ⟨i,made,run⟩ := bound run
  obtain ⟨_,new,run⟩ := bound run
  cases same new
  obtain ⟨n,named,run⟩ := bound run
  simp only [ext_is s,absolute_is s,defined_is s,weak_is s,bind_ok] at run
  have name_ : (rowOf s y).name = nameOf s := rfl
  cases e : (rowOf s y).external with
  | false =>
    rcases h.local_ e with kind | kind
    · simp only [kind,decide_true,ite_true] at run
      cases same run
      simp [Needs,e,kind]
    · have two : (rowOf s y).kind ≠ 2 := by omega
      obtain rfl : Need.Own = asks := by
        simp only [kind,e,decide_true,ite_true,Bool.false_eq_true,ite_false,show decide ((0xe : Nat) = 2) = false from rfl] at run
        split at run <;> exact same run
      simp [Needs,e,two]
  | true =>
    obtain ⟨d,g,hd,hg,hw,num_,imp,names⟩ := h.definition e i n made named
    simp only [hd,hg,hw,bind_ok,e,ite_true] at run
    by_cases two : (rowOf s y).kind = 2
    · simp only [two,decide_true,ite_true] at run
      cases same run
      simpa [Needs,e,name_] using h.number e two
    simp only [two,decide_false,Bool.false_eq_true,ite_false] at run
    -- A name that isn't a number, and needn't be looked for elsewhere.
    have own (no : ∀ v, x.names (nameOf s) ≠ some (.number v)) (none_ : ∀ p, x.names (nameOf s) ≠ some (.import_ p))
        (h : (if shared (nameOf s) = true then ok Need.Shared else ok Need.Own) = ok asks) : Needs input x shared final (rowOf s y) asks := by
      cases sh : shared (nameOf s) <;> rw [sh] at h <;> cases same h <;> simp [Needs,e,name_,no,none_,sh]
    have elsewhere (no : ∀ v, x.names (nameOf s) ≠ some (.number v)) (h : (match (generalizing := false) g with
        | none => if shared (nameOf s) = true then ok Need.Shared else ok Need.Own
        | some ordinal => ok (Need.Import n ordinal)) = ok asks) : Needs input x shared final (rowOf s y) asks := by
      cases g with
      | none => exact own no (fun p is => by simpa using imp.mpr ⟨p,is⟩) h
      | some g => cases same h; exact ⟨e,imp.mp rfl,hg,names rfl⟩
    have no (h : ∀ v, d ≠ some (.Absolute v)) (v) (is : x.names (nameOf s) = some (.number v)) : False := by
      obtain ⟨v,is⟩ := num_.mpr ⟨v,is⟩
      exact h v is
    have const (v) (is : d = some (.Absolute v)) (h : Need.Constant = asks) : Needs input x shared final (rowOf s y) asks := by
      rw [← h]
      simpa [Needs,e,name_] using num_.mp ⟨v,is⟩
    by_cases sect : (rowOf s y).kind = 0xe
    · have none_ := h.own e sect
      simp only [sect,decide_true,ite_true] at run
      cases w : (rowOf s y).weak with
      | false =>
        simp only [w,Bool.false_eq_true,ite_false] at run
        exact own (h.strong e sect w) none_ run
      | true =>
        simp only [w,ite_true] at run
        rcases d with _ | (_ | _ | v)
        all_goals simp only [bind_ok,Bool.false_eq_true,ite_false,ite_true] at run
        · exact own (no (by simp)) none_ run
        · exact own (no (by simp)) none_ run
        · exact own (no (by simp)) none_ run
        · exact const v rfl (same run)
    · simp only [sect,decide_false,Bool.false_eq_true,ite_false] at run
      rcases d with _ | (_ | _ | v)
      all_goals simp only [bind_ok,Bool.false_eq_true,ite_false,ite_true] at run
      · exact elsewhere (no (by simp)) run
      · exact elsewhere (no (by simp)) run
      · exact elsewhere (no (by simp)) run
      · exact const v rfl (same run)
#print axioms need_symbol
end MachoPointerNeeds
