import RelocScanX8664
import Straight

/-! What the scan notes about a symbol that the loader binds. A filter leaves out repeats, and never anything else. -/
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
namespace Imports
variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Id := bald_input_types.GlobalId

/-- The number of a kind, as Rust orders them. -/
def number : ImportKind → Nat
  | .WeakCodeZero => 0 | .Direct => 1 | .Got => 2 | .Tls => 3 | .PltCall => 4 | .AbsRef => 5
  | .Size => 6 | .TextWord => 7 | .NotextDirect => 8 | .PltAddress => 9

theorem number_small (k : ImportKind) : number k < 16 := by cases k <;> decide
theorem number_inj {k l : ImportKind} (h : number k = number l) : k = l := by
  cases k <;> cases l <;> first | rfl | exact absurd h (by decide)

/-- What the filter keeps in a slot stands for an import that is already listed. -/
def Honest (d : Demands) : Prop := ∀ keys, d.filter = some keys → ∀ x ∈ keys.val, ∀ (g : Id) k,
  x.val = g.val * 16 + number k → (g,k) ∈ d.imports.val

/-- `b` lists what `a` does and these kinds for one symbol, and is `a` otherwise. -/
structure Adds (g : Id) (ks : List ImportKind) (a b : Demands) : Prop where
  honest : Honest b
  listed : ∀ x, x ∈ b.imports.val ↔ x ∈ a.imports.val ∨ x.1 = g ∧ x.2 ∈ ks
  rest : b = {a with imports := b.imports, filter := b.filter}
  grown : b.imports.val.length ≤ a.imports.val.length + ks.length

theorem Adds.none {a : Demands} (h : Honest a) (g : Id) : Adds g [] a a := ⟨h,by simp,rfl,by simp⟩

theorem Adds.trans {g : Id} {ks ls : List ImportKind} {a b c : Demands} (x : Adds g ks a b) (y : Adds g ls b c) :
    Adds g (ks++ls) a c := by
  refine ⟨y.honest,?_,?_,?_⟩
  · intro z
    rw [y.listed,x.listed]
    simp only [List.mem_append]
    tauto
  · have := y.rest
    rw [x.rest] at this
    exact this
  · have := x.grown
    have := y.grown
    simp only [List.length_append]
    omega

/-- The filter's key for an import, and what it answers. -/
theorem seen (keys : bald_reloc_scan.import_filter.ImportKeys) (g : Id) (k : ImportKind) :
    ∃ (key : Std.U64) (slot : Std.Usize), key.val = g.val * 16 + number k ∧ slot.val < 128 ∧
      bald_reloc_scan.import_filter.ImportKeys.seen_or_insert keys g k =
        bald_reloc_scan.import_filter.ImportKeys.insert_at keys slot key := by
  have disc : IScalar.hcast .U64 (Aeneas.Std.Discriminant.read_discriminant k : Std.Isize) = (⟨BitVec.ofNat 64 (number k)⟩ : Std.U64) := by
    apply UScalar.eq_of_val_eq
    cases k <;> simp [Discriminant.read_discriminant,ImportKind.read_discriminant,number,IScalar.hcast_val_eq] <;> rfl
  have low := number_small k
  have high : g.val < 2^32 := g.hBounds
  let key : Std.U64 := ⟨(core.convert.num.FromU64U32.from g : Std.U64).bv <<< 4 ||| BitVec.ofNat 64 (number k)⟩
  refine ⟨key,UScalar.cast .Usize (⟨(core.num.U64.wrapping_mul key 11400714819323198485#u64).bv >>> 57⟩ : Std.U64),?_,?_,?_⟩
  · change ((core.convert.num.FromU64U32.from g : Std.U64).bv <<< 4 ||| BitVec.ofNat 64 (number k)).toNat = _
    have v : (core.convert.num.FromU64U32.from g : Std.U64).bv.toNat = g.val := by
      change (core.convert.num.FromU64U32.from g : Std.U64).val = _
      change (g.bv.setWidth 64).toNat = g.bv.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (Nat.lt_trans high (by decide))
    rw [BitVec.toNat_or,BitVec.toNat_shiftLeft,v,BitVec.toNat_ofNat,Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega),← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt low,Nat.shiftLeft_eq]
  · have small : ∀ x : BitVec 64, (x >>> 57).toNat < 128 := by intro x; rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; omega
    rw [UScalar.cast_val_eq]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (small _)
  · unfold bald_reloc_scan.import_filter.ImportKeys.seen_or_insert
    straight [bald_input_types.GlobalId.get,disc]

/-- One note. -/
theorem import_adds (a : Demands) (h : Honest a) (room : a.imports.val.length < Std.Usize.max) (g : Id) (k : ImportKind) :
    ∃ b, Demands.import a g k = ok b ∧ Adds g [k] a b := by
  have pushed := Straight.result (alloc.vec.Vec.push_spec a.imports (g,k) (by scalar_tac))
  obtain ⟨v,push,is⟩ := pushed
  unfold Demands.import
  simp only [bald_reloc_scan.import_filter.ImportFilter.keys,core.option.Option.as_mut,lift,bind_ok,bind_tc_ok]
  cases f : a.filter with
  | none =>
    simp only [uncurry,push,bind_ok,bind_tc_ok]
    refine ⟨_,rfl,?_,?_,?_,?_⟩
    · intro keys has; simp at has
    · intro x; simp only [is,List.mem_append,List.mem_singleton]; rw [Prod.ext_iff]
    · simp [f]
    · simp [is]
  | some keys =>
    obtain ⟨key,slot,vk,vs,run⟩ := seen keys g k
    have size : keys.val.length = 128 := keys.property
    simp only [uncurry,bind_ok,bind_tc_ok,run,bald_reloc_scan.import_filter.ImportKeys.insert_at]
    have read : Array.index_usize keys slot = ok keys.val[slot.val] := by
      simp [Array.index_usize,size,vs]
    simp only [read,bind_ok,bind_tc_ok]
    split
    · rename_i same
      simp only [bind_ok,bind_tc_ok,ite_true]
      refine ⟨_,rfl,?_,?_,?_,?_⟩
      · intro ks has; simp at has; subst has; exact h keys f
      · intro x
        have old := h keys f _ (List.getElem_mem (by omega : slot.val < keys.val.length)) g k (by rw [same]; exact vk)
        constructor
        · exact Or.inl
        · rintro (m|⟨rfl,m⟩)
          · exact m
          · simp only [List.mem_singleton] at m; rw [← m] at old; exact old
      · simp [f]
      · simp
    · obtain ⟨ks,upd,iu⟩ := Straight.result (Array.update_spec keys slot key (by simpa [size] using vs))
      simp only [upd,push,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]
      refine ⟨_,rfl,?_,?_,?_,?_⟩
      · intro ks' has x mem g' k' vx
        simp at has; subst has
        subst iu
        simp only [is]
        rcases List.mem_or_eq_of_mem_set (by simpa using mem) with m | m
        · exact List.mem_append_left _ (h keys f x m g' k' vx)
        · subst m
          rw [vk] at vx
          have := number_small k; have := number_small k'
          have gs : g = g' := UScalar.eq_of_val_eq (by omega)
          have ksame := number_inj (k := k) (l := k') (by omega)
          subst gs; subst ksame
          simp
      · intro x; simp only [is,List.mem_append,List.mem_singleton]; rw [Prod.ext_iff]
      · simp [f]
      · simp [is]

#print axioms import_adds
end Imports
