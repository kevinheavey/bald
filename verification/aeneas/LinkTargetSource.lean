import LinkTargetLookup
import LinkTargetWeak
import LinkReferenceRefines

/-! Refine the *inputs* of the replacement resolver. Its returned Target
does not appear in the hypotheses. The two translations use separate
Rust crate roots, so copy every field at the boundary. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout
namespace LinkReference.Binding
open bald_elf_replace_resolve
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def exportTarget (t : Target) : _root_.bald_elf_replace_reloc.Target :=
  ⟨t.address,t.size,t.absolute,t.got,t.import,t.canonical,t.weak_undefined,t.function,t.relaxable,
    t.gnu_hidden,t.gnu_localized,t.body,t.pointer⟩

def IsOrdinaryName (key : Bytes) : Prop :=
  bald_elf_reserved_symbols.is_linker_defined key = ok false ∧
  LinkReserved.special (key.val.map UScalar.val) = false

theorem weak_zero {q : Query} {s : Sym} (sym : External s) (empty : Empty q)
    (weak : bindOf s = 2#u8) (undef : s.shndx = 0#u32) (allowed : IsOrdinaryName q.key) :
    q.run s = ok (.Ok zero) := by
  rw [fallback sym empty,weakResult,ite_eq_left ⟨weak,undef⟩]
  simp [allowed.1,allowed.2]

theorem reserved_missing {q : Query} {s : Sym} (sym : External s) (empty : Empty q)
    (weak : bindOf s = 2#u8) (undef : s.shndx = 0#u32)
    {reserved : Bool} (check : bald_elf_reserved_symbols.is_linker_defined q.key = ok reserved)
    (reject : reserved ∨ LinkReserved.special (q.key.val.map UScalar.val)) : q.run s = ok (.Err .Missing) := by
  rw [fallback sym empty,weakResult,ite_eq_left ⟨weak,undef⟩,check,bind_ok]
  simp [reject]

/-- Conditions on the symbol, section address array and immutable lookups.
The pinned case permits an arbitrary previous image definition. -/
inductive Source (q : Query) (s : Sym) (l : Layout) : Option Defn → Prop
  | absolute (d : Defn) (abs : s.shndx = 65521#u32) (val : s.value.val = target l d)
      (size : s.size.val = d.size) : Source q s l (some d)
  | sectionBase (d : Defn) (sym : Ordinary s)
      (here : bindOf s = 0#u8 ∨ tag s = 3#u8) (base : Std.U64)
      (found : q.bases.val[s.shndx.val]? = some (some base))
      (addr : base.val = (atId l d.sectionId).address) (value : s.value.val = d.value)
      (fits : target l d < 2^64) (size : s.size.val = d.size) : Source q s l (some d)
  | changed (d : Defn) (sym : External s)
      (preempt : q.imports.preemptible q.context.imports q.key = ok none)
      (p : Pinned) (own : q.changed.named q.context.changed q.key = ok (some p))
      (old : Option Sym) (image : q.globals.named q.context.globals q.key = ok old)
      (addr : p.address.val = target l d) (size : p.size.val = d.size) : Source q s l (some d)
  | retained (d : Defn) (sym : External s)
      (preempt : q.imports.preemptible q.context.imports q.key = ok none)
      (own : q.changed.named q.context.changed q.key = ok none)
      (g : Sym) (image : q.globals.named q.context.globals q.key = ok (some g))
      (bound : Within q) (normal : tag g ≠ 10#u8)
      (addr : g.value.val = target l d) (size : g.size.val = d.size) : Source q s l (some d)
  | missing (sym : External s) (empty : Empty q) (weak : bindOf s = 2#u8)
      (undef : s.shndx = 0#u32) (allowed : IsOrdinaryName q.key) : Source q s l none

theorem resolve {q : Query} {s : Sym} {l : Layout} {winner : Option Defn}
    (src : Source q s l winner) :
    ∃ t, q.run s = ok (.Ok t) ∧ t.import = none ∧ t.weak_undefined = winner.isNone ∧
      t.address.val = (winner.map (target l)).getD 0 ∧ t.size.val = (winner.map Defn.size).getD 0 := by
  cases src with
  | absolute d abs val size => exact ⟨_,absolute abs,rfl,rfl,val,size⟩
  | sectionBase d sym here base found addr value fits size =>
    let a : Std.U64 := ⟨BitVec.ofNatLT (target l d) fits⟩
    have sum : a.val = base.val + s.value.val := by rw [addr,value]; rfl
    exact ⟨_,placed sym here found sum,rfl,rfl,rfl,size⟩
  | changed d sym preempt p own old image addr size =>
    exact ⟨_,pinned sym preempt own image,rfl,rfl,addr,size⟩
  | retained d sym preempt own g image bound normal addr size =>
    exact ⟨_,retained sym preempt own image bound normal,rfl,rfl,addr,size⟩
  | missing sym empty weak undef allowed =>
    refine ⟨_,weak_zero sym empty weak undef allowed,rfl,rfl,?_,?_⟩ <;> simp [zero]

theorem selected_value {q : Query} {s : Sym} {l : Layout} {winner : Option Defn}
    (src : Source q s l winner) (k : Kind) :
    ∃ t, q.run s = ok (.Ok t) ∧
      ((exportTarget t).weak_undefined → (exportTarget t).address.val = 0) ∧
      (exportTarget t).import = none ∧
      (LinkRepair.Extracted.operandValue k (exportTarget t)).val =
        (winner.map (targetFor l k)).getD 0 := by
  obtain ⟨t,h,plain,weak,address,size⟩ := resolve src
  refine ⟨t,h,?_,plain,?_⟩
  · change t.weak_undefined → t.address.val = 0
    rw [weak,address]
    cases winner <;> simp
  · unfold LinkRepair.Extracted.operandValue targetFor
    split
    · exact size
    · exact address

end LinkReference.Binding
