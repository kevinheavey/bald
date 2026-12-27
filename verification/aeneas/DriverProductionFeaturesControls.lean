import DriverProductionFeatures
import ObjectModel
import ParseSymbolErrors

/-! Kernel controls on the translated validation and publication path.
The test cases differ only in the indicated ELF fields. -/
open Aeneas Aeneas.Std Result bald_input_parse
namespace LinkReference.Equivalence.DriverProductionFeatures.Controls
open bald_input_parse.bald_elf_abi (Sym)
open bald_input_parse.bald_input_parse_tables
open bald_input_parse.bald_input_facts.symbol_features

private def rules : SymbolRules where
  first_global := 1#usize
  strtab := Slice.from [0#u8,120#u8,0#u8] (by simp; scalar_tac)
  shndx_ext := Slice.from [] (by simp)
  sections := 2#usize
  machine := 62#u16
  merge_sections := Slice.from [] (by simp)

private def row (info : Std.U8) (index : Std.U16) : Sym :=
  ⟨1#u32,info,0#u8,index,0#u64,0#u64⟩

section
variable {σ : Type} [bald_input_parse.Foreign σ] [bald_input_parse.Calls σ]

private def checkRow (i : Std.Usize) (s : Sym) (f : SymbolFacts) : Result SymbolFacts := do
  let (r,next) ← SymbolRules.check (σ := σ) false rules (toStr "x.o") i s f
  match r with
  | .Ok _ => ok next
  | .Err _ => fail .panic

private def published (x y : Sym) : Result Bool := do
  let f ← SymbolFacts.Insts.CoreDefaultDefault.default
  let g ← checkRow (σ := σ) 1#usize x {f with merge_symbol := true}
  let h ← checkRow (σ := σ) 2#usize y g
  let tls ← SymbolFeatures.with_tls_sections h.features true
  let both ← SymbolFeatures.with_purecode_sections tls true
  SymbolFeatures.observed_ifunc both

private def valid (i : Std.Usize) (x : Sym) :=
  ¬ Faulty rules.strtab rules.shndx_ext rules.first_global.val rules.sections.val i.val x

private theorem checkedRow [Quiet σ] (i : Std.Usize) (x : Sym) (f : SymbolFacts) (good : valid i x) :
    ∃ g, checkRow (σ := σ) i x f = ok g ∧ hasIfunc g.features = (hasIfunc f.features || resolver x) := by
  obtain ⟨⟨r,g⟩,run⟩ := check_returns (σ := σ) (r := rules) (nm := toStr "x.o") (i := i) (s := x) (f := f)
  cases r with
  | Err _ => exact (good (check_refuses run)).elim
  | Ok _ => exact ⟨g,by simp [checkRow,run],check run⟩

end

private theorem published_exact (x y : Sym) (first : valid 1#usize x) (second : valid 2#usize y) :
    published (σ := Sample.World) x y = ok (resolver x || resolver y) := by
  have := Sample.quiet
  obtain ⟨f,init⟩ := facts_default_returns
  have zero := initial init
  obtain ⟨g,one,a⟩ := checkedRow (σ := Sample.World) _ _ {f with merge_symbol := true} first
  obtain ⟨h,two,b⟩ := checkedRow (σ := Sample.World) _ _ g second
  obtain ⟨tls,t⟩ := SymbolFeatures_with_tls_sections_returns h.features true
  obtain ⟨both,q⟩ := SymbolFeatures_with_purecode_sections_returns tls true
  simp only [published,init,Aeneas.Std.bind_ok,one,two,t,q,observed_ifunc,pure_kept q,tls_kept t,
    b,a,zero,Bool.false_or]

/-- Two identical strong definitions pass this part of the reader. -/
theorem duplicate : published (σ := Sample.World) (row 0x12#u8 1#u16) (row 0x12#u8 1#u16) = ok false := by
  rw [published_exact] <;> simp [valid,Faulty,rules,row,resolver]

/-- Weak binding and type four are the inclusive upper bounds. -/
theorem loose : published (σ := Sample.World) (row 0x24#u8 0#u16) (row 0x24#u8 0#u16) = ok false := by
  rw [published_exact] <;> simp [valid,Faulty,rules,row,resolver]

/-- The IFUNC is undefined. It is still observed, in either position. -/
theorem resolver_seen :
    published (σ := Sample.World) (row 0x24#u8 0#u16) (row 0x2a#u8 0#u16) = ok true ∧
    published (σ := Sample.World) (row 0x2a#u8 0#u16) (row 0x24#u8 0#u16) = ok true := by
  constructor <;> rw [published_exact] <;> simp [valid,Faulty,rules,row,resolver]

/-- The GNU check permits a local row at index zero and observes its
type even there. A nonzero IFUNC type in that slot violates regularity. -/
theorem slot_zero (f : SymbolFacts) :
    ∃ g, checkRow (σ := Sample.World) 0#usize ⟨0#u32,10#u8,0#u8,0#u16,0#u64,0#u64⟩ f = ok g ∧
      hasIfunc g.features = true := by
  have := Sample.quiet
  let x : Sym := ⟨0#u32,10#u8,0#u8,0#u16,0#u64,0#u64⟩
  obtain ⟨g,run,bit⟩ := checkedRow (σ := Sample.World) 0#usize x f (by simp [valid,Faulty,rules,x])
  exact ⟨g,run,by simp [bit,resolver,x]⟩

/-- TLS, COMMON, a large value and GNU unique binding all set other bits.
In particular a binding of ten is distinct from a type of ten. -/
theorem unrelated :
    published (σ := Sample.World) {row 0xa6#u8 0xfff2#u16 with st_value := 0xffffffff#u64} (row 0x15#u8 1#u16) =
      ok false := by
  rw [published_exact] <;> simp [valid,Faulty,rules,row,resolver]

#print axioms duplicate
#print axioms loose
#print axioms resolver_seen
#print axioms slot_zero
#print axioms unrelated
end LinkReference.Equivalence.DriverProductionFeatures.Controls
