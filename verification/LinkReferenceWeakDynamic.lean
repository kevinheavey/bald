import LinkReferenceSectionNames

/-! Some C startup files test for a dynamic table even in a fixed
executable. Keep the reserved name out of ordinary weak resolution.
After archive selection a fixed image with no PT_DYNAMIC can use zero
without publishing a definition. Static PIE has its own table. -/
namespace LinkReference.WeakDynamic
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

def name : SymbolName := ⟨LinkReserved.ascii "_DYNAMIC",by decide,by decide,by decide⟩
def zero : Assignment := ⟨name,0,none⟩

def missing (opt : LinkOptions) (i : Input) :=
  let k := key name.bytes
  opt.script.isNone && (select i).any (fun o => o.refs.any (fun r => r.weak && r.key == k)) &&
    (lookup i k).isNone && weakOnly i k

def supply (r : Request) (absent : Bool) : Request :=
  {r with options := {r.options with
    definitions := r.options.definitions ++ if absent then [zero] else []}}

def omitted (absent : Bool) (a : Assignment) :=
  absent && a.name.bytes == name.bytes

/-- GNU ld can omit the row. LLD can retain an undefined weak row
or localize a hidden one. Independent local definitions do not
participate in the global lookup. -/
def directory (b : ByteArray) :=
  match readInfoAs 8 2 b with
  | .error _ => false
  | .ok f => f.symbols.all fun s =>
      s.name != name.bytes || (s.binding == 0 && s.sect != 0) ||
        ((s.binding == 2 || (s.binding == 0 && s.other == 2)) &&
          s.sect == 0 && s.value == 0 && s.size == 0)

def check (v : SectionBounds.View) (absent : Bool) :=
  match v with
  | .audit b false => !absent || directory b
  | _ => true

theorem eligible {opt : LinkOptions} {i : Input} (ok : missing opt i) :
    opt.script = none ∧ ⟨key name.bytes,true⟩ ∈ (select i).flatMap Object.refs ∧
    lookup i (key name.bytes) = none ∧ weakOnly i (key name.bytes) := by
  simp only [missing,Bool.and_eq_true,Option.isNone_iff_eq_none,List.any_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨script,o,mem,r,row,weak,same⟩,none⟩,only⟩ := ok
  refine ⟨script,List.mem_flatMap.mpr ⟨o,mem,?_⟩,none,only⟩
  rw [← same,← weak]
  exact row

theorem undefined {b : ByteArray} (ok : check (.audit b false) true) :
    ∃ f, readInfoAs 8 2 b = .ok f ∧
      ∀ a ∈ f.symbols, a.name = name.bytes → (a.binding ≠ 0 ∨ a.sect = 0) →
        (a.binding = 2 ∨ a.binding = 0 ∧ a.other = 2) ∧ a.sect = 0 ∧ a.value = 0 ∧ a.size = 0 := by
  change directory b = true at ok
  unfold directory at ok
  split at ok <;> try contradiction
  rename_i f found
  refine ⟨f,found,?_⟩
  intro a mem named global
  obtain ⟨idx,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  have row := Array.all_eq_true.mp ok idx lt
  rcases global with external | undef
  · simpa [named,external,and_assoc] using row
  · simpa [named,undef,and_assoc] using row

end LinkReference.WeakDynamic
