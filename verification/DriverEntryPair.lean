import DriverEntrySymbol

/-! A check on an already written ELF64 file. The selected global has a
regular definition, so neither missing-name branch of Case.enters applies.
No trace of header stores is needed when the bytes are available. -/
namespace DriverEntryPair
open SystemLink SystemLink.Meaning DriverEntrySymbol

/-- The actual winner and its input row, before looking at the output. -/
structure Start (p : Selection) (k : Key) (g j n off : Nat) : Prop where
  entry : p.options.entry.getD "_start" = "_start"
  lookup : p.link.source.index["_start"]? = some k
  global : p.link.isGlobal k = true
  name : p.link.source.globals[k]!.name = "_start"
  owner : p.link.source.globals[k]!.owner = .regular g j
  strong : Strong p g j
  location : p.link.source.files[g]!.symbols[j]!.location = .inside n
  value : p.link.source.files[g]!.symbols[j]!.value = off

variable {p : Selection} {k : Key} {g j n off : Nat} {w : Places} {f : File} {b : ByteArray}

theorem Start.place (s : Start p k g j n off) : p.link.place k = .inside g n off := by
  simp [Linkage.place,Linkage.definition,s.global,s.owner,s.location,s.value]

/-- The same test handles absent placement and corrupted fields. -/
theorem decoded (s : Start p k g j n off) (ok : File.open b w.startup = .ok f) :
    (Case.mk p w f).enters = true ↔
      (w.base[(g,n)]?).map (· + off) = some (Relr.Elf.number b 24 8) := by
  have read := (opened ok).2
  simp [Case.enters,Case.link,Case.options,s.entry,s.lookup,Case.place,s.place,
    Case.begins,Case.home,Case.view,read]

theorem placed (s : Start p k g j n off) (ok : File.open b w.startup = .ok f)
    {base : Nat} (at_ : w.base[(g,n)]? = some base) :
    (Case.mk p w f).enters = true ↔ Relr.Elf.number b 24 8 = base + off := by
  rw [decoded s ok,at_,Option.map_some,Option.some.injEq,eq_comm]

#print axioms decoded
#print axioms placed
end DriverEntryPair
