import SystemLinkAudit

namespace SystemLink.Compare

/-- Without an access that supplies the module base, executable code can
still contain DTPOFF fields. Infer one origin for the entire input section.
Undo the addend and the symbol's offset in its input section first. A
block-relative field then gives the input section's offset in PT_TLS,
whereas a TP-relative one gives a negative distance. This only picks the
origin to try. Every field must still reach its selected definition. -/
def standaloneBlock (v : View) (b : ByteArray) (link : Linkage) (base file : Nat) (d : Contribution) : Option Nat := do
  guard d.code
  let r ← d.relocs.find? fun r => (r.code == 17 || r.code == 21) && (link.place (link.key file r.symbol) matches .inside ..)
  let .inside _ _ off := link.place (link.key file r.symbol) | none
  let (start,_,size,_) ← v.template
  let width := if r.code == 17 then 8 else 4
  let p ← v.offset b (base+r.offset) width
  let value := CoreLink.signed width (Relr.Elf.number b p width)
  guard ((value-r.addend-off) % 2^64 < (size : Int))
  return start

end SystemLink.Compare
