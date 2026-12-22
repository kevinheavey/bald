import LinkReferenceDynamicRuntimeFixed

/-! PC-relative references to RTTI supplied by libstdc++ can be an
address of a COPY destination or a load from an imported GOT slot.
Check the same symbol, version and destination register in both cases. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.Mixed (Image)
open Relr.Dynamic.Runtime (Record permission)
open Relr.Store (read)
open TlsCompare (initial)

/-- COPY reserves the complete runtime object. In addition to the
fundamental types, std::exception has a header and the other supported
standard exceptions have one extra base pointer. -/
def typeSize (name : Name) :=
  ((Cxx.builtins.lookup name).map Prod.snd).getD (if name == ascii "_ZTISt9exception" then 16 else 24)

def Copy (o : Image) (rs : List Record) (name : Name) (addr : Nat) :=
  let i := o.raw.findIdx (·.name == name)
  Cxx.imported name = true ∧ Cxx.stdlib ∈ o.dir.needed ∧ 0 < i ∧
  i ∉ o.ver.locals ∧ o.ver.entries[i]? = some (some ⟨Cxx.typeVersion name,false,some Cxx.stdlib⟩) ∧
  o.size i = typeSize name ∧ permission o addr (typeSize name) 1 = true ∧
  (∃ d ∈ o.raw[i]?, d.name = name ∧ (d.info = 0x11 ∨ d.info = 0x21) ∧ d.visibility = 0 ∧
    0 < d.shndx ∧ d.shndx < 0xff00 ∧ d.value = addr) ∧
  Record.mk addr 5 i 0 false ∈ rs

instance (o rs name addr) : Decidable (Copy o rs name addr) := by unfold Copy; infer_instance

def TypeUse.Installed (u : TypeUse) (o : Image) (rs : List Record) (p : Position) :=
  let field := p.pc u.offset
  let n := u.encoding.length
  let bytes := read (initial o) (field-n) n
  let addr := dest o field
  let i := o.raw.findIdx (·.name == u.name)
  u.offset ≥ n ∧ n ≤ field ∧ Code o rs (field-n) (n+4) ∧ Target o field addr ∧
  ((bytes = u.encoding ∧
     (Imported o i (typeImport u.name) ∨ ∃ d ∈ o.raw[i]?, Copy o rs u.name d.value) ∧
     Record.mk addr 6 i 0 false ∈ rs) ∨
   (u.whenZero = none ∧ bytes = [u.rex,0x8d,u.modrm] ∧ Copy o rs u.name addr))

instance TypeUse.decideInstalled (u : TypeUse) (o rs p) : Decidable (u.Installed o rs p) := by
  unfold TypeUse.Installed
  infer_instance

end LinkReference.Dynamic.RuntimeCompare
