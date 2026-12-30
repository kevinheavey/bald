import ExportRead
import PeLinkLoadedExports

/-! **The claim's view of a file has the exports that Bald planned**, if its table is in a section and the headers lead to it. -/
open Aeneas Aeneas.Std Result bald_pe_export
open PeBytes (raw)
open PeParts (spelled)
open ExportRead
namespace ExportLoaded

theorem table_loads {first : Bool} {exports : Slice Entry} {dll : Slice Std.U8} {repeats : Bool} {ed} {at_ : Places} {addresses_} {buf} {rva : Std.U64}
    (inst : core.convert.AsRef (Slice Std.U8) (Slice Std.U8)) (plain : ∀ n, inst.as_ref n = ok n) (short : dll.val.length < 2^63)
    (checked : validate_strings exports dll = ok (.Ok ())) (planned : plan_inner first exports dll repeats = ok (.Ok ed))
    (found : addresses ed at_ = ok (.Ok addresses_)) (written : encode inst ed rva addresses_.deref = ok (.Ok buf))
    (once : repeats = false ∨ ((exports.val.filter fun e => !e.noname).map ExportNames.bytes).Nodup)
    (above : 0 < rva.val) (fits : rva.val+ed.size.val < 2^32)
    (outside : ∀ e ∈ exports.val, e.forwarder = none → ∀ a, place at_ (goal e) = some a →
      0 < a.val ∧ (a.val < rva.val ∨ rva.val+ed.size.val ≤ a.val))
    {b : ByteArray} {v : PeLink.View} (sound : PeLink.Sound b v) {r : CoreLink.Region} (mem : r ∈ v.regions.toList) {off : Nat} (there : r.address+off = rva.val)
    (room : off+ed.size.val ≤ min r.size r.stored) (stored : ∀ i (lt : i < (raw buf.val).length), Relr.Elf.bytes b (r.offset+off+i) = (raw buf.val)[i].toNat)
    (directory : v.directory 0 = (rva.val,ed.size.val)) {name_ : String} (named : v.exportName = some name_) :
    name_ = spelled dll.val ∧ ∀ e, e ∈ v.exports.toList ↔ ∃ x ∈ exports.val, shown at_ x = e := by
  obtain ⟨len,reads⟩ := table_reads inst plain short checked planned found written once above fits outside
  have holds := PeLink.loads_holds sound mem (at_ := off) (k := 0) (bs := raw buf.val) (by rw [PeBytes.raw_length,len]; omega) fun i lt => by
    simpa using stored i lt
  rw [Nat.add_zero,there] at holds
  obtain ⟨x,read,library,all⟩ := reads _ holds
  have both := PeLink.loads_exports sound named
  rw [directory] at both
  cases (Except.ok.inj (both.symm.trans read))
  exact ⟨library,all⟩

#print axioms table_loads
end ExportLoaded
