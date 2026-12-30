import LoaderIplt
import RelaTable

/-! What `put` writes, as a row of a table. -/
open Aeneas Aeneas.Std Result ControlFlow bald_output_dyn_relocs
open LoaderIplt (Image Layout Casts put_is)
open RelaTable
namespace LoaderWrites
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The relocation that `put` writes. -/
theorem put_row (casts : Casts σ) {layout : Layout σ} (x64 : layout.arch = .X86_64) (out : Image) (at_ : Std.Usize) (r : bald_elf_abi.Rela) {row : Row}
    (site : r.r_offset.val = row.site) (info : r.r_info.val = row.symbol*2^32+row.kind) (addend : (r.r_addend.val % 2^64).toNat = row.addend) (room : at_.val+24 ≤ out.bytes.ptr.val.length) :
    ∃ out' next, layout.put out at_ r = ok (.Ok (),out',next) ∧ next.val = at_.val+24 ∧ Holds out.bytes.ptr.val out'.bytes.ptr.val at_.val [row] := by
  obtain ⟨out',next,b,run,vn,stored,long,w0,w1,w2⟩ := put_is casts x64 out at_ r room
  exact ⟨out',next,run,vn,.one stored long (w0.trans site) (w1.trans info) (w2.trans addend)⟩

#print axioms put_row
end LoaderWrites
