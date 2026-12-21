import LinkReferenceArchProofs
import LinkReferenceTables

/-! Connect per-instruction encodings to the live fields of the final file.
No separate premise about GC or membership of a write in the output plan. -/
namespace LinkReference.Arch
open LinkObjects LinkPlan LinkLayout LinkResolve Relr.Elf

theorem installed {j writes out} (ok : install j writes = .ok out) :
    out.source.input = j.source.input ∧ layout out = layout j ∧
    ∀ s ∈ writes, s ∈ sites out.source (oracle out.source.input) := by
  obtain ⟨_,same,more⟩ := bind_read ok
  obtain ⟨_,live,last⟩ := bind_read more
  cases last
  exact ⟨rfl,of_decide_eq_true (checked same),
    fun s mem => of_decide_eq_true (List.all_eq_true.mp (checked live) s mem)⟩

theorem materialized {j rs emit share out} (ok : materialize j rs emit share = .ok out) :
    out.source.input = j.source.input ∧ layout out = layout j ∧
    ∀ r ∈ rs, ∃ ws, emit r = .ok ws ∧ ∀ s ∈ ws, s ∈ sites out.source (oracle out.source.input) := by
  obtain ⟨rows,enc,done⟩ := bind_read ok
  obtain ⟨input,placement,live⟩ := installed done
  refine ⟨input,placement,?_⟩
  intro r mem
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨ws,atRow,encoded⟩ := (read_slots enc).2 i r slot
  refine ⟨ws,encoded,fun s field => live s ?_⟩
  have request : s ∈ rows.flatten := List.mem_flatten.mpr ⟨ws,List.mem_of_getElem? atRow,field⟩
  split
  · exact List.mem_eraseDups.mpr request
  · exact request

def Fixup.file (r : Fixup) (j : Job) :=
  (atId (layout j) r.owner).file + r.offset

theorem literal64_read {arch j b off} {r : Fixup} (ok : (image arch j).encode = some b)
    (mem : ⟨r.owner,off,.abs64,r.key,r.addend,false⟩ ∈ sites j.source (oracle j.source.input))
    (fits : 0 ≤ Fixup.destination r j ∧ r.destination j < 2^64) :
    number b ((atId (layout j) r.owner).file + off) 8 = (r.destination j).toNat := by
  have field := List.mem_map_of_mem (f := place (layout j) (oracle j.source.input)) mem
  have read := raw_ok (Runtime.Image.correct ok).2.valid field
  unfold Fixup.destination Fixup.winner at fits ⊢
  rw [lookup_oracle] at fits ⊢
  let addr := ((r.key.bind (oracle j.source.input)).map (target (layout j))).getD 0
  change number b ((atId (layout j) r.owner).file + off) 8 =
    (((addr : Int) + r.addend - 0) % 18446744073709551616).toNat at read
  unfold addr at read
  dsimp only at fits ⊢
  omega

end LinkReference.Arch
