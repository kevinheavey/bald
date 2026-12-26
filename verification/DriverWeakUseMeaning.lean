import DriverWeakUse
import DriverWeakUseScan

/-! From the direct write to the contents check on the opened file. -/
namespace DriverWeakUse
open SystemLink SystemLink.Meaning Relr

theorem fixed_iff {c : Case} {site k n : Nat} (addend : Int)
    (h : Bound c.link k) (exec : c.options.kind = .exec) (bare : c.view.interp = none)
    (word : c.view.word c.bytes site = some (.fixed n)) :
    c.points site k addend = true ↔ c.file.still site 8 = true ∧
      ((n : Int) - addend) % 2^64 = 0 := by
  have missing : c.place k = .missing := h.target.2.1
  simp [Case.points,word,Case.stands,missing,Case.dynamic,Case.loaded,Case.shared,exec,bare]
  <;> omega

/-- Read the very same eight bytes via the field reader and the loader.
No relocation may overwrite them. -/
theorem field_iff {c : Case} {base file pos : Nat} {r : Reloc} (d : Contribution)
    (h : Bound c.link (c.link.key file r.symbol))
    (exec : c.options.kind = .exec) (bare : c.view.interp = none)
    (cpu : c.view.machine = .x86) (code : r.code = 1)
    (mapped : c.near (base+r.offset) 8 = some pos)
    (plain : c.view.sites[base+r.offset]? = none) :
    ((c.view.machine.rule r.code).bind (c.field base file d r) = some (r.offset,8)) ↔
      (c.file.still (base+r.offset) 8 = true ∧
        ((Elf.number c.bytes pos 8 : Int) - r.addend) % 2^64 = 0) := by
  have word : c.view.word c.bytes (base+r.offset) = some (.fixed (Elf.number c.bytes pos 8)) := by
    unfold View.word
    rw [plain,cpu]
    change (c.near (base+r.offset) 8).map (fun p => View.Word.fixed (Elf.number c.bytes p 8)) = _
    rw [mapped]
    rfl
  rw [← fixed_iff r.addend h exec bare word,cpu,code]
  have read : c.number (base+r.offset) 8 = some (Elf.number c.bytes pos 8) := by
    simp [Case.number,mapped]
  change c.field base file d r (.whole .address 8 .wrap) = _ ↔ _
  unfold Case.field
  simp only [Rule.whole,read,Option.bind_eq_bind,Option.bind_some]
  cases c.points (base+r.offset) (c.link.key file r.symbol) r.addend <;> simp

open LinkPlan LinkResolve

/-- Transport a live planned write through the file mapping. The writer
owes byte preservation, not any semantic fact about the loaded word. -/
theorem written {s : LinkPlan.Source} {l : LinkPlan.Layout} {k : Nat} {a : Site}
    {c : Case} {base file : Nat} {r : Reloc} (d : Contribution) (p : LinkBinding.Policy)
    (absent : ∀ x ∈ surviving s.input, x.key ≠ k)
    (live : a ∈ sites s (oracle s.input)) (key : a.key = some k)
    (kind : a.kind = .abs64) (ok : covered s l = true)
    (h : Bound c.link (c.link.key file r.symbol))
    (exec : c.options.kind = .exec) (bare : c.view.interp = none)
    (cpu : c.view.machine = .x86) (code : r.code = 1) (same : a.addend = r.addend)
    (mapped : c.near (base+r.offset) 8 = some ((atId l a.owner).file + a.offset))
    (plain : c.view.sites[base+r.offset]? = none)
    (still : c.file.still (base+r.offset) 8 = true)
    (stored : ∀ f ∈ plan s l (LinkBinding.winner p s.input),
      Store.read (Elf.bytes c.bytes) f.file f.width = f.write.bytes) :
    (c.view.machine.rule r.code).bind (c.field base file d r) = some (r.offset,8) := by
  obtain ⟨_,_,f,mem,_,write⟩ := planned p l absent live key kind ok
  have bytes := stored f mem
  rw [← LinkLayout.Field.length,write,same] at bytes
  have offset := congrArg Relr.Store.Write.offset write
  change f.file = (atId l a.owner).file + a.offset at offset
  rw [offset] at bytes
  change Store.read _ _ (order false (octets 8 (r.addend % 2^64).toNat)).length =
    octets 8 (r.addend % 2^64).toNat at bytes
  rw [Store.word_size] at bytes
  apply (field_iff d h exec bare cpu code mapped plain).2
  refine ⟨still,?_⟩
  rw [Elf.number,bytes,octetsValue _ _ (by omega)]
  omega

end DriverWeakUse
