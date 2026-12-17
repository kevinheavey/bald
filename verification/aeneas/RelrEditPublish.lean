import RelrEditBytes
import RelrDynamic

open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Edit
open decode alloc.vec

def TagsFit (t : Tags) := t.address.val + 8 < 2^64 ∧ t.size.val + 8 < 2^64

def publication (t : Tags) (a : Area) (data : List Nat) : Queue :=
  [(t.address.val + 8, octets 8 a.vaddr.val), (t.size.val + 8, octets 8 a.used.val)] ++
    put a.offset.val data

theorem publish (r : decode.Ready) (w : Writes) (tags : TagsFit r.plan.tags)
    (room : w.bytes.val.length + 3 ≤ Std.Usize.max) :
    r.publish w ⦃ pair out => pair = (r.plan.other, r.area) ∧
      queue out = queue w ++ publication r.plan.tags r.area (bytes r.bytes) ⦄ := by
  obtain ⟨addr, ha⟩ := Reader.add64 r.plan.tags.address 8#u64 tags.1
  obtain ⟨size, hs⟩ := Reader.add64 r.plan.tags.size 8#u64 tags.2
  unfold decode.Ready.publish
  simp only [*, lift, Area.impl.vaddr, bind_ok]
  apply WP.spec_bind (copyWord _)
  intro v hv
  apply WP.spec_bind (enqueue w _ v (by omega))
  intro w1 h1
  have len1 := congrArg List.length h1
  simp [bytes, hv, unsigned, put, octets] at len1
  simp only [*, Area.impl.used, bind_ok]
  apply WP.spec_bind (copyWord _)
  intro u hu
  apply WP.spec_bind (enqueue w1 _ u (by omega))
  intro w2 h2
  have len2 := congrArg List.length h2
  simp [bytes, hu, unsigned, put, octets] at len2
  simp only [Area.impl.offset, bind_ok]
  apply WP.spec_bind (enqueue w2 _ r.bytes (by omega))
  intro out eq
  simp [bytes, eq, h1, h2, hv, hu, ha, hs, unsigned, publication, put, octets]

end Relr.Extracted.Edit
