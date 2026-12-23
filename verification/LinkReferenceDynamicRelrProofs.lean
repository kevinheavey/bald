import LinkReferenceDynamic

/-! Recover all sites and implicit addends from the published RELR
table. The schedule lemma also applies to unencodable odd addresses
that retain a RELA row, even in an image containing both formats. -/
namespace LinkReference.Dynamic
open Relr Relr.Elf Relr.Dynamic

variable {m : Map} {o : Dso} {extra : List (Option Request)}

theorem rebaseApplied {site value : Nat} {scope schedule}
    (req : rebaseRequest o site value ∈ o.rs) (ok : applies scope o.mem o.rs)
    (bias : Nat) (pm : List.Perm schedule (o.rs.map Request.lower)) :
    (schedule.map Op.site).count site = 1 ∧
    peek 8 (relocate scope o.mem o.rs bias schedule) site = (bias+value) % 2^64 := by
  unfold rebaseRequest at req
  split at req <;> exact (apply_sound ok bias pm).1 _ req

theorem rebaseStartup {site value bias word : Nat} {scope delay dw}
    (h : Value scope bias (Lazy.startup delay o.mem (rebaseRequest o site value)).expr word dw) :
    word = (bias+value) % 2^64 := by
  unfold rebaseRequest at h
  split at h <;> exact h

end LinkReference.Dynamic
