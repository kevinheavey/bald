import DriverNoChangeBytes
import DriverLoadAlign
import DriverStaticProtection

/-! Permissions for a static ELF64 image. Only pairs carrying opposite
permissions matter here. A single RWX load is also paired with itself. -/
namespace DriverProtectPair
open SystemLink SystemLink.Stages SystemLink.Meaning
open SystemLink.Meaning.DriverStaticProtection

/-- Compare each exclusive end with the first page of the other load.
Rounding down a nonaligned start is conservative even for empty loads. -/
def wx (hs : List Header) : Bool :=
  hs.all fun (x,f,_) => x.kind != 1 || f &&& 1 == 0 ||
    hs.all fun (w,g,_) => w.kind != 1 || g &&& 2 == 0 ||
      x.vaddr+x.memsz ≤ w.vaddr/4096*4096 || w.vaddr+w.memsz ≤ x.vaddr/4096*4096

variable {hs : List Header} {c : Case} {x w : Relr.Mapping.Segment} {f g i j : Nat}

theorem boundary (ok : wx hs = true)
    (hx : (x,f,i) ∈ hs) (lx : x.kind = 1) (exec : f &&& 1 ≠ 0)
    (hw : (w,g,j) ∈ hs) (lw : w.kind = 1) (write : g &&& 2 ≠ 0) :
    x.vaddr+x.memsz ≤ w.vaddr/4096*4096 ∨ w.vaddr+w.memsz ≤ x.vaddr/4096*4096 := by
  have h := List.all_eq_true.mp ok _ hx
  simp only [lx,bne_self_eq_false,beq_eq_false_iff_ne.mpr exec,Bool.false_or] at h
  simpa [lw,write] using List.all_eq_true.mp h _ hw

/-- No two mapped bytes with write and execute permissions can be
on the same page, even at different addresses. -/
theorem differentPages (ok : wx hs = true)
    (hx : (x,f,i) ∈ hs) (lx : x.kind = 1) (exec : f &&& 1 ≠ 0)
    (hw : (w,g,j) ∈ hs) (lw : w.kind = 1) (write : g &&& 2 ≠ 0)
    {a b : Nat} (xa : x.vaddr ≤ a) (ax : a < x.vaddr+x.memsz)
    (wb : w.vaddr ≤ b) (bw : b < w.vaddr+w.memsz) : a/4096 ≠ b/4096 := by
  have := boundary ok hx lx exec hw lw write
  omega

/-- The script exception in Case.writable is unnecessary. Even a
partial overlap with a writable load is impossible. -/
theorem locked {b startup a n} (opened : File.open b startup = .ok c.file)
    (ok : wx (DriverLoadAlign.rows b) = true) (rx : c.view.allows 5 a n = true) :
    c.writable a n = false := by
  have rows : c.view.access = DriverLoadAlign.rows b := (DriverLoadAlign.opened opened).1
  rw [← rows] at ok
  obtain ⟨⟨s,f,i⟩,mem,hit⟩ := List.any_eq_true.mp rx
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨load,flags⟩,lo⟩,hi⟩ := hit
  have exec : f &&& 1 ≠ 0 := by
    have e := congrArg (fun v : Nat => v &&& 1) flags
    change (f &&& 5) &&& 1 = 1 at e
    rw [Nat.and_assoc] at e
    change f &&& 1 = 1 at e
    omega
  rw [Case.writable,Bool.eq_false_iff]
  intro yes
  obtain ⟨⟨t,g,j⟩,mt,h⟩ := List.any_eq_true.mp ((Bool.and_eq_true ..).mp yes).2
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at h
  obtain ⟨⟨⟨lt,writes⟩,left⟩,right⟩ := h
  have := boundary ok mem load exec mt lt writes
  omega

/-- No byte of any page touched by the writable data can execute.
This includes padding outside the data contribution itself. -/
theorem nx {a n k pc : Nat} (ok : wx c.view.access = true)
    (rw : c.view.allows 6 a n = true) (byte : k < n)
    (page : pc/4096 = (a+k)/4096) : c.view.allows 1 pc 1 = false := by
  obtain ⟨⟨t,g,j⟩,mem,h⟩ := List.any_eq_true.mp rw
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨⟨⟨load,flags⟩,lo⟩,hi⟩ := h
  have writes : g &&& 2 ≠ 0 := by
    have e := congrArg (fun v : Nat => v &&& 2) flags
    change (g &&& 6) &&& 2 = 2 at e
    rw [Nat.and_assoc] at e
    change g &&& 2 = 2 at e
    omega
  rw [Bool.eq_false_iff]
  intro yes
  obtain ⟨⟨s,f,i⟩,ms,hit⟩ := List.any_eq_true.mp yes
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  obtain ⟨⟨⟨ls,exec⟩,left⟩,right⟩ := hit
  exact differentPages (a := pc) (b := a+k) ok ms ls (by omega) mem load writes
    left (by omega) (by omega) (by omega) page

/-- Even if an eight-byte startup write straddles a page boundary,
neither page can contain executable bytes. -/
theorem word {e : Entry} (ok : wx c.view.access = true) (target : Writable c e)
    (hx : (x,f,i) ∈ c.view.access) (lx : x.kind = 1) (exec : f &&& 1 ≠ 0)
    {a k : Nat} (lo : x.vaddr ≤ a) (hi : a < x.vaddr+x.memsz) (byte : k < 8) :
    a/4096 ≠ (e.site+k)/4096 := by
  obtain ⟨t,g,j,mem,load,flags,left,right⟩ := target
  exact differentPages ok hx lx exec mem load (by omega) lo hi (by omega) (by omega)

/-- The ordinary static case has no GNU_RELRO row and no forced
protection. Default RELRO then leaves even writable data untouched. -/
theorem startup {b} {p : Nat} (opened : File.open b c.places.startup = .ok c.file)
    (table : c.places.startup = some (p,p))
    (exec : c.options.kind = .exec) (fixed : c.view.kind = 2) (bare : c.view.interp = none)
    (soft : c.options.protect = false)
    (noRelro : ∀ h ∈ DriverLoadAlign.rows b, h.1.kind ≠ 0x6474e552) :
    c.guarded = true ∧ c.applied = true ∧ c.fillable = true ∧
    ∀ a n, c.file.still a n = true := by
  rw [table] at opened
  obtain ⟨_,reads,untouched,_⟩ := DriverNoChangeBytes.reader opened
  have empty : c.view.entries = [] := by
    rw [View.writes,List.append_eq_nil_iff] at untouched
    exact List.map_eq_nil_iff.mp untouched.1
  have segments : c.view.segments = (DriverLoadAlign.rows b).map Prod.fst := by
    rw [Case.view,← (DriverLoadAlign.opened opened).1,reads.access,reads.segments,List.map_map]
    rfl
  have absent : ∀ s ∈ c.view.segments, s.kind ≠ 0x6474e552 := by
    rw [segments]
    intro s mem
    obtain ⟨h,hit,rfl⟩ := List.mem_map.mp mem
    exact noRelro h hit
  have t : Table c p p := ⟨table,by simp [empty],by simp,by simp⟩
  refine ⟨?_,(applied_iff t exec fixed bare).mpr (by simp [empty]),by simp [Case.fillable,empty],
    fun a n => by simp [File.still,untouched]⟩
  cases relro : c.options.relro with
  | false => exact (guarded_iff relro).mpr absent
  | true =>
    have none : c.sealed = none := by
      have h : c.view.segments.find? (·.kind == 0x6474e552) = none := by
        simpa [List.find?_eq_none] using absent
      rw [Case.sealed,h]; rfl
    simp [Case.guarded,relro,soft,none,empty]

end DriverProtectPair
