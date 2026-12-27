import DriverLoadPages

/-! One ordered LOAD table for both layout obligations on an opened static file.
The program headers condition still needs Case.headers separately. -/
namespace DriverJoinedLoads
open Relr Relr.Dynamic.Place SystemLink SystemLink.Meaning SystemLink.Stages
open DriverLoadPages (Ordinary cost decoded uniqueExtras)

def header (align : Load → Nat) (l : Load) : Header :=
  (DriverLoadPages.segment l,l.flags,align l)

/-- Matching all rows once preserves interspersed non-LOADs. The LOAD
subsequence includes the permissions, alignment and both extents. -/
structure Written (b : ByteArray) (i : LayoutImage) (ls : List Load)
    (align : Load → Nat) : Prop where
  rows : DriverLoadAlign.rows b = i.headers
  ordered : i.loads = ls.map (header align)

variable {b : ByteArray} {i : LayoutImage} {ls : List Load} {align : Load → Nat}
  {cur : Cursor} {gs : List Group} {first last : Nat} {f : File}

theorem Written.segments (h : Written b i ls align) :
    (decoded b).filter (·.kind == 1) = ls.map DriverLoadPages.segment := by
  rw [decoded,h.rows,List.filter_map]
  change i.loads.map Prod.fst = _
  rw [h.ordered,List.map_map]
  rfl

private theorem extras (rows : DriverLoadAlign.rows b = i.headers)
    (once : ∀ k ∈ [7,0x6474e552], (i.headers.filter (·.1.kind == k)).length ≤ 1) :
    uniqueExtras (decoded b) := by
  unfold uniqueExtras decoded
  rw [rows,List.map_map,List.nodup_iff_count]
  intro k
  by_cases special : (k == 7 || k == 0x6474e552) = true
  · rw [List.count_filter (p := fun n : Nat => n == 7 || n == 0x6474e552) special,List.count_eq_countP,List.countP_map,
      List.countP_eq_length_filter]
    exact once k (by simpa using special)
  · apply Nat.le_trans (Nat.le_of_eq (List.count_eq_zero_of_not_mem ?_)) (Nat.zero_le 1)
    exact fun m => special (List.mem_filter.mp m).2

/-- For ordinary 4 KiB LOADs without TLS or RELRO, placement supplies
both congruence and separation. No LayoutResult.Serves is needed. -/
theorem ofOpen (ordinary : Ordinary true gs) (placed : loads 4096 cur gs = some ls)
    (small : cur.v + (gs.map cost).sum ≤ 2^47)
    (ok : File.open b (some (first,last)) = .ok f)
    (fixed : Elf.number b 16 2 = 2) (written : Written b i ls (fun _ => 4096))
    (plain : ∀ h ∈ i.headers, h.1.kind ≠ 7 ∧ h.1.kind ≠ 0x6474e552)
    (p : Selection) (w : Places) :
    (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = true := by
  have unique : uniqueExtras (decoded b) := by
    apply extras written.rows
    intro k hk
    rw [List.filter_eq_nil_iff.mpr]
    · decide
    intro h m
    rcases (by simpa using hk : k = 7 ∨ k = 0x6474e552) with rfl | rfl
    · exact fun e => (plain h m).1 (eq_of_beq e)
    · exact fun e => (plain h m).2 (eq_of_beq e)
  refine ⟨?_,DriverLoadPages.ofOpen ordinary placed small ok written.segments unique p w⟩
  obtain ⟨access,kind⟩ := DriverLoadAlign.opened ok
  simp only [Case.stepped,Case.view,access,written.rows,kind,fixed,List.all_eq_true]
  rintro ⟨s,flags,a⟩ mem
  have noTLS : s.kind ≠ 7 := (plain _ mem).1
  by_cases load : s.kind = 1
  · have hit := LayoutImage.mem_loads.mpr ⟨mem,load⟩
    rw [written.ordered] at hit
    obtain ⟨l,m,eq⟩ := List.mem_map.mp hit
    unfold header at eq
    cases eq
    have same := ((DriverLoadPages.placedPages ordinary placed small).1 l m).1
    simp [DriverLoadPages.segment,same,show (4096 : Nat).log2 = 12 by decide]
  · simp [load,noTLS]

/-- For larger alignments and optional TLS/RELRO, extract uniqueness
from the layout. Only alignment and multiplicity use the layout checks.
The page bounds and order still come from the concrete placement walk. -/
theorem ofOpenPacked {x : LayoutInput} {l : LayoutResult}
    (good : l.Serves x) (ordinary : Ordinary true gs)
    (placed : loads 4096 cur gs = some ls) (small : cur.v + (gs.map cost).sum ≤ 2^47)
    (ok : File.open b (some (first,last)) = .ok f)
    (fixed : Elf.number b 16 2 = 2) (written : Written b l.image ls align)
    {p : Selection} (tls : DriverLoadAlign.Packed p l) (w : Places) :
    (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = true := by
  have single : l.image.single = true :=
    good ("repeated headers",l.image.single)
      (by simp [LayoutResult.conditions,LayoutImage.parts])
  refine ⟨DriverLoadAlign.ofOpenPacked good ok written.rows fixed tls w,
    DriverLoadPages.ofOpen ordinary placed small ok written.segments (extras written.rows ?_) p w⟩
  intro k hk
  exact of_decide_eq_true (List.all_eq_true.mp single k (by
    simp at hk
    rcases hk with rfl | rfl <;> simp))

#print axioms extras
#print axioms Written.segments
#print axioms ofOpen
#print axioms ofOpenPacked
end DriverJoinedLoads
