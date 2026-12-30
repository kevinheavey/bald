import GotLink
import SlotNotes
/-! The words of the GOT that a link has, in the plain types that its scan uses too (`SlotNotes`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases bald_layout_ifunc_aliases.bald_got_types FirstUses SlotPlaces AllPaths
namespace GotTables
open bald_got_key (GotEntry GotTarget)
open SystemLink (Slot Key)
open SystemLink.Stages (Name keyOf)

def nameOf : GotTarget → Name
  | .Global g => .global g.val
  | .Local a s => .own a.val s.val

/-- What the word is for, and whose it is. The one for the module of the file is for no symbol. -/
def wordOf : GotEntry → Option (Slot × Option Name)
  | .Addr x => some (.address,some (nameOf x))
  | .TpOff x => some (.threadOffset,some (nameOf x))
  | .TlsDesc x => some (.descriptor,some (nameOf x))
  | .TlsIndex x => some (.general,some (nameOf x))
  | .TlsLdIndex => some (.module,none)
  | _ => none

/-- What a file notes about the GOT. -/
def wordsOf (s : bald_reloc_scan.ScanResult) : List (Slot × Option Name) := s.got.val.filterMap wordOf

/-- **The words of the link**: those of the table, and the slots of the IFUNCs, which hold their addresses too. -/
def linkWords (K : Name → Key) (t : GotTable) (ifuncs : List GotTarget) : List (Slot × Key) :=
  (t.entries.val.filterMap fun e => wordOf e.1).map (fun w => (w.1,keyOf K w.2)) ++ ifuncs.map fun x => (.address,K (nameOf x))

theorem Holds.listed {t : GotTable} {l : List GotEntry} (h : Holds t l) {e : GotEntry} : e ∈ t.entries.val.map (·.1) ↔ e ∈ l := by
  have keys : ∀ (w : GotEntry → Nat) (l : List GotEntry) (n : Nat), (laid w n l).map (·.1) = l := by
    intro w l
    induction l with
    | nil => intro n; rfl
    | cons x l ih => intro n; simp [laid,ih]
  have := congrArg (List.map Prod.fst) h.rows
  rw [keys,List.map_map] at this
  rw [← mem_firsts (l := l),← this]; rfl

/-- **The link has each word that a file asks for**, if the IFUNCs whose addresses `merge_files` leaves out have slots of their own (`ifuncs`). -/
theorem words_held {t : GotTable} {may : GotTarget → Bool} {scans : List bald_reloc_scan.ScanResult} (h : Holds t (asked may scans)) (K : Name → Key) {ifuncs : List GotTarget}
    (own : ∀ s ∈ scans, ∀ x, .Addr x ∈ s.got.val → may x = false → x ∈ ifuncs) : ∀ s ∈ scans, ∀ w ∈ wordsOf s, (w.1,keyOf K w.2) ∈ linkWords K t ifuncs := by
  intro s mem w here
  obtain ⟨e,asks,is⟩ := List.mem_filterMap.mp here
  refine List.mem_append.mpr ?_
  by_cases stay : stays may e = true
  · left
    obtain ⟨row,there,rfl⟩ := List.mem_map.mp (h.listed.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨s,mem,asks⟩,stay⟩))
    exact List.mem_map.mpr ⟨w,List.mem_filterMap.mpr ⟨row,there,is⟩,rfl⟩
  · right
    cases e <;> simp only [stays,not_true_eq_false] at stay
    rename_i x
    cases is
    exact List.mem_map.mpr ⟨x,own s mem x asks (by simpa using stay),rfl⟩

#print axioms words_held
end GotTables
