import MachoLinkBald
import MachoLinkUnwindIndex

/-! The stage `Unwinding` of the claim about Mach-O links, reduced to the entries that a linker puts into `__unwind_info`.
See clanker-docs/macho-link-claim.md.

`Asked` says what the entry of a function has to be. `unwinding` proves that the unwinder then finds it, whatever pages the table
has, also where functions that unwind alike share an entry and where the entry only leads to a record in `__eh_frame`. -/
namespace MachoLink.Unwound
open CoreLink MachoLink.Meaning
open Tables (Holds)
open Tables.Unwinding (Stored Group Made table rowsOf foundIn nextOf Rising)
open MachoLink.Runtime (Tables mode)
open MachoLink.Runtime.Compact (personalityIndex)

/-- The last entry that starts at an offset or before. -/
def governs (es : List Stored) (at_ : Nat) : Option Stored := (es.filter fun e => e.start ≤ at_).getLast?

/-- Entry `e'` can stand for `e`: it says the same, and starts at the same place if anything counts from there. -/
def Serves (x64 : Bool) (dwarf : Nat) (e e' : Stored) : Prop :=
  e'.code = e.code ∧ e'.lsda = e.lsda ∧ e'.start ≤ e.start ∧
    (e'.start = e.start ∨ e.lsda = none ∧ ¬(x64 = true ∧ mode e.code = 3) ∧ (mode e.code = dwarf → e.code%2^24 = 0))

/-- The entry `e` says what the claim asks for a function at `start`. Offsets count from `base`, and `names` are those of the cells of
personality functions. -/
structure Asked (l : Link) (x : Seen) (im : Image) (frames : List Runtime.Frames.Record) (base : Nat) (names : List Nat) (f : Function)
    (start : Nat) (e : Stored) : Prop where
  begins : base+e.start = start
  known : personalityIndex e.code ≤ names.length
  rule : match f.frame with
    | none => e.code%2^28 = f.encoding ∧ mode e.code ≠ dwarfMode l.job.arch ∧ e.lsda.map (base+·) = f.lsda.bind im.spot ∧
        match f.personality, (foundIn base names e).personality with
        | none, none => True
        | some s, some a => l.Cell x im s a
        | _, _ => False
    -- The record in `__eh_frame` has the rest.
    | some (_,program) => mode e.code = dwarfMode l.job.arch ∧ ∃ g, Runtime.Frames.lookup frames (e.code%2^24) start = some g ∧
        g.start = start ∧ g.stop = start+f.length ∧ Link.Padded program g.program ∧ g.lsda = f.lsda.bind im.spot ∧
        match f.personality, g.personality with
        | none, none => True
        | some s, some a => l.Cell x im s a
        | _, _ => False

/-- Where the entries govern a stretch, one of them does so for all of it. -/
theorem one_governs {es : List Stored} (rising : Rising es) {x64 dwarf finish e n} (some_ : 0 < n) (ends : e.start+n ≤ finish)
    (all : ∀ at_, e.start ≤ at_ → at_ < e.start+n → ∃ e', governs es at_ = some e' ∧ Serves x64 dwarf e e') :
    ∃ i, ∃ h : i < es.length, Serves x64 dwarf e es[i] ∧ e.start+n ≤ nextOf finish es i := by
  obtain ⟨e',first,serves⟩ := all e.start (Nat.le_refl _) (by omega)
  have order : ∀ i j (hi : i < es.length) (hj : j < es.length), i < j → es[i].start < es[j].start := List.pairwise_iff_getElem.mp rising
  have mem := List.mem_of_getLast? first
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp mem).1
  -- An entry that governs is the last one that starts there or before.
  have last : ∀ {at_ k} (hk : k < es.length), governs es at_ = some es[k] → ∀ j (hj : j < es.length), es[j].start ≤ at_ → j ≤ k := by
    intro at_ k hk is j hj low
    refine Nat.le_of_not_lt fun lt => ?_
    have pair := (rising.filter fun e => decide (e.start ≤ at_))
    have inside : es[j] ∈ es.filter fun e => e.start ≤ at_ := List.mem_filter.mpr ⟨List.getElem_mem hj,decide_eq_true low⟩
    have ne : es.filter (fun e => e.start ≤ at_) ≠ [] := List.ne_nil_of_mem inside
    unfold governs at is
    rw [List.getLast?_eq_some_getLast ne,Option.some.injEq] at is
    obtain ⟨m,hm,at_m⟩ := List.mem_iff_getElem.mp inside
    have after := order k j hk hj lt
    rw [← is,List.getLast_eq_getElem,← at_m] at after
    by_cases eq : m = (es.filter fun e => e.start ≤ at_).length-1
    · subst eq; omega
    · have := List.pairwise_iff_getElem.mp pair m _ hm (by omega) (show m < (es.filter fun e => e.start ≤ at_).length-1 by omega)
      omega
  refine ⟨i,hi,serves,?_⟩
  unfold nextOf
  by_cases more : i+1 < es.length
  · rw [List.getElem?_eq_getElem more]
    refine Nat.le_of_not_lt fun lt => ?_
    simp only [Option.map_some,Option.getD_some] at lt
    have next : e.start < es[i+1].start := Nat.lt_of_not_le fun low => by have := last hi first (i+1) more low; omega
    obtain ⟨e2,second,serves⟩ := all es[i+1].start (by omega) lt
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp (List.mem_filter.mp (List.mem_of_getLast? second)).1
    have := last hk second (i+1) more (Nat.le_refl _)
    have := serves.2.2.1
    rcases Nat.lt_or_eq_of_le ‹i+1 ≤ k› with lt | rfl
    · have := order _ _ more hk lt; omega
    · omega
  · rw [List.getElem?_eq_none (by omega)]; exact ends

variable {l : Link} {x : Seen} {im : Image} {b : ByteArray} {h : Runtime.Header} {t : Tables}
variable {common names : List Nat} {finish : Nat} {groups : List Group}

/-- **The unwinder finds the record of each function**, if each has the entry that the claim asks for. -/
theorem unwinding (read : Tables.read b h = .ok t) (arch : h.arch = l.job.arch) (reported : t.Reported x.rows.toList)
    (stored : rowsOf groups ≠ [] → ∃ s place, h.section? "__TEXT" "__unwind_info" = .ok (some s) ∧ Runtime.Table.read b s = .ok place ∧
      Holds b place.offset (table common names finish groups) ∧ (table common names finish groups).length ≤ place.size)
    (made : Made common names finish groups) {kept : Nat → Prop} (keeps : l.Keeps kept) (all : ∀ i, (im.at i).isSome = true ↔ kept i)
    (asks : ∀ f ∈ l.pieces.functions, f.length ≠ 0 → ∀ start ∈ im.spot (f.piece,f.offset), ∃ e,
      Asked l x im t.frames h.base names f start e ∧ e.start+f.length ≤ finish ∧
      ∀ at_, e.start ≤ at_ → at_ < e.start+f.length → ∃ e', governs (rowsOf groups) at_ = some e' ∧
        Serves (l.job.arch == .x64) (dwarfMode l.job.arch) e e') : l.Unwinding x im := by
  intro f mem some_ start spot
  obtain ⟨e,asked,ends,governed⟩ := asks f mem some_ start spot
  obtain ⟨i,hi,serves,stop⟩ := one_governs made.rising (by omega) ends governed
  obtain ⟨s,place,sec,table_,holds,room⟩ := stored (List.ne_nil_of_length_pos (by omega))
  have there : ∀ t ∈ l.handlers f, (im.at t).isSome = true := fun t ht => (all t).mpr (keeps.unwinds f mem some_ ((all _).mp (by
    unfold Image.spot at spot
    cases h : im.at f.piece with
    | none => simp [h] at spot
    | some _ => rfl)) t ht)
  obtain ⟨y,again,_,rows⟩ := Tables.Unwinding.searched (base := h.base) made holds room
  have dwarf : t.dwarf = dwarfMode l.job.arch ∧ t.compact = some y := by
    unfold Tables.read at read
    simp only [sec,table_,again,bind,Except.bind,Functor.map,Except.map] at read
    repeat' split at read
    all_goals first | (cases read; done) | (cases read; simp_all [dwarfMode])
  have row := rows i hi (by rw [serves.1]; exact asked.known)
  have low : h.base+(rowsOf groups)[i].start ≤ start := by have := serves.2.2.1; have := asked.begins; omega
  have high : start+f.length ≤ h.base+nextOf finish (rowsOf groups) i := by have := asked.begins; omega
  have rule := asked.rule
  cases kind : f.frame with
  | none =>
    simp only [kind] at rule
    obtain ⟨code,other,lsda,person⟩ := rule
    refine ⟨_,Array.mem_toList_iff.mp (reported.direct y dwarf.2 _ row (by rw [dwarf.1]; simp only [foundIn,serves.1]; exact other)),?_⟩
    have same : (foundIn h.base names (rowsOf groups)[i]).personality = (foundIn h.base names e).personality := by simp only [foundIn,serves.1]
    refine ⟨⟨low,high⟩,?_,?_,?_,there,?_⟩
    · simp only [kind]; exact ⟨by simp only [foundIn,serves.1]; exact code,rfl⟩
    · simp only [same]; exact person
    · simp only [foundIn,serves.2.1]; exact lsda
    · intro why
      simp only [foundIn]
      rw [← asked.begins]
      congr 1
      rcases serves.2.2.2 with eq | ⟨none_,other,_⟩
      · exact eq
      · exfalso
        rcases why with why | why | ⟨x64,three⟩
        · obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp why
          rw [hp,none_] at lsda
          have : p.1 ∈ l.handlers f := by simp [Link.handlers,hp]
          obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (there _ this)
          simp [Image.spot,ha] at lsda
        · simp [kind] at why
        · refine other ⟨by simp [x64],?_⟩
          simp only [mode]; omega
  | some fr =>
    obtain ⟨k,program⟩ := fr
    simp only [kind] at rule
    obtain ⟨defers,g,hit,gs,ge,padded,lsda,person⟩ := rule
    obtain ⟨g',hit',gs',mine,others⟩ := reported.deferred y dwarf.2 _ row (by rw [dwarf.1]; simp only [foundIn,serves.1]; exact defers)
    have found : (⟨g.found e.code,min (h.base+nextOf finish (rowsOf groups) i) g.stop⟩ : Runtime.Compact.Row) ∈ x.rows.toList := by
      simp only [foundIn,serves.1] at hit' gs' mine others
      rcases Nat.lt_or_eq_of_le low with lt | eq
      · have zero : e.code%2^24 = 0 := by
          rcases serves.2.2.2 with eq | ⟨_,_,zero⟩
          · have := asked.begins; omega
          · exact zero defers
        exact others zero g (Runtime.Frames.lookup_mem hit).1 (by omega) (by omega)
      · rw [eq,hit] at hit'
        cases hit'
        exact mine
    refine ⟨_,Array.mem_toList_iff.mp found,?_⟩
    refine ⟨⟨by simp only [Runtime.Frames.Frame.found]; omega,by simp only; omega⟩,?_,?_,?_,there,fun _ => ?_⟩
    · simp only [kind]; exact ⟨_,rfl,padded⟩
    · simp only [Runtime.Frames.Frame.found]; exact person
    · simp only [Runtime.Frames.Frame.found]; exact lsda
    · simp only [Runtime.Frames.Frame.found]; exact gs

#print axioms unwinding
end MachoLink.Unwound
