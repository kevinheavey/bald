import WasmLinkParseRelocs
import WasmLinkParseSections

/-! The relocation sections of a file together: which lists the Lean linker reads, and what it gives each function, segment and custom section. -/
namespace WasmLink.Parse
open CoreLink
open _root_.WasmLink.Tables

/-- A list of relocations: the number of the section that it is for, and its entries. -/
abbrev Listed := Nat × List Fixup

/-- The relocations in the lists for the sections that `p` picks. -/
def part (p : Nat → Bool) (lists : List Listed) : List Fixup := (lists.filter (p ·.1)).flatMap (·.2)

theorem part_add (p : Nat → Bool) (lists : List Listed) (l : Listed) : part p (lists ++ [l]) = part p lists ++ if p l.1 then l.2 else [] := by
  unfold part
  rw [List.filter_append, List.flatMap_append]
  cases h : p l.1 <;> simp [h]

theorem part_none {p : Nat → Bool} {lists : List Listed} (h : ∀ l ∈ lists, p l.1 = false) : part p lists = [] := by
  unfold part
  rw [List.filter_eq_nil_iff.mpr fun l mem => by simp [h l mem]]
  rfl

/-- Each field starts where the last one ended or later. -/
def Spaced (fs : List Fixup) : Prop := fs.Pairwise fun f g => f.offset+width f.kind ≤ g.offset

/-- A custom section that holds relocations. -/
def isList (c : Custom) : Bool := c.name.startsWith "reloc."

/-- The Lean linker reads `l` from the section `c`. -/
def ReadsList (c : Custom) (l : Listed) : Prop :=
  ∃ p ys, Codec.u32.get c.data 0 = .ok (l.1, p) ∧ vec relocEntry c.data p = .ok (ys, c.data.size) ∧ ys.toList = l.2

/-- That list. -/
def listOf (c : Custom) : Listed :=
  match whole (do return (← Codec.u32.get, ← vec relocEntry)) c.data with
  | .ok (target, fixups) => (target, fixups.toList)
  | .error _ => (0, [])

theorem increasing_ok {p : Nat} {fs : List Fixup} (h : increasing p fs = true) : (∀ f ∈ fs, p ≤ f.offset) ∧ Increasing fs := by
  induction fs generalizing p with
  | nil => exact ⟨by simp, .nil⟩
  | cons f fs ih =>
    simp only [increasing, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := ih h.2
    refine ⟨fun g mem => ?_, .cons a b⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact h.1
    · exact Nat.le_trans h.1 (a g mem)

/-- Section `t` has this id. -/
def isId (sections : Array Section) (n : UInt8) (t : Nat) : Bool := (sections[t]?).any (·.id == n)

/-- What the lists `lists` leave of `init`. -/
structure Listing (t : Numbered) (init : Fixups) (lists : List Listed) (found : Fixups) : Prop where
  seen : found.seen = (lists.map (·.1)).reverse
  nodup : (lists.map (·.1)).Nodup
  up : ∀ l ∈ lists, Increasing l.2
  kind : ∀ l ∈ lists, isId t.sections 10 l.1 = true ∨ isId t.sections 11 l.1 = true ∨
    isId t.sections 10 l.1 = false ∧ isId t.sections 11 l.1 = false ∧ ∃ i, t.customs[l.1]? = some (some i)
  code : (∀ l ∈ lists, isId t.sections 10 l.1 = false) → found.code = init.code
  codes : ∀ l ∈ lists, isId t.sections 10 l.1 = true → ∃ s starts, t.sections[l.1]? = some s ∧
    itemStarts (ending Codec.blob.get id) s.contents (t.module.functions.map (·.body)) = .ok starts ∧ divide starts l.2.toArray = .ok found.code
  data : (∀ l ∈ lists, isId t.sections 11 l.1 = false) → found.data = init.data
  datas : ∀ l ∈ lists, isId t.sections 11 l.1 = true → ∃ s starts, t.sections[l.1]? = some s ∧
    itemStarts (ending dataEntry.get (·.bytes)) s.contents (t.module.data.map (·.bytes)) = .ok starts ∧ divide starts l.2.toArray = .ok found.data
  size : found.custom.size = init.custom.size
  custom : ∀ i, (∀ l ∈ lists, t.customs[l.1]? ≠ some (some i)) → found.custom[i]? = init.custom[i]?
  customs : ∀ l ∈ lists, isId t.sections 10 l.1 = false → isId t.sections 11 l.1 = false → ∀ i < init.custom.size, t.customs[l.1]? = some (some i) →
    found.custom[i]? = some l.2.toArray

/-- One code section and one data section at most, and each custom section once. -/
structure Single (t : Numbered) : Prop where
  code : ∀ a b, isId t.sections 10 a = true → isId t.sections 10 b = true → a = b
  data : ∀ a b, isId t.sections 11 a = true → isId t.sections 11 b = true → a = b
  custom : ∀ (a b i : Nat), t.customs[a]? = some (some i) → t.customs[b]? = some (some i) → a = b
  plain : ∀ (a i : Nat), t.customs[a]? = some (some i) → isId t.sections 10 a = false ∧ isId t.sections 11 a = false

theorem listing_start (t : Numbered) {init : Fixups} (none_ : init.seen = []) : Listing t init [] init := by
  constructor <;> simp [none_]

theorem listing_add {t : Numbered} (single : Single t) {init found next : Fixups} {lists : List Listed} (h : Listing t init lists found) {c : Custom}
    (is : isList c = true) (run : addRelocs t found c = .ok next) : ReadsList c (listOf c) ∧ Listing t init (lists ++ [listOf c]) next := by
  unfold addRelocs at run
  rw [ite_eq_right (by unfold isList at is; simp [is])] at run
  have run := label_ok run
  obtain ⟨⟨target, fixups⟩, read, run⟩ := bind_ok.1 run
  have named : listOf c = (target, fixups.toList) := by
    unfold listOf
    rw [show whole (do return (← Codec.u32.get, ← vec relocEntry)) c.data = .ok (target, fixups) from read]
  rw [named]
  obtain ⟨_, new, run⟩ := bind_ok.1 run
  obtain ⟨_, up, run⟩ := bind_ok.1 run
  have new := require_ok.1 new
  have up := require_ok.1 up
  have new : target ∉ lists.map (·.1) := by simpa [h.seen] using new
  have reads : ReadsList c (target, fixups.toList) := by
    unfold whole at read
    split at read
    · rename_i v stop got
      split at read
      · rename_i full
        cases read
        obtain ⟨a, p, first, rest⟩ := get_bind.1 got
        obtain ⟨ys, q, second, rest⟩ := get_bind.1 rest
        obtain ⟨e, rfl⟩ := get_pure.1 rest
        cases e
        exact ⟨p, fixups, first, full ▸ second, rfl⟩
      · cases read
    · cases read
  have apart {l : Listed} (mem : l ∈ lists) : l.1 ≠ target := fun e => new (e ▸ List.mem_map_of_mem mem)
  have nodup : ((lists ++ [(target, fixups.toList)]).map (·.1)).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨h.nodup, by simp, by
      intro a ma b mb e
      have : b = target := by simpa using mb
      exact new (this ▸ e ▸ ma)⟩
  have ups : ∀ l ∈ lists ++ [(target, fixups.toList)], Increasing l.2 := by
    intro l mem
    rcases List.mem_append.1 mem with m | m
    · exact h.up l m
    · rw [List.mem_singleton.1 m]; exact (increasing_ok up).2
  refine ⟨reads, ?_⟩
  have all {P : Listed → Prop} (a : ∀ l ∈ lists, P l) (b : P (target, fixups.toList)) : ∀ l ∈ lists ++ [(target, fixups.toList)], P l := by
    intro l mem
    rcases List.mem_append.1 mem with m | m
    · exact a l m
    · rw [List.mem_singleton.1 m]; exact b
  have old {P : Listed → Prop} (a : ∀ l ∈ lists ++ [(target, fixups.toList)], P l) : (∀ l ∈ lists, P l) ∧ P (target, fixups.toList) :=
    ⟨fun l m => a l (List.mem_append_left _ m), a _ (List.mem_append_right _ (List.mem_singleton.2 rfl))⟩
  dsimp only at run
  split at run
  · rename_i first stop contents at_
    have ten : isId t.sections 10 target = true := by simp [isId, at_]
    have eleven : isId t.sections 11 target = false := by simp [isId, at_]
    obtain ⟨starts, s1, run⟩ := bind_ok.1 run
    obtain ⟨code, d1, run⟩ := bind_ok.1 run
    cases run
    refine ⟨by simp [h.seen], nodup, ups, all h.kind (.inl ten), fun no => absurd ten (by simp [(old no).2]), ?_, fun no => h.data (old no).1,
      all h.datas (fun yes => by simp [eleven] at yes), h.size, fun i no => h.custom i (old no).1, all h.customs (fun yes => by simp [ten] at yes)⟩
    refine all (fun l m yes => absurd (single.code _ _ yes ten) (apart m)) fun _ => ⟨_, starts, at_, s1, by simpa using d1⟩
  · rename_i first stop contents at_
    have ten : isId t.sections 10 target = false := by simp [isId, at_]
    have eleven : isId t.sections 11 target = true := by simp [isId, at_]
    obtain ⟨starts, s1, run⟩ := bind_ok.1 run
    obtain ⟨data, d1, run⟩ := bind_ok.1 run
    cases run
    refine ⟨by simp [h.seen], nodup, ups, all h.kind (.inr (.inl eleven)), fun no => h.code (old no).1, all h.codes (fun yes => by simp [ten] at yes),
      fun no => absurd eleven (by simp [(old no).2]), ?_, h.size, fun i no => h.custom i (old no).1, all h.customs (fun _ yes => by simp [eleven] at yes)⟩
    refine all (fun l m yes => absurd (single.data _ _ yes eleven) (apart m)) fun _ => ⟨_, starts, at_, s1, by simpa using d1⟩
  · rename_i i at_ _ _
    obtain ⟨ten, eleven⟩ := single.plain target i at_
    cases run
    refine ⟨by simp [h.seen], nodup, ups, all h.kind (.inr (.inr ⟨ten, eleven, i, at_⟩)), fun no => h.code (old no).1, all h.codes (fun yes => by simp [ten] at yes),
      fun no => h.data (old no).1, all h.datas (fun yes => by simp [eleven] at yes), by simp [h.size], fun j no => ?_, ?_⟩
    · have ne : i ≠ j := by rintro rfl; exact (old no).2 at_
      simp only [Array.getElem?_modify, ite_eq_right ne]
      exact h.custom j (old no).1
    · refine all (fun l m a b j lt e => ?_) fun _ _ j lt e => ?_
      · have ne : i ≠ j := by rintro rfl; exact apart m (single.custom _ _ _ e at_)
        simp only [Array.getElem?_modify, ite_eq_right ne]
        exact h.customs l m a b j lt e
      · cases at_.symm.trans e
        have : i < found.custom.size := by rw [h.size]; exact lt
        simp only [Array.getElem?_modify, ite_true, Array.getElem?_eq_getElem this, Option.map_some, Array.toArray_toList]
  · cases run

/-- **The lists of a file**, in the order of its sections. -/
theorem lists_read {t : Numbered} (single : Single t) {init : Fixups} (none_ : init.seen = []) {customs : List Custom} {found : Fixups}
    (h : customs.foldlM (addRelocs t) init = .ok found) : 
    (∀ c ∈ customs, isList c = true → ReadsList c (listOf c)) ∧ Listing t init ((customs.filter isList).map listOf) found := by
  suffices all : ∀ (customs : List Custom) (lists : List Listed) (now : Fixups), Listing t init lists now → customs.foldlM (addRelocs t) now = .ok found →
      (∀ c ∈ customs, isList c = true → ReadsList c (listOf c)) ∧ Listing t init (lists ++ (customs.filter isList).map listOf) found by
    simpa using all customs [] init (listing_start t none_) h
  intro customs
  induction customs with
  | nil =>
    intro lists now is h
    cases h
    exact ⟨by simp, by simpa using is⟩
  | cons c customs ih =>
    intro lists now is h
    rw [List.foldlM_cons] at h
    obtain ⟨next, step, h⟩ := bind_ok.1 h
    by_cases list : isList c = true
    · obtain ⟨reads, is⟩ := listing_add single is list step
      obtain ⟨a, b⟩ := ih _ next is h
      exact ⟨List.forall_mem_cons.2 ⟨fun _ => reads, a⟩,
        by rw [List.filter_cons_of_pos list]; simpa using b⟩
    · have : now = next := by
        unfold addRelocs at step
        rw [ite_eq_left (by unfold isList at list; simp [list])] at step
        cases step; rfl
      subst this
      obtain ⟨a, b⟩ := ih _ now is h
      exact ⟨List.forall_mem_cons.2 ⟨fun yes => absurd yes list, a⟩,
        by rw [List.filter_cons_of_neg list]; exact b⟩

/-! ## What each item gets -/

theorem part_one {p : Nat → Bool} {lists : List Listed} (nodup : (lists.map (·.1)).Nodup) {l : Listed} (mem : l ∈ lists) (yes : p l.1 = true)
    (one : ∀ a ∈ lists, p a.1 = true → a.1 = l.1) : part p lists = l.2 := by
  induction lists with
  | nil => cases mem
  | cons a lists ih =>
    rw [List.map_cons, List.nodup_cons] at nodup
    have split : part p (a :: lists) = (if p a.1 then a.2 else []) ++ part p lists := by
      unfold part
      cases h : p a.1 <;> simp [h]
    rw [split]
    rcases List.mem_cons.1 mem with rfl | mem
    · rw [ite_eq_left yes, part_none fun b mb => ?_, List.append_nil]
      cases h : p b.1 with
      | false => rfl
      | true => exact absurd (List.mem_map_of_mem mb) (one b (.tail _ mb) h ▸ nodup.1)
    · have no : p a.1 = false := by
        cases h : p a.1 with
        | false => rfl
        | true => exact absurd (List.mem_map_of_mem mem) (one a (.head _) h ▸ nodup.1)
      rw [no, ih nodup.2 mem fun b mb => one b (.tail _ mb)]
      rfl

theorem many_known {n : Nat} {b : ByteArray} {p q : Nat} {found ys : Array Fixup} (old : ∀ f ∈ found, (rule f.kind).isSome = true)
    (h : relocEntry.many n found b p = .ok (ys, q)) : ∀ f ∈ ys, (rule f.kind).isSome = true := by
  induction n generalizing p found with
  | zero =>
    obtain ⟨rfl, rfl⟩ := get_pure.1 h
    exact old
  | succ n ih =>
    obtain ⟨f, r, one, h⟩ := get_bind.1 h
    refine ih (fun x mem => ?_) h
    rcases Array.mem_push.1 mem with mem | rfl
    · exact old x mem
    · unfold relocEntry at one
      obtain ⟨c, _, _, one⟩ := get_bind.1 one
      cases known : rule c.toNat with
      | none => simp only [known] at one; exact absurd one get_fail
      | some row =>
        simp only [known] at one
        obtain ⟨_, _, _, one⟩ := get_bind.1 one
        obtain ⟨_, _, _, one⟩ := get_bind.1 one
        by_cases adds : row.adds = true
        · rw [ite_eq_left adds] at one
          obtain ⟨_, _, _, one⟩ := get_bind.1 one
          obtain ⟨rfl, _⟩ := get_pure.1 one
          simp [known]
        · rw [ite_eq_right adds] at one
          obtain ⟨_, _, _, one⟩ := get_bind.1 one
          obtain ⟨rfl, _⟩ := get_pure.1 one
          simp [known]

theorem ReadsList.known {c : Custom} {l : Listed} (h : ReadsList c l) : ∀ f ∈ l.2, (rule f.kind).isSome = true := by
  obtain ⟨p, ys, _, read, same⟩ := h
  obtain ⟨n, r, _, read⟩ := get_bind.1 read
  intro f mem
  exact many_known (by simp) read f (by rw [← same] at mem; simpa using mem)

theorem Fields.spaced {file : ObjectFile} {size p : Nat} {fs : List Fixup} (h : Fields file size p fs) : (∀ f ∈ fs, p ≤ f.offset) ∧ Spaced fs := by
  induction fs generalizing p with
  | nil => exact ⟨by simp, .nil⟩
  | cons f fs ih =>
    obtain ⟨r, known, low, _, _, rest⟩ := h
    obtain ⟨a, b⟩ := ih rest
    have w : width f.kind = r.field.width := by simp [width, known]
    refine ⟨fun g mem => ?_, .cons (fun g mem => by rw [w]; exact a g mem) b⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact low
    · exact Nat.le_trans low (Nat.le_trans (Nat.le_add_right _ _) (a g mem))

theorem apart_cases {items : List Item} (apart : Apart items) {a b : Item} (ha : a ∈ items) (hb : b ∈ items) :
    a = b ∨ a.start+a.size ≤ b.start ∨ b.start+b.size ≤ a.start := by
  induction apart with
  | nil => cases ha
  | cons one _ ih =>
    rcases List.mem_cons.1 ha with rfl | ma <;> rcases List.mem_cons.1 hb with rfl | mb
    · exact .inl rfl
    · exact .inr (.inl (one _ mb))
    · exact .inr (.inr (one _ ma))
    · exact ih ma mb

/-- Fields in order that do not overlap within an item do not overlap at all. -/
theorem spaced_whole {items : List Item} (apart : Apart items) {fs : List Fixup} (known : ∀ f ∈ fs, (rule f.kind).isSome = true) (up : Increasing fs)
    (held : ∀ f ∈ fs, ∃ i ∈ items, i.holds f = true) (each : ∀ i ∈ items, Spaced (i.share fs)) : Spaced fs := by
  refine List.pairwise_iff_forall_sublist.2 fun {f g} sub => ?_
  have le := List.pairwise_iff_forall_sublist.1 up sub
  have mf : f ∈ fs := sub.subset (by simp)
  have mg : g ∈ fs := sub.subset (by simp)
  obtain ⟨a, ma, ha⟩ := held f mf
  obtain ⟨b, mb, hb⟩ := held g mg
  have in_a := ha
  have in_b := hb
  simp only [Item.holds, decide_eq_true_eq] at in_a in_b
  obtain ⟨r, kr⟩ := Option.isSome_iff_exists.1 (known g mg)
  have pos := width_pos kr
  rcases apart_cases apart ma mb with rfl | before | after
  · have sub' : [({ f with offset := f.offset-a.start } : Fixup), { g with offset := g.offset-a.start }].Sublist (a.share fs) := by
      have := (sub.filter a.holds).map fun f : Fixup => ({ f with offset := f.offset-a.start } : Fixup)
      simpa [Item.share, ha, hb] using this
    have := List.pairwise_iff_forall_sublist.1 (each a ma) sub'
    simp only at this
    omega
  · omega
  · omega

/-- What the sections of kind `n` have, if their items are `items`. -/
theorem shares {t : Numbered} {n : UInt8} (single : ∀ a b, isId t.sections n a = true → isId t.sections n b = true → a = b) {lists : List Listed}
    (nodup : (lists.map (·.1)).Nodup) (known : ∀ l ∈ lists, ∀ f ∈ l.2, (rule f.kind).isSome = true) (up : ∀ l ∈ lists, Increasing l.2)
    {items : List Item} (apart : Apart items) {all : Array (Array Fixup)}
    (no : (∀ l ∈ lists, isId t.sections n l.1 = false) → all.toList = items.map fun _ => #[])
    (yes : ∀ l ∈ lists, isId t.sections n l.1 = true → ∃ starts : Array Nat, starts.toList = items.map (·.start) ∧ divide starts l.2.toArray = .ok all)
    {file : ObjectFile} (fields : ∀ (i : Nat) (item : Item) xs, items[i]? = some item → all[i]? = some xs → Fields file item.size 0 xs.toList) :
    all.toList = (items.map (·.share (part (isId t.sections n) lists))).map List.toArray ∧ Spaced (part (isId t.sections n) lists) := by
  by_cases some_ : ∃ l ∈ lists, isId t.sections n l.1 = true
  · obtain ⟨l, mem, is⟩ := some_
    rw [part_one nodup mem is fun a _ e => single _ _ e is]
    obtain ⟨starts, same, run⟩ := yes l mem is
    obtain ⟨a, b⟩ := divide_share apart (by simpa using known l mem) same run fun i item xs h1 h2 f mem =>
      Fields.inside (fields i item xs h1 h2) f (by simpa using mem)
    refine ⟨a, spaced_whole apart (known l mem) (up l mem) b fun i mem => ?_⟩
    obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem mem
    have at_ : all[k]? = some (items[k].share l.2).toArray := by
      rw [← Array.getElem?_toList, a]
      simp [lt]
    simpa using (WasmLink.Parse.Fields.spaced (fields k _ _ (List.getElem?_eq_getElem lt) at_)).2
  · have none_ : ∀ l ∈ lists, isId t.sections n l.1 = false := fun l mem => by
      cases h : isId t.sections n l.1 with
      | false => rfl
      | true => exact absurd ⟨l, mem, h⟩ some_
    rw [part_none none_, no none_]
    exact ⟨by simp [Item.share], .nil⟩

#print axioms lists_read
#print axioms shares
end WasmLink.Parse
