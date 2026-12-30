import ShortScriptProofs
import ShortLateProofs

/-! `Orders` as a whole follows from the detailed description, apart from what `TidyFile` lists. -/
namespace Short
open SystemLink (View)
open SystemLink.Meaning
open Relr

variable {c : Case} {moves : Bool}

/-- What the short description asks of tags, headers and rows, and the detailed one doesn't say. -/
structure TidyFile (c : Case) : Prop where
  /-- The detailed one also accepts DT_TEXTREL, and tags for other machines or without an effect. -/
  tags : ∀ t ∈ tags c.bytes, t.1 ∈ knownTags
  writable : (tag c.bytes 30).getD 0 &&& 4 = 0
  /-- The loader ignores what other headers have in the file. -/
  sizes : ∀ h ∈ headers c.bytes, h.kind ∉ [1,2,3,4,6,7,0x6474e550,0x6474e553] → h.stored ≤ h.size
  /-- A header of an unknown kind has nothing in the file, or it is in memory too. -/
  kinds : ∀ h ∈ headers c.bytes, h.stored = 0 ∨ h.kind = 1 ∨ [2,3,4,6,7,0x6474e550,0x6474e552,0x6474e553].contains h.kind = true ∨
    ∃ l ∈ loads c.bytes, l.address ≤ h.address ∧ h.address+h.stored ≤ l.address+l.stored ∧ h.offset+l.address = l.offset+h.address
  /-- The count of rows is a choice of the detailed one. Without rows, it says nothing about their size, or about the first one. -/
  count : c.places.count ≠ 0
  dynamic : Short.tags c.bytes ≠ []

/-- The conditions of the detailed description that `Orders` needs. -/
structure OrderedCase (c : Case) : Prop where
  loaded : c.loaded = true
  aliases : c.aliases = true
  fillable : c.fillable = true
  bindable : c.bindable = true
  counted : c.counted = true
  answerable : c.answerable = true
  requests : c.requests = true
  versioned : c.versioned = true
  spelled : c.spelled = true
  hashed : c.hashed = true
  headers : c.headers = true

namespace Loaded

theorem entry_of (h : Loaded c moves) {f : Fixup} (mem : f ∈ entries c.bytes) : ∃ e ∈ c.view.entries, asFixup e = f :=
  List.mem_map.mp ((linked_entries h.mappable h.read).mem_iff.mpr mem)

private theorem nonzero {f : Fixup} (mem : f ∈ entries b) : f.kind ≠ 0 := by
  unfold entries at mem
  have part : ∀ t size, f ∈ ((tag b t).elim [] fun a => (records b a ((tag b size).getD 0)).filter (·.kind != 0)) → f.kind ≠ 0 := by
    intro t size mem
    cases h : tag b t with
    | none => rw [h] at mem; cases mem
    | some a => rw [h] at mem; simpa using (List.mem_filter.mp mem).2
  have packs : ∀ (n a next : Nat), f ∈ packed b a n next → f.kind = 8 := by
    intro n
    induction n with
    | zero => intro a next mem; simp [packed] at mem
    | succ n ih =>
      intro a next mem
      rw [packed] at mem
      dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · rfl
        · exact ih _ _ mem
      · rcases List.mem_append.mp mem with mem | mem
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem; rfl
        · exact ih _ _ mem
  rcases List.mem_append.mp mem with mem | mem
  · rcases List.mem_append.mp mem with mem | mem
    · cases h : tag b 36 with
      | none => rw [h] at mem; cases mem
      | some a => rw [h] at mem; rw [packs _ _ _ mem]; decide
    · exact part _ _ mem
  · exact part _ _ mem

theorem known (h : Loaded c moves) (o : OrderedCase c) : ∀ e ∈ entries c.bytes, [8,37].contains e.kind ∧ e.symbol = 0 ∨ [16,17,18,36].contains e.kind ∨ [1,5,6,7,32,33].contains e.kind ∧ e.symbol ≠ 0 := by
  intro f mem
  have some_ := nonzero mem
  obtain ⟨e,he,rfl⟩ := h.entry_of mem
  have ok := List.all_eq_true.mp o.answerable e he
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true'] at ok
  obtain ⟨⟨kinds,_⟩,row⟩ := ok
  have request : c.view.machine.request e.code = SystemLink.Machine.x86.request e.code := by rw [(linked_reads h.read).machine]
  have nameless : e.code = 8 ∨ e.code = 37 → e.row = 0 := by
    intro kind
    have ok := o.requests
    unfold Case.requests at ok
    rw [o.loaded] at ok
    simp only [Bool.not_true,Bool.false_eq_true,ite_false,Bool.and_eq_true] at ok
    have := List.all_eq_true.mp ok.1 e he
    rw [request] at this
    rcases kind with kind | kind <;> rw [kind] at this <;> simpa [SystemLink.Machine.request,SystemLink.LoaderRequest.all,SystemLink.Machine.number] using this
  show [8,37].contains e.code ∧ e.row = 0 ∨ [16,17,18,36].contains e.code ∨ [1,5,6,7,32,33].contains e.code ∧ e.row ≠ 0
  have some_ : e.code ≠ 0 := some_
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at kinds ⊢
  simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at row
  omega

theorem plain (h : Loaded c moves) (o : OrderedCase c) : ∀ e ∈ entries c.bytes, [6,7,16].contains e.kind → e.addend = 0 := by
  intro f mem kind
  obtain ⟨e,he,rfl⟩ := h.entry_of mem
  have ok := o.bindable
  unfold Case.bindable at ok
  simp only [Bool.and_eq_true] at ok
  have := List.all_eq_true.mp ok.1.1 e he
  rw [(linked_reads h.read).machine] at this
  have kind : e.code = 6 ∨ e.code = 7 ∨ e.code = 16 := by simpa [asFixup] using kind
  show e.addend = 0
  rcases kind with kind | kind | kind <;> rw [kind] at this <;> simpa [SystemLink.Machine.request,SystemLink.LoaderRequest.all,SystemLink.Machine.number] using this

theorem unnamed (h : Loaded c moves) (o : OrderedCase c) (t : TidyFile c) : (nameRow c.bytes 0).bind = 0 := by
  have ok := o.versioned
  unfold Case.versioned at ok
  simp only [Bool.and_eq_true] at ok
  have ok := ok.2
  rw [show (c.places.count == 0) = false by simpa using t.count,Bool.false_or] at ok
  obtain ⟨⟨info,other,size⟩,at_,zero⟩ := any_some ok
  rw [(linked_attributes h.mappable h.read at_).1]
  simpa using zero

theorem counted (h : Loaded c moves) (o : OrderedCase c) :
    ∀ e ∈ (((tag c.bytes 7).elim [] fun a => records c.bytes a ((tag c.bytes 8).getD 0)).take ((tag c.bytes 0x6ffffff9).getD 0)), e.kind = 8 := by
  have ok := o.counted
  unfold Case.counted at ok
  simp only [linked_tag h.read] at ok
  cases count : tag c.bytes 0x6ffffff9 with
  | none => simp
  | some n =>
    simp only [count,Option.all_some] at ok
    split at ok
    · rename_i table size at_ sized
      rw [at_,sized]
      simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
      intro e mem
      obtain ⟨i,lt,same⟩ := List.mem_take_iff_getElem.mp mem
      have len : (records c.bytes table size).length = size/24 := by simp [records]
      simp only [Option.elim,Option.getD_some] at lt same
      have word := beq_iff_eq.mp (ok.2 i (by omega))
      have site : (records c.bytes table size)[i].kind = wordAt c.bytes (table+24*i+8) % 2^32 := by simp [records]
      rw [← same,site,h.word_file word]
    · rename_i no
      have : n = 0 := by simpa using ok
      rw [this]; simp

theorem headed (h : Loaded c moves) (o : OrderedCase c) (t : TidyFile c) : ∀ g ∈ headers c.bytes, g.stored ≤ g.size ∧ (g.kind = 4 ∨ g.kind = 0x6474e553 → g.size = g.stored) ∧
    (g.stored = 0 ∨ ∃ l ∈ loads c.bytes, l.address ≤ g.address ∧ g.address+g.stored ≤ l.address+l.stored ∧ g.offset+l.address = l.offset+g.address) := by
  intro g mem
  have ok := o.headers
  unfold Case.headers at ok
  simp only [Bool.and_eq_true] at ok
  have r := linked_reads h.read
  have each := List.all_eq_true.mp ok.2 (g.segment,g.flags,g.align) (by rw [r.access]; exact List.mem_map_of_mem mem)
  simp only [Header.segment,Bool.and_eq_true] at each
  have near := each.1.1.1.1.1.2
  have whole := each.1.1.1.1.2
  have thread := each.1.1.2
  have same : [2,3,4,6,0x6474e550,0x6474e553].contains g.kind = true → g.stored = g.size := fun kind => by simpa only [kind,Bool.not_true,Bool.false_or,beq_iff_eq] using whole
  have notes : g.kind = 4 ∨ g.kind = 0x6474e553 → g.size = g.stored := fun kind => (same (by rcases kind with kind | kind <;> rw [kind] <;> decide)).symm
  have fits : g.stored ≤ g.size := by
    by_cases one : [2,3,4,6,0x6474e550,0x6474e553].contains g.kind = true
    · exact Nat.le_of_eq (same one)
    by_cases seven : g.kind = 7
    · simp only [seven,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at thread
      exact of_decide_eq_true thread.1.1
    by_cases load : g.kind = 1
    · exact (h.mappable.fits g (mem_loads.mpr ⟨mem,load⟩)).2.1
    · refine t.sizes g mem fun known => ?_
      simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at one known
      omega
  refine ⟨fits,notes,?_⟩
  rcases t.kinds g mem with none_ | load | kind | there
  · exact .inl none_
  · exact .inr ⟨g,mem_loads.mpr ⟨mem,load⟩,Nat.le_refl _,Nat.le_refl _,rfl⟩
  · simp only [kind,Bool.not_true,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at near
    rcases near with none_ | near
    · exact .inl none_
    · obtain ⟨l,ml,low,_,high,_,at_⟩ := offset_header r near
      exact .inr ⟨l,ml,low,high,by omega⟩
  · exact .inr there

/-- All of `Orders`. -/
theorem orders (h : Loaded c moves) (o : OrderedCase c) (t : TidyFile c) : Orders c.bytes := by
  have textrel : tag c.bytes 22 = none := by
    cases at_ : tag c.bytes 22 with
    | none => rfl
    | some v => exact absurd (t.tags _ (lookup_mem at_)) (by simp [knownTags])
  have rela : ∀ n ∈ tag c.bytes 20, n = 7 := by
    have ok := o.bindable
    unfold Case.bindable at ok
    simp only [Bool.and_eq_true,linked_tag h.read] at ok
    intro n mem
    rw [show tag c.bytes 20 = some n from mem] at ok
    simpa using ok.1.2
  refine ⟨h.known o,fun _ _ _ => h.unnamed o t,h.plain o,h.apart o.aliases,h.writable o.aliases o.fillable textrel t.writable,h.counted o,
    h.sizes o.hashed t.count fun _ => rela,t.tags,h.inside o.spelled,h.searchable o.hashed t.dynamic,h.headed o t,h.directory t.tags⟩

end Loaded
end Short
