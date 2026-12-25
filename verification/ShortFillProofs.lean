import ShortReadProofs

/-! What is in memory after a loader has filled in the words of a file. The detailed description has a list of what the loader writes (`View.writes`) and a
symbolic value for each word (`View.word`). Here these are related to the memory of the file in any process (`Module.memory`). -/
namespace Short
open SystemLink (View)
open Relr

variable {b : ByteArray} {v : View} {moves : Bool} {m : Module} {find : Need → Name → Option Version → Option Definition}

/-! ## What the loader writes -/

private theorem request_known (code : Nat) : SystemLink.Machine.x86.request code =
    if code = 1 then some .pointer else if code = 5 then some .copy else if code = 6 then some .slot else if code = 7 then some .jump else
    if code = 8 then some .relative else if code = 16 then some .module else if code = 17 then some .block else if code = 18 then some .thread else
    if code = 36 then some .descriptor else if code = 37 then some .indirect else none := by
  by_cases small : code < 38
  · have all : ∀ c < 38, SystemLink.Machine.x86.request c =
        if c = 1 then some .pointer else if c = 5 then some .copy else if c = 6 then some .slot else if c = 7 then some .jump else
        if c = 8 then some .relative else if c = 16 then some .module else if c = 17 then some .block else if c = 18 then some .thread else
        if c = 36 then some .descriptor else if c = 37 then some .indirect else none := by decide
    exact all code small
  · have ne : ∀ n < 38, code ≠ n := fun n lt => by omega
    simp only [ne 1 (by decide),ne 5 (by decide),ne 6 (by decide),ne 7 (by decide),ne 8 (by decide),ne 16 (by decide),ne 17 (by decide),ne 18 (by decide),
      ne 36 (by decide),ne 37 (by decide),ite_false]
    unfold SystemLink.Machine.request
    split
    · rfl
    · rw [List.find?_eq_none]
      intro r _
      cases r <;> simp [SystemLink.Machine.number] <;> omega

private theorem request_other {code : Nat} (copy : code ≠ 5) (two : code ≠ 36) : SystemLink.Machine.x86.request code = none ∨
    ∃ r, SystemLink.Machine.x86.request code = some r ∧ r ≠ .copy ∧ SystemLink.Machine.x86.written r = 8 := by
  rw [request_known]
  repeat' split
  all_goals first | contradiction | exact .inl rfl | exact .inr ⟨_,rfl,by decide,by decide⟩

private theorem bit_three (x : Nat) : x &&& 8 = if x.testBit 3 then 8 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show 8 = 2^3 by decide,Nat.testBit_two_pow]
  by_cases h : 3 = i
  · subst h; cases x.testBit 3 <;> simp <;> decide
  · cases x.testBit 3 <;> simp [h]
    rw [show 8 = 2^3 by decide,Nat.testBit_two_pow]; simp [h]

/-- A copy names a row of the table of symbols that is in the file. -/
def Rowed (b : ByteArray) (v : View) : Prop := ∀ e ∈ v.entries, e.code = 5 → (v.symbol b e.row).isSome = true

/-- Both descriptions give an entry the same width. -/
theorem linked_width (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {e : SystemLink.Entry} (mem : e ∈ v.entries) :
    v.written b e = (asFixup e).width b := by
  have r := (linked_reads ok)
  unfold View.written Fixup.width asFixup
  rw [r.machine,request_known]
  by_cases copy : e.code = 5
  · obtain ⟨s,at_⟩ := Option.isSome_iff_exists.mp (rowed e mem copy)
    unfold View.symbol at at_
    simp only [r.machine,linked_tag ok,Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
    obtain ⟨t,tag6,p,off,_⟩ := at_
    have off' : Mapping.mapRange v.segments b.size (t+24*e.row) 24 = some p := off
    have there := range_stored k r off' (i := 0) (.inr rfl)
    simp only [Nat.add_zero] at there
    have fields : SystemLink.Machine.x86.format.readSymbol b p = (num b p 4,num b (p+4) 1,num b (p+5) 1,num b (p+6) 2,num b (p+8) 8,num b (p+16) 8) := readSymbol_parts b p
    simp only [copy,linked_tag ok,tag6,Option.bind_eq_bind,Option.bind_some,off,fields,nameRow,Option.getD_some,there]
    rfl
  · by_cases two : e.code = 36
    · simp [two]; rfl
    · rw [← request_known]
      simp only [copy,two,ite_false]
      rcases request_other copy two with none_ | ⟨q,some_,ne,eight⟩
      · rw [none_]; rfl
      · rw [some_]; cases q <;> first | exact absurd rfl ne | exact eight

/-- No two entries fill in the same byte. -/
theorem linked_apart (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) :
    (entries b).Pairwise fun e f => e.site+e.width b ≤ f.site ∨ f.site+f.width b ≤ e.site := by
  have apart := (View.read_sound ok).1.apart
  unfold View.writes at apart
  have apart := (List.pairwise_append.mp apart).1
  refine (List.Perm.pairwise_iff (fun h => h.symm) (linked_entries k ok)).mp ?_
  rw [List.pairwise_map] at apart ⊢
  refine apart.imp_of_mem fun {e f} he hf h => ?_
  rw [linked_width k ok rowed he,linked_width k ok rowed hf] at h
  exact h

/-! ## The bytes of an entry -/

theorem entry_found : ∀ {es : List Fixup}, (es.Pairwise fun e f => e.site+e.width b ≤ f.site ∨ f.site+f.width b ≤ e.site) → ∀ {e : Fixup}, e ∈ es → ∀ {q : Nat},
    e.site ≤ q → q < e.site+e.width b → es.find? (fun e => decide (e.site ≤ q) && decide (q < e.site+e.width b)) = some e
  | f :: es, apart, e, mem, q, low, high => by
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp [low,high]
    · have := first e mem
      rw [show (decide (f.site ≤ q) && decide (q < f.site+f.width b)) = false by simp; omega]
      exact entry_found rest mem low high

variable (here : m.file = b)
include here

/-- The bytes of an entry's word have what the loader puts there. -/
theorem filled_byte (apart : (entries b).Pairwise fun e f => e.site+e.width b ≤ f.site ∨ f.site+f.width b ≤ e.site) {e : Fixup} (mem : e ∈ entries b)
    {i : Nat} (lt : i < e.width b) : m.memory find (m.bias+e.site+i) = (m.filled find e).map (·.cell i) := by
  unfold Module.memory
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),here,show m.bias+e.site+i-m.bias = e.site+i by omega,
    entry_found apart mem (q := e.site+i) (by omega) (by omega)]
  simp only [Nat.add_sub_cancel_left]

omit here in
private theorem cells_number {M : Memory} {a n : Nat} (all : ∀ i < 8, M (a+i) = some ((Word.number n).cell i)) : M.word a = some (.number (n % 2^64)) := by
  unfold Memory.word
  have first := all 0 (by decide)
  rw [Nat.add_zero] at first
  rw [first]
  show (Memory.number M a 8).map Word.number = _
  unfold Memory.number
  simp only [List.range,List.range.loop,List.foldr_cons,List.foldr_nil,all 0 (by decide),all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide),
    all 5 (by decide),all 6 (by decide),all 7 (by decide),Word.cell,Option.map_some,Option.some.injEq,Word.number.injEq]
  omega

omit here in
private theorem cells_chosen {M : Memory} {a f : Nat} (all : ∀ i < 8, M (a+i) = some ((Word.chosen f).cell i)) : M.word a = some (.chosen f) := by
  unfold Memory.word
  have first := all 0 (by decide)
  rw [Nat.add_zero] at first
  rw [first]
  have every : ((List.range 8).all fun i => M (a+i) == some (.chosen f i)) = true := by
    rw [List.all_eq_true]
    intro i hi
    rw [all i (List.mem_range.mp hi)]
    exact beq_self_eq_true _
  show (if _ then _ else _) = _
  simp only [every,ite_true]

/-- A number wraps around in a word. -/
def Word.short : Word → Word
  | .number n => .number (n % 2^64)
  | .chosen f => .chosen f

/-- The word of an entry holds what the loader puts there. -/
theorem filled_word (apart : (entries b).Pairwise fun e f => e.site+e.width b ≤ f.site ∨ f.site+f.width b ≤ e.site) {e : Fixup} (mem : e ∈ entries b)
    (one : e.width b = 8) {w : Word} (filled : m.filled find e = some w) : (m.memory find).word (m.bias+e.site) = some w.short := by
  have all : ∀ i < 8, m.memory find (m.bias+e.site+i) = some (w.cell i) := fun i lt => by rw [filled_byte here apart mem (by omega),filled]; rfl
  cases w with
  | number n => exact cells_number all
  | chosen f => exact cells_chosen all

/-! ## Bytes that stay -/

/-- Bytes that no write of the loader touches are those of the file. -/
theorem still_byte (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {a n : Nat} (still : ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1)
    {i : Nat} (lt : i < n) : m.memory find (m.bias+a+i) = (mapped b (a+i)).map .byte := by
  have r := (linked_reads ok)
  unfold View.writes at still
  have none_ : (entries b).find? (fun e => decide (e.site ≤ a+i) && decide (a+i < e.site+e.width b)) = none := by
    rw [List.find?_eq_none]
    intro f mem
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((linked_entries k ok).mem_iff.mpr mem)
    have := still _ (List.mem_append_left _ (List.mem_map_of_mem he))
    rw [linked_width k ok rowed he] at this
    simp only [Bool.and_eq_true,decide_eq_true_eq,not_and]
    show e.site ≤ a+i → ¬ a+i < e.site+(asFixup e).width b
    omega
  have same : v.eager = eager b := by
    have bit : ∀ x, (x &&& 8 == 8) = (x &&& 8 != 0) ∧ (x &&& 1 == 1) = (x &&& 1 != 0) := by
      intro x
      have h8 : x &&& 8 = 0 ∨ x &&& 8 = 8 := by rw [bit_three]; cases x.testBit 3 <;> simp
      have h1 : x &&& 1 = 0 ∨ x &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
      constructor
      · rcases h8 with h | h <;> simp [h]
      · rcases h1 with h | h <;> simp [h]
    unfold View.eager eager
    simp only [linked_tag ok,(bit _).1,(bit _).2]
  unfold Module.memory
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),here,show m.bias+a+i-m.bias = a+i by omega,none_]
  dsimp only
  split
  · next hit =>
    exfalso
    simp only [Bool.and_eq_true,Bool.not_eq_true',Option.any_eq_true,decide_eq_true_eq] at hit
    obtain ⟨⟨late,jumps⟩,t,got,low,high⟩ := hit
    obtain ⟨j,at_⟩ := Option.isSome_iff_exists.mp jumps
    have := still (t+8,16) (List.mem_append_right _ (by
      rw [same,late]
      simp only [Bool.false_eq_true,ite_false]
      refine List.mem_append_left _ ?_
      simp only [r.machine,linked_tag ok,at_,Option.bind_some]
      rw [ite_eq_right_iff.mpr (fun h => by cases h),got]
      simp [SystemLink.Machine.slotHeader]
      decide))
    dsimp only at this
    omega
  · rfl

/-- A number in bytes that stay. -/
theorem still_number (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {a n p : Nat} (still : ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+n ≤ w.1)
    (at_ : v.offset b a n = some p) : (m.memory find).number (m.bias+a) n = some (num b p n) := by
  have r := (linked_reads ok)
  have all : ∀ i ∈ List.range n, m.memory find (m.bias+a+i) = some (.byte (byte b (p+i))) := fun i hi => by
    rw [still_byte here k ok rowed still (List.mem_range.mp hi),range_mapped k r at_ (List.mem_range.mp hi)]; rfl
  unfold Memory.number num
  generalize List.range n = is at all
  induction is with
  | nil => rfl
  | cons i is ih => simp only [List.foldr_cons,ih fun j hj => all j (List.mem_cons_of_mem _ hj),all i List.mem_cons_self]

/-- A word that stays. -/
theorem still_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {a p : Nat} (still : ∀ w ∈ v.writes b, w.1+w.2 ≤ a ∨ a+8 ≤ w.1)
    (at_ : v.offset b a 8 = some p) : (m.memory find).word (m.bias+a) = some (.number (num b p 8)) := by
  have first := still_byte (find := find) here k ok rowed still (i := 0) (by decide)
  have there := range_mapped k (linked_reads ok) at_ (i := 0) (by decide)
  rw [Nat.add_zero] at first there
  unfold Memory.word
  rw [Nat.add_zero] at first
  rw [first,there]
  show (Memory.number _ _ 8).map _ = _
  rw [still_number here k ok rowed still at_]
  rfl

end Short
