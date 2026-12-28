import ShortReadProofs

/-! What is in memory after a loader has filled in the words of a file. The detailed description has a list of what the loader writes (`View.writes`) and a
symbolic value for each word (`View.word`). Here these are related to the memory of the file in any process (`Module.memory`). -/
namespace Short
open SystemLink (View)
open Relr

variable {b : ByteArray} {v : View} {moves : Bool} {m : Module} {find : Need → Name → Option Version → Option Definition}

/-! ## What the loader writes -/

theorem request_known (code : Nat) : SystemLink.Machine.x86.request code =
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

private theorem request_code {code : Nat} {r : SystemLink.LoaderRequest} (req : SystemLink.Machine.x86.request code = some r) :
    code = SystemLink.Machine.x86.number r := by
  unfold SystemLink.Machine.request at req
  split at req
  · cases req
  · have hit := List.find?_some req
    exact (eq_of_beq hit).symm

private theorem request_other {code : Nat} (copy : code ≠ 5) (two : code ≠ 36) : SystemLink.Machine.x86.request code = none ∨
    ∃ r, SystemLink.Machine.x86.request code = some r ∧ r ≠ .copy ∧ SystemLink.Machine.x86.written r = 8 := by
  cases req : SystemLink.Machine.x86.request code with
  | none => exact .inl rfl
  | some r =>
    have number := request_code req
    refine .inr ⟨r,rfl,?_⟩
    cases r <;> first | exact absurd number copy | exact absurd number two | exact ⟨by decide,rfl⟩

private theorem bit_three (x : Nat) : x &&& 8 = if x.testBit 3 then 8 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,show 8 = 2^3 by decide,Nat.testBit_two_pow]
  by_cases h : 3 = i
  · subst h; cases x.testBit 3 <;> simp <;> decide
  · cases x.testBit 3 <;> simp [h]
    rw [show 8 = 2^3 by decide,Nat.testBit_two_pow]; simp [h]

/-- Both agree on whether functions are bound at the start. -/
theorem linked_eager (ok : View.read b .x86 none = .ok v) : v.eager = eager b := by
  have bit : ∀ x, (x &&& 8 == 8) = (x &&& 8 != 0) ∧ (x &&& 1 == 1) = (x &&& 1 != 0) := by
    intro x
    have h8 : x &&& 8 = 0 ∨ x &&& 8 = 8 := by rw [bit_three]; cases x.testBit 3 <;> simp
    have h1 : x &&& 1 = 0 ∨ x &&& 1 = 1 := by rw [Nat.and_one_is_mod]; omega
    constructor
    · rcases h8 with h | h <;> simp [h]
    · rcases h1 with h | h <;> simp [h]
  unfold View.eager eager
  simp only [linked_tag ok,(bit _).1,(bit _).2]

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
    · by_cases short : e.code = 32
      · simp [short]
      rw [← request_known]
      simp only [copy,two,short,ite_false]
      rcases request_other copy two with none_ | ⟨q,some_,ne,eight⟩
      · rw [none_]; simp [short]; rfl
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
theorem cells_number {M : Memory} {a n : Nat} (all : ∀ i < 8, M (a+i) = some ((Word.number n).cell i)) : M.word a = some (.number (n % 2^64)) := by
  unfold Memory.word
  have first := all 0 (by decide)
  rw [Nat.add_zero] at first
  rw [first]
  show (Memory.number M a 8).map Word.number = _
  unfold Memory.number
  simp only [List.range,List.range.loop,List.foldr_cons,List.foldr_nil,all 0 (by decide),all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide),
    all 5 (by decide),all 6 (by decide),all 7 (by decide),Word.cell,Option.map_some,Option.some.injEq,Word.number.injEq]
  rw [show 2^64 = 256^8 by decide]
  -- Peel off the low byte at each step, in the order used by Memory.number.
  have byte (x d : Nat) : x % (256*d) = x % 256 + 256*(x / 256 % d) := by
    rw [Nat.mod_def x (256*d),← Nat.div_div_eq_div_mul,Nat.mul_assoc,
      Nat.mod_def (x / 256) d,Nat.mul_sub,
      ← Nat.add_sub_assoc (Nat.mul_le_mul_left 256 (Nat.mul_div_le _ _)),Nat.mod_add_div]
  simp only [Nat.pow_succ',Nat.pow_zero,Nat.mul_one,byte,Nat.div_div_eq_div_mul,Nat.div_one,Nat.mul_zero,Nat.add_zero]

omit here in
theorem cells_chosen {M : Memory} {a f : Nat} (all : ∀ i < 8, M (a+i) = some ((Word.chosen f).cell i)) : M.word a = some (.chosen f) := by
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
  have same := linked_eager ok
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

omit here in
/-- The entry behind a symbolic value of a word. -/
def Stores (e : Fixup) : View.Word → Prop
  | .fixed _ | .distance _ _ => False
  | .moved n => e.kind = 8 ∧ e.addend = n
  | .found row a => e.symbol = row ∧ (e.kind = 1 ∧ e.addend = a ∨ (e.kind = 6 ∨ e.kind = 7) ∧ a = 0)
  | .module row => e.symbol = row ∧ e.kind = 16
  | .block row a => e.symbol = row ∧ e.kind = 17 ∧ e.addend = a
  | .thread row a => e.symbol = row ∧ e.kind = 18 ∧ e.addend = a

omit here in
/-- A word with a symbolic value is one that no entry starts at, or that of an entry for this value. -/
theorem word_entry (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) {site : Nat} {w : View.Word} (at_ : v.word b site = some w) :
    (∃ p, v.offset b site 8 = some p ∧ w = .fixed (num b p 8)) ∨ ∃ e ∈ entries b, e.site = site ∧ e.width b = 8 ∧ Stores e w := by
  have r := linked_reads ok
  unfold View.word at at_
  cases hit : v.sites[site]? with
  | none =>
    simp only [hit,r.machine,Option.map_eq_some_iff] at at_
    obtain ⟨p,off,rfl⟩ := at_
    exact .inl ⟨p,off,by rw [show SystemLink.Machine.x86.format.address b p = num b p 8 from machine_read b p 8]⟩
  | some e =>
    obtain ⟨mem,rfl⟩ := (View.read_sound ok).1.listed hit
    refine .inr ⟨asFixup e,(linked_entries k ok).mem_iff.mp (List.mem_map_of_mem mem),rfl,?_⟩
    simp only [hit,r.machine,request_known] at at_
    unfold Fixup.width asFixup Stores
    by_cases c1 : e.code = 1
    · simp only [c1,ite_true,Option.some.injEq] at at_; subst at_; simp [c1]
    by_cases c5 : e.code = 5
    · simp [c5] at at_
    by_cases c6 : e.code = 6
    · simp [c6] at at_; subst at_; simp [c6]
    by_cases c7 : e.code = 7
    · simp [c7,show SystemLink.Machine.x86.distant = false by decide] at at_; subst at_; simp [c7]
    by_cases c8 : e.code = 8
    · simp [c8] at at_; subst at_; simp [c8]
    by_cases c16 : e.code = 16
    · simp [c16] at at_; subst at_; simp [c16]
    by_cases c17 : e.code = 17
    · simp [c17] at at_; subst at_; simp [c17]
    by_cases c18 : e.code = 18
    · simp [c18] at at_; subst at_; simp [c18]
    by_cases c36 : e.code = 36
    · simp [c36] at at_
    by_cases c37 : e.code = 37 <;> simp [*] at at_

/-- What the word of a symbolic value holds, if the loader finds what the entry needs. -/
theorem entry_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {e : Fixup} (mem : e ∈ entries b) (one : e.width b = 8)
    (serves : (m.filled find e).isSome = true) : ∃ w, m.filled find e = some w ∧ (m.memory find).word (m.bias+e.site) = some w.short := by
  obtain ⟨w,filled⟩ := Option.isSome_iff_exists.mp serves
  exact ⟨w,filled,filled_word here (linked_apart k ok rowed) mem one filled⟩

/-- A word that only moves with the file. -/
theorem moved_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {site n : Nat} (at_ : v.word b site = some (.moved n)) :
    (m.memory find).word (m.bias+site) = some (.number ((m.bias+n) % 2^64)) := by
  rcases word_entry k ok at_ with ⟨_,_,no⟩ | ⟨e,mem,rfl,one,kind,rfl⟩
  · cases no
  · have filled : m.filled find e = some (.number ((m.bias+e.addend) % 2^64)) := by unfold Module.filled; simp [kind]
    rw [filled_word here (linked_apart k ok rowed) mem one filled]
    simp [Word.short]

/-- A word for a name: it holds the definition that the loader finds, plus the addend, or zero for an optional name without one. -/
theorem found_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {site row a : Nat} (at_ : v.word b site = some (.found row a))
    (served : ∀ e ∈ entries b, e.site = site → e.kind ≠ 5 → e.kind ≠ 36 → (m.filled find e).isSome = true) :
    ∃ e ∈ entries b, e.site = site ∧ e.symbol = row ∧ (e.kind = 1 ∨ (e.kind = 6 ∨ e.kind = 7) ∧ a = 0) ∧
      ((∃ f, m.target find e = some f ∧ ((∃ n, f.word = .number n ∧ (m.memory find).word (m.bias+site) = some (.number ((n+a) % 2^64))) ∨
          a = 0 ∧ ∃ n, f.word = .chosen n ∧ (m.memory find).word (m.bias+site) = some (.chosen n))) ∨
        m.target find e = none ∧ (nameRow b row).bind = 2 ∧ (m.memory find).word (m.bias+site) = some (.number (a % 2^64))) := by
  rcases word_entry k ok at_ with ⟨_,_,no⟩ | ⟨e,mem,rfl,one,rfl,kind⟩
  · cases no
  · have five : e.kind ≠ 5 ∧ e.kind ≠ 36 := by omega
    obtain ⟨w,filled,holds⟩ := entry_word here k ok rowed mem one (served e mem rfl five.1 five.2)
    refine ⟨e,mem,rfl,rfl,by rcases kind with h | h <;> simp [h],?_⟩
    rw [holds]
    unfold Module.filled at filled
    rw [here] at filled
    cases target : m.target find e with
    | none =>
      refine .inr ⟨rfl,?_⟩
      by_cases weak : (nameRow b e.symbol).bind = 2
      · refine ⟨weak,?_⟩
        rcases kind with ⟨kind,rfl⟩ | ⟨kind | kind,rfl⟩ <;> simp [kind,target,weak] at filled <;> subst filled <;> rfl
      · rcases kind with ⟨kind,rfl⟩ | ⟨kind | kind,rfl⟩ <;> simp [kind,target,weak] at filled
    | some f =>
      refine .inl ⟨f,rfl,?_⟩
      cases word : f.word with
      | number n =>
        refine .inl ⟨n,rfl,?_⟩
        rcases kind with ⟨kind,rfl⟩ | ⟨kind | kind,rfl⟩ <;> simp [kind,target,word] at filled <;> subst filled <;> simp [Word.short]
      | chosen n =>
        rcases kind with ⟨kind,rfl⟩ | ⟨kind | kind,rfl⟩ <;> simp [kind,target,word] at filled
        · obtain ⟨zero,rfl⟩ := filled
          exact .inr ⟨zero,n,rfl,rfl⟩
        all_goals subst filled; exact .inr ⟨rfl,n,rfl,rfl⟩

/-- The number of a file, for `__tls_get_addr`. -/
theorem module_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {site row : Nat} (at_ : v.word b site = some (.module row))
    (served : ∀ e ∈ entries b, e.site = site → e.kind ≠ 5 → e.kind ≠ 36 → (m.filled find e).isSome = true) :
    ∃ e ∈ entries b, e.site = site ∧ e.symbol = row ∧ e.kind = 16 ∧ ((∃ f, m.target find e = some f ∧
        (m.memory find).word (m.bias+site) = some (.number (f.1.number % 2^64))) ∨
      m.target find e = none ∧ (nameRow b row).bind = 2 ∧ (m.memory find).word (m.bias+site) = some (.number 0)) := by
  rcases word_entry k ok at_ with ⟨_,_,no⟩ | ⟨e,mem,rfl,one,rfl,kind⟩
  · cases no
  · obtain ⟨w,filled,holds⟩ := entry_word here k ok rowed mem one (served e mem rfl (by omega) (by omega))
    refine ⟨e,mem,rfl,rfl,kind,?_⟩
    rw [holds]
    unfold Module.filled at filled
    rw [here] at filled
    cases target : m.target find e with
    | none =>
      by_cases weak : (nameRow b e.symbol).bind = 2 <;> simp [kind,target,weak] at filled
      subst filled
      exact .inr ⟨rfl,weak,rfl⟩
    | some f =>
      simp [kind,target] at filled
      subst filled
      exact .inl ⟨f,rfl,rfl⟩

/-- The offset of a variable in the block of its file. -/
theorem block_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {site row a : Nat} (at_ : v.word b site = some (.block row a))
    (served : ∀ e ∈ entries b, e.site = site → e.kind ≠ 5 → e.kind ≠ 36 → (m.filled find e).isSome = true) :
    ∃ e ∈ entries b, e.site = site ∧ e.symbol = row ∧ e.kind = 17 ∧ ((∃ f, m.target find e = some f ∧
        (m.memory find).word (m.bias+site) = some (.number ((f.2.value+a) % 2^64))) ∨
      m.target find e = none ∧ (nameRow b row).bind = 2 ∧ (m.memory find).word (m.bias+site) = some (.number 0)) := by
  rcases word_entry k ok at_ with ⟨_,_,no⟩ | ⟨e,mem,rfl,one,rfl,kind,rfl⟩
  · cases no
  · obtain ⟨w,filled,holds⟩ := entry_word here k ok rowed mem one (served e mem rfl (by omega) (by omega))
    refine ⟨e,mem,rfl,rfl,kind,?_⟩
    rw [holds]
    unfold Module.filled at filled
    rw [here] at filled
    cases target : m.target find e with
    | none =>
      by_cases weak : (nameRow b e.symbol).bind = 2 <;> simp [kind,target,weak] at filled
      subst filled
      exact .inr ⟨rfl,weak,rfl⟩
    | some f =>
      simp [kind,target] at filled
      subst filled
      exact .inl ⟨f,rfl,by simp [Word.short]⟩

/-- The distance of a variable from the thread pointer. -/
theorem thread_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {site row a : Nat} (at_ : v.word b site = some (.thread row a))
    (served : ∀ e ∈ entries b, e.site = site → e.kind ≠ 5 → e.kind ≠ 36 → (m.filled find e).isSome = true) :
    ∃ e ∈ entries b, e.site = site ∧ e.symbol = row ∧ e.kind = 18 ∧ ((∃ f, m.target find e = some f ∧
        (m.memory find).word (m.bias+site) = some (.number ((((f.2.value+a : Nat) : Int)-f.1.below) % 2^64).toNat)) ∨
      m.target find e = none ∧ (nameRow b row).bind = 2 ∧ (m.memory find).word (m.bias+site) = some (.number 0)) := by
  rcases word_entry k ok at_ with ⟨_,_,no⟩ | ⟨e,mem,rfl,one,rfl,kind,rfl⟩
  · cases no
  · obtain ⟨w,filled,holds⟩ := entry_word here k ok rowed mem one (served e mem rfl (by omega) (by omega))
    refine ⟨e,mem,rfl,rfl,kind,?_⟩
    rw [holds]
    unfold Module.filled at filled
    rw [here] at filled
    cases target : m.target find e with
    | none =>
      by_cases weak : (nameRow b e.symbol).bind = 2 <;> simp [kind,target,weak] at filled
      subst filled
      exact .inr ⟨rfl,weak,rfl⟩
    | some f =>
      simp only [kind,target,Option.elim,Option.some.injEq] at filled
      subst filled
      refine .inl ⟨f,rfl,?_⟩
      simp only [Word.short,Option.some.injEq,Word.number.injEq]
      omega

/-- The word for an indirect function of the file: what its resolver returns. -/
theorem indirect_word (k : Mappable moves b) (ok : View.read b .x86 none = .ok v) (rowed : Rowed b v) {e : SystemLink.Entry} (mem : e ∈ v.entries)
    (kind : v.machine.request e.code = some .indirect) : (m.memory find).word (m.bias+e.site) = some (.chosen ((m.bias+e.addend) % 2^64)) := by
  have code : e.code = 37 := by
    rw [(linked_reads ok).machine] at kind
    exact request_code kind
  exact filled_word here (linked_apart k ok rowed) (e := asFixup e) ((linked_entries k ok).mem_iff.mp (List.mem_map_of_mem mem)) (by simp [Fixup.width,asFixup,code])
    (w := .chosen ((m.bias+e.addend) % 2^64)) (by simp [Module.filled,asFixup,code])

end Short
