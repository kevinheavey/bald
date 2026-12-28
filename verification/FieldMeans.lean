import SystemLinkMeaning

/-! Fields that hold the value of a relocation's rule meet the claim about whole links (`Case.field`). `x` is the value, and the address that it was computed from is one that the
name stands for. The proofs about Bald's code (`Apply.written`) say that a field holds this value. -/
namespace FieldMeans
open SystemLink SystemLink.Meaning
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {fit : Fit}

/-- The field at address `a` has these bytes of a value, for good. -/
structure Holds (c : Case) (a width : Nat) (x : Int) : Prop where
  number : c.number a width = some (CoreLink.Patch.word width x)
  still : c.file.still a width = true

private theorem twice_half {w : Nat} (pos : 0 < w) : (2 : Int)^(8*w) = 2 * 2^(8*w-1) := by
  rw [← Int.pow_succ', Nat.sub_add_cancel (by omega)]

/-- Reading a signed number back. -/
theorem signed_back {w : Nat} {x : Int} (small : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (low : -2^(8*w-1) ≤ x) (high : x < 2^(8*w-1)) : Case.signed w (CoreLink.Patch.word w x) = x := by
  have twice := twice_half (w := w) (by omega)
  unfold Case.signed CoreLink.Patch.word
  simp only [← Int.ofNat_lt, Int.natCast_pow, show ((2 : Nat) : Int) = 2 from rfl]
  by_cases h : 0 ≤ x
  · rw [Int.emod_eq_of_lt h (by omega), ite_eq_left (by omega), Int.toNat_of_nonneg h]
  · rw [Int.emod_eq_add_self_emod, Int.emod_eq_of_lt (by omega) (by omega), ite_eq_right (by omega)]
    omega

theorem target_back {a : Nat} {A y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+A-a) % 2^64) : (((a : Int)+y-A) % 2^64).toNat = S := by omega

/-- What the claim asks of a distance in a field. In a file that can move, no distance leads to a number (`Case.immobile`). -/
def Reaches (c : Case) (file : Nat) (d : Contribution) (r : Reloc) (S : Nat) : Prop :=
  if (r.offset != 0 && d.code && [0xe8,0xe9].contains (Relr.Elf.bytes d.data (r.offset-1)) && r.addend == -4) = true then c.reaches (c.link.key file r.symbol) S = true
  else c.immobile (c.link.key file r.symbol) = false ∧ c.stands (c.link.key file r.symbol) S (if d.code then r.addend+4 else r.addend) (d.code || c.plan.kind (c.link.key file r.symbol) != 3) = true

/-- **A distance from the field to the symbol.** -/
theorem relative {w : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64)
    (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y) (ok : Reaches c file d r S) :
    c.field base file d r (.whole .relative w fit) = some (r.offset,w) := by
  unfold Reaches at ok
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,signed_back width low high,target_back small same,Bool.true_and]
  split at ok <;> rename_i h
  · simp only [h,ite_true,ok]
  · simp only [h,Bool.false_eq_true,ite_true,ite_false,ok.1,ok.2,Bool.not_false,Bool.true_and]

/-- **A distance to a function**, perhaps by its entry in the PLT. -/
theorem branch {w : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64)
    (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y) (ok : c.reaches (c.link.key file r.symbol) S (r.addend+4) = true) :
    c.field base file d r (.whole .branch w fit) = some (r.offset,w) := by
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,signed_back width low high,target_back small same,Bool.true_and,ok,ite_true]

/-- A distance from the start of the GOT to the symbol. -/
theorem from_table {w table : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-table) % 2^64)
    (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y) (at_ : c.table = some table)
    (moves : c.immobile (c.link.key file r.symbol) = false) (ok : c.stands (c.link.key file r.symbol) S r.addend true = true) : c.field base file d r (.whole .fromTable w fit) = some (r.offset,w) := by
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,signed_back width low high,at_,target_back small same,Bool.true_and,moves,Bool.not_false,ok,ite_true]

/-- A distance from the start of the GOT to a function, perhaps by its entry in the PLT. -/
theorem branch_table {w table : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-table) % 2^64)
    (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y) (at_ : c.table = some table)
    (ok : c.reaches (c.link.key file r.symbol) S r.addend = true) : c.field base file d r (.whole .branchFromTable w fit) = some (r.offset,w) := by
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,signed_back width low high,at_,target_back small same,Bool.true_and,ok,ite_true]

/-- A distance from the start of the GOT to a word with the address of the symbol. -/
theorem slot_table {w table : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-table) % 2^64)
    (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y) (at_ : c.table = some table)
    (ok : c.points S (c.link.key file r.symbol) 0 = true) : c.field base file d r (.whole (.slotOffset .address) w fit) = some (r.offset,w) := by
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,signed_back width low high,at_,target_back small same,Bool.true_and,ok,ite_true]

/-- A distance from the field to the start of the GOT. -/
theorem table_relative {w : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64)
    (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y) (at_ : c.places.edge["_GLOBAL_OFFSET_TABLE_"]? = some S) :
    c.field base file d r (.whole .tableRelative w fit) = some (r.offset,w) := by
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,signed_back width low high,at_,target_back small same,Bool.true_and,beq_self_eq_true,ite_true]

/-- **A word with an address** that the loader changes if the file can move. -/
theorem word {fit : Fit} {n : Nat} (number : c.number (base+r.offset) 8 = some n) (ok : c.points (base+r.offset) (c.link.key file r.symbol) r.addend = true) :
    c.field base file d r (.whole .address 8 fit) = some (r.offset,8) := by
  unfold Case.field
  simp [Rule.whole,number,ok]

/-- **An address in a smaller field**, which the loader can't change: the file is not moved, or the address is a number. -/
theorem address {w : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4) {x : Int} (small : S < 2^64) (same : x % 2^64 = ((S : Int)+r.addend) % 2^64)
    (range : fit = .signed ∧ -2^(8*w-1) ≤ x ∧ x < 2^(8*w-1) ∨ fit = .unsigned ∧ 0 ≤ x ∧ x < 2^(8*w) ∨ fit = .either ∧ -2^(8*w-1) ≤ x ∧ x < 2^(8*w))
    (holds : Holds c (base+r.offset) w x) (stays : c.view.kind = 2 ∨ c.immobile (c.link.key file r.symbol) = true) (ok : c.stands (c.link.key file r.symbol) S r.addend true = true) :
    c.field base file d r (.whole .address w fit) = some (r.offset,w) := by
  have not8 : (w == 8) = false := by rcases width with rfl | rfl | rfl <;> rfl
  have back {y : Int} (h : y % 2^64 = x % 2^64) : ((y-r.addend) % 2^64).toNat = S := by omega
  have way : (fit != .signed) = true ∧ (((CoreLink.Patch.word w x : Nat) : Int)) = x ∨ (fit != .unsigned) = true ∧ Case.signed w (CoreLink.Patch.word w x) = x := by
    have pos (h : 0 ≤ x) (h' : x < 2^(8*w)) : ((CoreLink.Patch.word w x : Nat) : Int) = x := by
      change ((x % (2 : Int)^(8*w)).toNat : Int) = x
      rw [Int.emod_eq_of_lt h h', Int.toNat_of_nonneg h]
    have neg (h : -2^(8*w-1) ≤ x) (h' : x < 2^(8*w-1)) := signed_back (by omega) h h'
    rcases range with ⟨rfl,l,h⟩ | ⟨rfl,l,h⟩ | ⟨rfl,l,h⟩
    · exact .inr ⟨rfl,neg l h⟩
    · exact .inl ⟨rfl,pos l h⟩
    · by_cases p : 0 ≤ x
      · exact .inl ⟨rfl,pos p h⟩
      · refine .inr ⟨rfl,neg l ?_⟩
        have : (0 : Int) < 2^(8*w-1) := Int.pow_pos (by decide)
        omega
  have stays : (c.view.kind == 2 || c.immobile (c.link.key file r.symbol)) = true := by rcases stays with h | h <;> simp [h]
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,not8,Bool.false_eq_true,ite_false,stays,Bool.true_and]
  rcases way with ⟨f,e⟩ | ⟨f,e⟩ <;> simp only [f,e,back rfl,ok,Bool.true_and,Bool.or_true,Bool.true_or,ite_true]

/-- **A distance to a word of the GOT**, in an instruction that is as in the input. The word has the address of the symbol. -/
theorem slot {fit : Fit} {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31)
    (holds : Holds c (base+r.offset) 4 y) (kept : 2 ≤ r.offset → c.number (base+r.offset-2) 1 = some (Relr.Elf.bytes d.data (r.offset-2)))
    (ok : c.points S (c.link.key file r.symbol) 0 = true) : c.field base file d r (.whole (.slotRelative .address) 4 fit) = some (r.offset,4) := by
  have back := target_back small same
  have read := signed_back (w := 4) (by omega) (x := y) low high
  unfold Case.field
  simp only [Rule.whole,holds.number,holds.still,bind,Option.bind_some,read,back,Bool.true_and,ok]
  by_cases two : 2 ≤ r.offset
  · simp only [kept two,Option.getD_some]
    generalize Relr.Elf.bytes d.data (r.offset-2) = op
    generalize Relr.Elf.bytes d.data (r.offset-1) = m
    rw [ite_eq_right (by intro h; simp only [Bool.and_eq_true,beq_iff_eq] at h; omega),ite_eq_right (by intro h; simp only [Bool.and_eq_true,beq_iff_eq] at h; omega),
      ite_eq_right (by intro h; simp only [Bool.and_eq_true,beq_iff_eq] at h; omega),ite_eq_right ?_]
    · simp
    intro h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    have h := h.2
    split at h
    · simp at h
    · simp at h
    · split at h
      · rename_i t
        simp only [decide_eq_true_eq] at t
        simp only [Option.some.injEq,Prod.mk.injEq] at h
        omega
      · cases h
  · simp [two]

/-! ## The rules of x86-64 -/

/-- The linker's value for the symbol is one that the claim allows for this relocation. -/
def Meant (c : Case) (base file : Nat) (d : Contribution) (r : Reloc) (m : SystemLink.Meaning) (rule : Rule) : Prop :=
  let k := c.link.key file r.symbol
  match rule.value with
  | .address => if rule.width = 8 then c.points (base+r.offset) k r.addend = true else m.symbol < 2^64 ∧ (c.view.kind = 2 ∨ c.immobile k = true) ∧ c.stands k m.symbol r.addend true = true
  | .relative => m.symbol < 2^64 ∧ Reaches c file d r m.symbol
  | .branch => m.branch < 2^64 ∧ c.reaches k m.branch (r.addend+4) = true
  | .fromTable => m.symbol < 2^64 ∧ c.table = some m.table ∧ c.immobile k = false ∧ c.stands k m.symbol r.addend true = true
  | .branchFromTable => m.branch < 2^64 ∧ c.table = some m.table ∧ c.reaches k m.branch r.addend = true
  | .slotOffset .address => m.slot .address < 2^64 ∧ c.table = some m.table ∧ c.points (m.slot .address) k 0 = true
  | .tableRelative => m.table < 2^64 ∧ c.places.edge["_GLOBAL_OFFSET_TABLE_"]? = some m.table
  | .slotRelative .address => rule.width = 4 ∧ m.slot .address < 2^64 ∧ c.points (m.slot .address) k 0 = true ∧
      (2 ≤ r.offset → c.number (base+r.offset-2) 1 = some (Relr.Elf.bytes d.data (r.offset-2)))
  | _ => False

/-- Values that are equal modulo 2^64 have the same bytes. -/
theorem word_same {w : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {x y : Int} (same : y % 2^64 = x % 2^64) : CoreLink.Patch.word w x = CoreLink.Patch.word w y := by
  have dvd : (2 : Int)^(8*w) ∣ 2^64 := Int.ofNat_dvd.mpr (Nat.pow_dvd_pow 2 (by omega))
  exact congrArg Int.toNat ((Int.emod_emod_of_dvd x dvd).symm.trans
    ((congrArg (· % (2 : Int)^(8*w)) same.symm).trans (Int.emod_emod_of_dvd y dvd)))

/-- A distance that fits, as the instruction sees it. -/
theorem ranged {w : Nat} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) {value : Value} {fit : Fit} {v : Int} (kind : fit = .signed ∨ w = 8)
    (fits : (Rule.whole value w fit).holds (reduce fit v) = true) : ∃ y : Int, y % 2^64 = v % 2^64 ∧ -2^(8*w-1) ≤ y ∧ y < 2^(8*w-1) := by
  refine ⟨reduce .signed v,by simpa using reduce_exact .signed v 8,?_⟩
  rcases kind with rfl | rfl
  · unfold Rule.holds CoreLink.Patch.Fit.within Rule.whole at fits
    dsimp only at fits
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    replace fits := fits.1
    rw [twice_half (w := w) (by omega)] at fits
    omega
  · simp only [reduce,Nat.reduceMul,Nat.reduceSub,Int.reducePow]
    omega

theorem address_range {w : Nat} {fit : Fit} {v : Int} (width : w = 1 ∨ w = 2 ∨ w = 4) (kind : fit = .signed ∨ fit = .unsigned ∨ fit = .either)
    (fits : (Rule.whole .address w fit).holds (reduce fit v) = true) : fit = .signed ∧ -2^(8*w-1) ≤ reduce fit v ∧ reduce fit v < 2^(8*w-1) ∨
      fit = .unsigned ∧ 0 ≤ reduce fit v ∧ reduce fit v < 2^(8*w) ∨ fit = .either ∧ -2^(8*w-1) ≤ reduce fit v ∧ reduce fit v < 2^(8*w) := by
  rcases kind with rfl | rfl | rfl
  all_goals
    unfold Rule.holds CoreLink.Patch.Fit.within Rule.whole at fits
    dsimp only at fits
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fits
    replace fits := fits.1
  · rw [twice_half (w := w) (by omega)] at fits
    exact .inl ⟨rfl,by omega⟩
  · exact .inr (.inl ⟨rfl,by simpa using fits⟩)
  · have twice := twice_half (w := w) (by omega)
    exact .inr (.inr ⟨rfl,by omega⟩)

/-- The rules by what they compute: an address, a distance, or something about thread-local variables or sizes. -/
theorem kinds {n : Nat} {rule : Rule} (known : X86.rule n = some rule) : rule = .whole .address 8 .wrap ∨
    (∃ w fit, rule = .whole .address w fit ∧ (w = 1 ∨ w = 2 ∨ w = 4) ∧ (fit = .signed ∨ fit = .unsigned ∨ fit = .either)) ∨
    (∃ value w fit, rule = .whole value w fit ∧ (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ (fit = .signed ∨ w = 8) ∧
      (value = .relative ∨ value = .branch ∨ value = .fromTable ∨ value = .slotRelative .address ∨ value = .branchFromTable ∨ value = .slotOffset .address ∨
        value = .tableRelative)) ∨
    rule.value ∈ [Value.templateOffset,.threadOffset,.slotRelative .general,.slotRelative .module,.slotRelative .threadOffset,.slotRelative .descriptor,.size] := by
  unfold X86.rule at known
  split at known <;> cases known <;> first
    | exact .inl rfl
    | exact .inr (.inl ⟨_,_,rfl,by decide,by decide⟩)
    | exact .inr (.inr (.inl ⟨_,_,_,rfl,by decide,by decide,by decide⟩))
    | exact .inr (.inr (.inr (by decide)))

/-- **A field that holds the value of its rule is right**, if the value is one for the symbol. -/
theorem plain {m : SystemLink.Meaning} {rule : Rule} (known : X86.rule r.code = some rule) (meant : Meant c base file d r m rule)
    (fits : rule.holds (reduce rule.fit (rule.value.compute m r.addend (base+r.offset))) = true)
    (number : c.number (base+r.offset) rule.width = some (CoreLink.Patch.word rule.width (rule.value.compute m r.addend (base+r.offset))))
    (still : rule.value = .address ∧ rule.width = 8 ∨ c.file.still (base+r.offset) rule.width = true) : c.field base file d r rule = some (r.offset,rule.width) := by
  have distance {w : Nat} {value : Value} {fit : Fit} (width : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) (is : rule = .whole value w fit) (kind : fit = .signed ∨ w = 8)
      (quiet : value ≠ .address) : ∃ y : Int, y % 2^64 = (value.compute m r.addend (base+r.offset)) % 2^64 ∧ -2^(8*w-1) ≤ y ∧ y < 2^(8*w-1) ∧ Holds c (base+r.offset) w y := by
    subst is
    obtain ⟨y,same,low,high⟩ := ranged width kind fits
    exact ⟨y,same,low,high,by rw [← word_same width same]; exact number,still.resolve_left fun h => quiet h.1⟩
  have plain_address {w : Nat} {fit : Fit} (width : w = 1 ∨ w = 2 ∨ w = 4) (is : rule = .whole .address w fit) (kind : fit = .signed ∨ fit = .unsigned ∨ fit = .either) :
      c.field base file d r rule = some (r.offset,rule.width) := by
    subst is
    have not8 : w ≠ 8 := by omega
    unfold Meant at meant
    simp only [Rule.whole,not8,ite_false] at meant
    have quiet := still.resolve_left fun h => not8 h.2
    have same : reduce fit ((m.symbol : Int)+r.addend) % 2^64 = ((m.symbol : Int)+r.addend) % 2^64 := by simpa using reduce_exact fit ((m.symbol : Int)+r.addend) 8
    exact address width meant.1 same (address_range width kind fits) ⟨by rw [← word_same (by omega) same]; exact number,quiet⟩ meant.2.1 meant.2.2
  rcases kinds known with rfl | ⟨w,fit,is,width,kind⟩ | ⟨value,w,fit,is,width,kind,which⟩ | other
  · unfold Meant at meant
    exact word number meant
  · exact plain_address width is kind
  · obtain ⟨y,same,low,high,holds⟩ := distance width is kind (by rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    subst is
    rcases which with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold Meant at meant
    · exact relative width meant.1 same low high holds meant.2
    · exact branch width meant.1 same low high holds meant.2
    · exact from_table width meant.1 same low high holds meant.2.1 meant.2.2.1 meant.2.2.2
    · obtain ⟨four,small,ok,kept⟩ := meant
      obtain rfl : w = 4 := four
      exact slot small same low high holds kept ok
    · exact branch_table width meant.1 same low high holds meant.2.1 meant.2.2
    · exact slot_table width meant.1 same low high holds meant.2.1 meant.2.2
    · exact table_relative width meant.1 same low high holds meant.2
  · unfold Meant at meant
    simp only [List.mem_cons,List.not_mem_nil,or_false] at other
    rcases other with e | e | e | e | e | e | e <;> rw [e] at meant <;> exact meant.elim

#print axioms relative
#print axioms branch
#print axioms from_table
#print axioms word
#print axioms address
#print axioms slot
#print axioms plain
end FieldMeans
