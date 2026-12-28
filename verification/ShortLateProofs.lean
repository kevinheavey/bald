import ShortOrderProofs
import ShortMeaningProofs

/-! The detailed description of a slot for a late call implies the short one (`Late`). -/
namespace Short
open SystemLink (View)
open SystemLink.Meaning
open Relr

variable {c : Case} {moves : Bool}

/-- The memory of the file before the loader starts. -/
abbrev unloaded (b : ByteArray) : Memory := fun a => (mapped b a).map .byte

namespace Loaded

theorem byte_file (h : Loaded c moves) {a n p : Nat} (near : c.near a n = some p) {i : Nat} (lt : i < n) : mapped c.bytes (a+i) = some (byte c.bytes (p+i)) :=
  range_mapped h.mappable (linked_reads h.read) near lt

theorem number_file (h : Loaded c moves) {a n v : Nat} (at_ : c.number a n = some v) : (unloaded c.bytes).number a n = some v := by
  obtain ⟨p,near,rfl⟩ := Option.map_eq_some_iff.mp at_
  rw [num_eq]
  have all : ∀ i ∈ List.range n, unloaded c.bytes (a+i) = some (.byte (byte c.bytes (p+i))) := fun i hi => by
    show (mapped _ _).map _ = _
    rw [h.byte_file near (List.mem_range.mp hi)]; rfl
  unfold Memory.number num
  generalize List.range n = is at all
  induction is with
  | nil => simp only [List.foldr_nil]
  | cons i is ih => simp only [List.foldr_cons,ih fun j hj => all j (List.mem_cons_of_mem _ hj),all i List.mem_cons_self]

theorem word_file (h : Loaded c moves) {a v : Nat} (at_ : c.number a 8 = some v) : wordAt c.bytes a = v := by
  obtain ⟨p,near,rfl⟩ := Option.map_eq_some_iff.mp at_
  rw [num_eq]
  exact range_word h.mappable (linked_reads h.read) (i := 0) near (by omega)

theorem has_file (h : Loaded c moves) {a : Nat} {code : List Nat} (ok : c.has a code = true) {i : Nat} (lt : i < code.length) :
    mapped c.bytes (a+i) = some code[i]! := by
  obtain ⟨p,near,same⟩ := any_some ok
  rw [h.byte_file near lt]
  have := congrArg (·[i]!) (beq_iff_eq.mp same)
  simp only [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.getD_some,byte_eq] at this ⊢
  rw [this]

theorem leads_file (h : Loaded c moves) {a t : Nat} (at_ : c.leads a = some t) : (unloaded c.bytes).names a 4 (-4) = some t := by
  obtain ⟨d,read,rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨v,stored,rfl⟩ := Option.map_eq_some_iff.mp read
  unfold Memory.names
  rw [h.number_file stored]
  simp only [Option.map_some,Option.some.injEq]
  unfold Case.signed
  congr 2
  split <;> omega

private theorem runs {f : Nat} (h : f &&& 5 = 5) : f &&& 1 = 1 := by
  have := congrArg (· &&& 1) h
  simpa [Nat.and_assoc] using this

private theorem getD_true {o : Option Bool} (h : o.getD false = true) : o = some true := by
  cases o with
  | none => cases h
  | some x => exact congrArg some h

private theorem zeros_word {b : ByteArray} {a : Nat} (all : ∀ i < 8, mapped b (a+i) = some 0) : wordAt b a = 0 := by
  unfold wordAt
  simp only [List.range,List.range.loop,List.foldr_cons,List.foldr_nil,all 0 (by decide),all 1 (by decide),all 2 (by decide),all 3 (by decide),all 4 (by decide),
    all 5 (by decide),all 6 (by decide),all 7 (by decide),Option.getD_some]

/-- `alone` says that no two entries are for one word (`slots_apart`). `run` is for `endbr64` in front of the code, `table` for the words of the GOT that the loader fills in, and `open_` for the word itself. The detailed description doesn't
say the first two yet. -/
theorem late (h : Loaded c moves) {jumps size i : Nat} {e : Fixup} (at_ : tag c.bytes 23 = some jumps) (sized : tag c.bytes 2 = some size)
    (alone : ∀ j < size/24, wordAt c.bytes (jumps+24*j) = e.site → j = i) (ok : c.lazily e.site = true)
    (run : ∀ a, c.number e.site 8 = some a → c.view.allows 1 a 5 = true) (table : ∀ g ∈ tag c.bytes 3, c.view.allows 2 (g+8) 16 = true)
    (open_ : Unprotected c.bytes e.site 8) : Late c.bytes i e := by
  have ok := getD_true ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,linked_tag h.read,Option.pure_def,Option.some.injEq,Bool.and_eq_true] at ok
  obtain ⟨a,first,_,push,index,number,_,⟨jump,solid⟩,resolver,leads,_,⟨two,firm⟩,got,global,_,⟨zeros,_⟩,_,⟨second,third⟩,z,sized',_,fits,j,at_',s,same,ok⟩ := ok
  rw [sized] at sized'; cases sized'
  rw [at_] at at_'; cases at_'
  have same : wordAt c.bytes (jumps+24*index) = e.site := by rw [h.word_file same]; exact beq_iff_eq.mp ok
  have index_ : index = i := alone index (by omega) same
  subst index_
  have word := h.word_file first
  have run := run a first
  -- The code in front of the push.
  have front : ∃ front ∈ [[],[0xf3,0x0f,0x1e,0xfa]], c.skip a = a+front.length ∧ (front = [] ∨ c.has a front = true) := by
    unfold Case.skip Case.endbr
    by_cases e : c.has a [0xf3,0x0f,0x1e,0xfa] = true
    · exact ⟨[0xf3,0x0f,0x1e,0xfa],by simp,by simp [e],.inr e⟩
    · exact ⟨[],by simp,by simp [e],.inl rfl⟩
  obtain ⟨front,known,skip,front_⟩ := front
  rw [skip] at push number jump solid leads
  have one : ∃ one ∈ [[],[0xf2]], (if c.has (a+front.length+5) [0xf2] = true then a+front.length+6 else a+front.length+5) = a+front.length+5+one.length ∧
      (one = [] ∨ c.has (a+front.length+5) one = true) := by
    by_cases e : c.has (a+front.length+5) [0xf2] = true
    · exact ⟨[0xf2],by simp,by simp [e],.inr e⟩
    · exact ⟨[],by simp,by simp [e],.inl rfl⟩
  obtain ⟨one,known1,next,one_⟩ := one
  rw [next] at jump solid leads
  unfold Case.jump at third
  have mid : ∃ two ∈ [[],[0xf2]], (if c.has (resolver+6) [0xf2] = true then resolver+6+1 else resolver+6) = resolver+6+two.length ∧
      (two = [] ∨ c.has (resolver+6) two = true) := by
    by_cases e : c.has (resolver+6) [0xf2] = true
    · exact ⟨[0xf2],by simp,by simp [e],.inr e⟩
    · exact ⟨[],by simp,by simp [e],.inl rfl⟩
  obtain ⟨mids,known2,step,mid_⟩ := mid
  simp only [step] at third
  have third := beq_iff_eq.mp third
  split at third
  · next via =>
    simp only [Case.constant,Bool.and_eq_true] at solid firm
    have lf : front.length = 0 ∨ front.length = 4 := by simp at known; rcases known with rfl | rfl <;> simp
    have l1 : one.length = 0 ∨ one.length = 1 := by simp at known1; rcases known1 with rfl | rfl <;> simp
    have l2 : mids.length = 0 ∨ mids.length = 1 := by simp at known2; rcases known2 with rfl | rfl <;> simp
    -- Two pieces of code, one behind the other.
    have both : ∀ {p : Nat} {x y : List Nat}, (x = [] ∨ c.has p x = true) → c.has (p+x.length) y = true → ∀ i < (x++y).length, mapped c.bytes (p+i) = some (x++y)[i]! := by
      intro p x y hx hy i lt
      rw [List.length_append] at lt
      by_cases in_ : i < x.length
      · rcases hx with rfl | hx
        · simp at in_
        · rw [h.has_file hx in_]
          simp [List.getElem!_eq_getElem?_getD,List.getElem?_append_left in_]
      · have := h.has_file hy (i := i-x.length) (by omega)
        rw [show p+x.length+(i-x.length) = p+i by omega] at this
        rw [this]
        simp [List.getElem!_eq_getElem?_getD,List.getElem?_append_right (Nat.not_lt.mp in_)]
    have ten := both front_ push
    have eleven := both one_ jump
    have twelve := both mid_ via
    have thirteen : ∀ i < 2, mapped c.bytes (resolver+i) = some [0xff,0x35][i]! := fun i lt => h.has_file two lt
    have acc : ∀ {p n q : Nat}, c.view.allows 5 p n = true → p ≤ q → q < p+n → access c.bytes q &&& 1 = 1 := by
      intro p n q ok low high
      have := h.allows_access ok (i := q-p) (by omega)
      rw [show p+(q-p) = q by omega] at this
      exact runs this
    have zero : ∀ i < 16, mapped c.bytes (got+8+i) = some 0 := by
      intro i lt
      rw [h.has_file zeros (by simpa using lt)]
      exact congrArg some ((by decide : ∀ i < 16, (List.replicate 16 0)[i]! = 0) i lt)
    unfold Late
    dsimp only
    rw [word]
    refine ⟨got,global,front,known,one,known1,mids,known2,resolver,?_,h.number_file number,?_,?_,?_,?_,?_,?_,?_,?_,?_,open_⟩
    · intro i lt
      rw [ten i lt]
      refine ⟨rfl,?_⟩
      rw [List.length_append,List.length_singleton] at lt
      exact h.allows_access run (by omega)
    · intro i lt
      rw [eleven i lt]
      refine ⟨rfl,?_⟩
      rw [List.length_append,List.length_singleton] at lt
      exact acc solid.1.1 (by omega) (by omega)
    · rw [show a+front.length+6+one.length = a+front.length+5+one.length+1 by omega]
      exact h.leads_file leads
    · intro i lt
      rw [thirteen i lt]
      refine ⟨rfl,?_⟩
      simp only [List.length_cons,List.length_nil] at lt
      exact acc firm.1.1 (by omega) (by omega)
    · exact h.leads_file (beq_iff_eq.mp second)
    · intro i lt
      rw [twelve i lt]
      refine ⟨rfl,?_⟩
      simp only [List.length_append,List.length_cons,List.length_nil] at lt
      exact acc firm.1.1 (by omega) (by omega)
    · rw [show resolver+8+mids.length = resolver+6+mids.length+2 by omega]
      exact h.leads_file third
    · exact zeros_word fun i lt => zero i (by omega)
    · exact zeros_word fun i lt => by rw [show got+16+i = got+8+(8+i) by omega]; exact zero (8+i) (by omega)
    · intro i lt
      exact h.allows_access (table got global) lt
  · cases third

private theorem low_half (h : Loaded c moves) {a n : Nat} (at_ : c.number a 4 = some n) : wordAt c.bytes a % 2^32 = n := by
  obtain ⟨p,near,rfl⟩ := Option.map_eq_some_iff.mp at_
  rw [num_eq]
  have all : ∀ i < 4, mapped c.bytes (a+i) = some (byte c.bytes (p+i)) := fun i lt => h.byte_file near lt
  have small : ∀ i, byte c.bytes i < 256 := fun i => by unfold byte; split <;> first | exact UInt8.toNat_lt _ | decide
  have s0 := small (p+0); have s1 := small (p+1); have s2 := small (p+2); have s3 := small (p+3)
  unfold wordAt num
  simp only [List.range,List.range.loop,List.foldr_cons,List.foldr_nil,all 0 (by decide),all 1 (by decide),all 2 (by decide),all 3 (by decide),Option.getD_some]
  omega

/-- If the loader binds functions late, the table for it has only entries for that, for descriptors and for resolvers. No two are for one word. -/
theorem slots_apart (h : Loaded c moves) (names : c.aliases = true) {jumps size : Nat} (at_ : tag c.bytes 23 = some jumps) (sized : tag c.bytes 2 = some size)
    (ok : ∀ i < size/24, (c.number (jumps+24*i+8) 4).any [7,36,37].contains = true) :
    (∀ e ∈ records c.bytes jumps size, e.kind = 7 ∨ e.kind = 36 ∨ e.kind = 37) ∧
    ∀ i j, i < size/24 → j < size/24 → wordAt c.bytes (jumps+24*i) = wordAt c.bytes (jumps+24*j) → i = j := by
  have kinds : ∀ e ∈ records c.bytes jumps size, e.kind = 7 ∨ e.kind = 36 ∨ e.kind = 37 := by
    intro e mem
    obtain ⟨i,lt,rfl⟩ := List.mem_map.mp mem
    obtain ⟨n,read,kind⟩ := any_some (ok i (List.mem_range.mp lt))
    dsimp only
    rw [h.low_half read]
    simpa using kind
  refine ⟨kinds,?_⟩
  have apart := h.apart names
  unfold entries at apart
  have apart := (List.pairwise_append.mp apart).2.1
  simp only [at_,sized,Option.elim,Option.getD_some] at apart
  rw [List.filter_eq_self.mpr fun e mem => by rcases kinds e mem with k | k | k <;> simp [k]] at apart
  have wide : ∀ e ∈ records c.bytes jumps size, 0 < e.width c.bytes := fun e mem => by
    unfold Fixup.width
    rcases kinds e mem with k | k | k <;> simp [k]
  have ordered : ∀ i j, i < j → j < size/24 → wordAt c.bytes (jumps+24*i) ≠ wordAt c.bytes (jumps+24*j) := by
    intro i j lt last same
    have len : (records c.bytes jumps size).length = size/24 := by simp [records]
    have hj : j < (records c.bytes jumps size).length := len.symm ▸ last
    have hi := Nat.lt_trans lt hj
    have far := List.pairwise_iff_getElem.mp apart i j hi hj lt
    have w1 := wide _ (List.getElem_mem hi)
    have w2 := wide _ (List.getElem_mem hj)
    have s1 : (records c.bytes jumps size)[i].site = wordAt c.bytes (jumps+24*i) := by simp [records]
    have s2 : (records c.bytes jumps size)[j].site = wordAt c.bytes (jumps+24*j) := by simp [records]
    have eq := s1.trans (same.trans s2.symm)
    rw [eq] at far
    exact far.elim (Nat.not_le.mpr (Nat.lt_add_of_pos_right w1)) (Nat.not_le.mpr (Nat.lt_add_of_pos_right w2))
  intro i j li lj same
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact absurd same (ordered i j lt lj)
  · rfl
  · exact absurd same.symm (ordered j i lt li)

/-- All slots of a file whose functions the loader binds late. -/
theorem all_late (h : Loaded c moves) (names : c.aliases = true)
    (ok : eager c.bytes = false → ∀ jumps ∈ tag c.bytes 23, ∀ size ∈ tag c.bytes 2, ∀ i < size/24, (c.number (jumps+24*i+8) 4).any [7,36,37].contains = true)
    (slots : ∀ e ∈ entries c.bytes, e.kind = 7 → c.lazily e.site = true ∧ Unprotected c.bytes e.site 8 ∧ ∀ a, c.number e.site 8 = some a → c.view.allows 1 a 5 = true)
    (table : ∀ g ∈ tag c.bytes 3, c.view.allows 2 (g+8) 16 = true) : eager c.bytes = false →
    ∀ q ∈ (((tag c.bytes 23).elim [] fun a => records c.bytes a ((tag c.bytes 2).getD 0)).zipIdx), q.1.kind = 7 ∧ Late c.bytes q.2 q.1 ∨ q.1.kind = 36 ∨ q.1.kind = 37 := by
  intro wait q mem
  cases at_ : tag c.bytes 23 with
  | none => rw [at_] at mem; cases mem
  | some jumps =>
    simp only [at_,Option.elim] at mem
    cases sized : tag c.bytes 2 with
    | none => rw [sized] at mem; cases mem
    | some size =>
      simp only [sized,Option.getD_some] at mem
      obtain ⟨kinds,apart⟩ := h.slots_apart names at_ sized (ok wait _ at_ _ sized)
      obtain ⟨e,i⟩ := q
      have at_i := List.mem_zipIdx_iff_getElem?.mp mem
      have there := List.mem_of_getElem? at_i
      rcases kinds e there with seven | rest
      · refine .inl ⟨seven,?_⟩
        have whole : e ∈ entries c.bytes := by
          unfold entries
          refine List.mem_append_right _ ?_
          simp only [at_,sized,Option.elim,Option.getD_some]
          exact List.mem_filter.mpr ⟨there,by simp [seven]⟩
        obtain ⟨lazy,open_,run⟩ := slots e whole seven
        obtain ⟨lt,same⟩ := List.getElem?_eq_some_iff.mp at_i
        have lt : i < size/24 := by simpa [records] using lt
        have site : e.site = wordAt c.bytes (jumps+24*i) := by
          dsimp only at same
          rw [← same]; simp [records]
        exact h.late at_ sized (fun j last same => apart j i last lt (by rw [same,site])) lazy run table open_
      · exact .inr rest

end Loaded
end Short
