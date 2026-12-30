import SectionRight

/-! The turns of Bald's loop from its table of relocations. The table can have records of type 0, which the reader of the claim leaves out, and an access to a thread-local variable takes
the call behind it with it. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}
variable {M D I : Bool} {look : Lookups L} {S : Section (σ := σ)} {relas : bald_reloc_records.Relocations} {old : List Std.U8}

/-- The record isn't of type 0. -/
def loud (r : bald_elf_abi.Rela) : Bool := r.r_info.val % 2^32 != 0

/-- The number of a record among those that the claim knows. -/
def rank (rs : List bald_elf_abi.Rela) (j : Nat) : Nat := ((rs.take j).filter loud).length

theorem rank_next {rs : List bald_elf_abi.Rela} {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) : rank rs (j+1) = rank rs j+(loud r).toNat := by
  unfold rank
  rw [List.take_add_one,at_,Option.toList_some,List.filter_append,List.length_append]
  cases h : loud r <;> simp [h]

/-- The claim finds the record there. -/
theorem rank_at {rs : List bald_elf_abi.Rela} : ∀ {j : Nat} {r : bald_elf_abi.Rela}, rs[j]? = some r → loud r = true → (rs.filter loud)[rank rs j]? = some r := by
  induction rs with
  | nil => intro j r at_; simp at at_
  | cons x rs ih =>
    intro j r at_ some_
    cases j with
    | zero =>
      obtain rfl : x = r := by simpa using at_
      simp [rank,some_]
    | succ j =>
      have := ih (by simpa using at_ : rs[j]? = some r) some_
      unfold rank at this ⊢
      rw [List.take_succ_cons]
      cases h : loud x <;> simp only [List.filter_cons,h,ite_true,ite_false,Bool.false_eq_true,List.length_cons,List.getElem?_cons_succ] <;> exact this

/-- A record has one place in the table. -/
theorem rank_one {rs : List bald_elf_abi.Rela} {j j' : Nat} {r r' : bald_elf_abi.Rela} (a : rs[j]? = some r) (b : rs[j']? = some r') (la : loud r = true) (lb : loud r' = true) (same : rank rs j = rank rs j') : j = j' := by
  have grows {j j' : Nat} {r : bald_elf_abi.Rela} (a : rs[j]? = some r) (la : loud r = true) (lt : j < j') : rank rs j < rank rs j' := by
    have step := rank_next a
    rw [la] at step
    have more : rank rs (j+1) ≤ rank rs j' := ((List.take_sublist_take_left (l := rs) (by omega : j+1 ≤ j')).filter _).length_le
    simp only [Bool.toNat_true] at step; omega
  rcases Nat.lt_trichotomy j j' with h | h | h
  · have := grows a la h; omega
  · exact h
  · have := grows b lb h; omega

/-- Each number is for one record. -/
theorem rank_onto {rs : List bald_elf_abi.Rela} : ∀ {n : Nat}, n < (rs.filter loud).length → ∃ j r, rs[j]? = some r ∧ loud r = true ∧ rank rs j = n := by
  induction rs with
  | nil => intro n lt; simp at lt
  | cons x rs ih =>
    intro n lt
    have more {j : Nat} : rank (x :: rs) (j+1) = (loud x).toNat+rank rs j := by
      unfold rank
      rw [List.take_succ_cons]
      cases h : loud x <;> simp [h]; omega
    cases h : loud x with
    | false =>
      rw [List.filter_cons,h] at lt
      obtain ⟨j,r,at_,some_,is⟩ := ih lt
      exact ⟨j+1,r,by simpa using at_,some_,by rw [more,h,is]; simp⟩
    | true =>
      cases n with
      | zero => exact ⟨0,x,rfl,h,rfl⟩
      | succ n =>
        rw [List.filter_cons,h] at lt
        obtain ⟨j,r,at_,some_,is⟩ := ih (n := n) (by simpa using lt)
        exact ⟨j+1,r,by simpa using at_,some_,by rw [more,h,is]; simp; omega⟩

/-- What is known about the turn at place `j` of the table: its effect, and `Q` for whatever else the caller wants to know. A turn can leave notes for later lookups, which stay `Ready`. -/
structure Turning (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (old : List Std.U8) (Ready : L → Prop) (rs : List bald_elf_abi.Rela)
    (Q : Nat → bald_elf_abi.Rela → Effect → Prop) (j : Nat) (r : bald_elf_abi.Rela) (e : Effect) : Prop where
  loud : loud r = true
  record : e.record = rank rs j
  /-- A pair needs a record behind it. -/
  pair : e.pair = true → ∃ r', rs[j+1]? = some r' ∧ Steps.loud r' = true
  step : ∀ i i' : Std.Usize, i.val = j → i'.val = j+1+e.pair.toNat → ∀ l, Ready l → ∃ l', Ready l' ∧ Step M D I look S relas old i i' l l' e
  more : Q j r e

/-- **The turns for a whole table**, if each record is of type 0 or has a turn. `behind` says which records the turn before has taken: they need none. -/
theorem All.of_table {Ready : L → Prop} {rs : List bald_elf_abi.Rela} {behind : Nat → Bool} {Q : Nat → bald_elf_abi.Rela → Effect → Prop} {stop : Std.Usize} (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ j r, rs[j]? = some r → behind j = false → Apply.Quiet S r old.length ∧ loud r = false ∧ behind (j+1) = false ∨
      ∃ e, Turning M D I look S relas old Ready rs Q j r e ∧ behind (j+1) = e.pair)
    (single : ∀ j, behind j = true → behind (j+1) = false) :
    ∀ (first : Std.Usize), first.val ≤ rs.length → behind first.val = false → ∀ l, Ready l → ∃ l' es, Ready l' ∧ All M D I look S relas stop old l' (rs.filter loud).length first (rank rs first.val) l es ∧
      ∀ e ∈ es, ∃ j r, first.val ≤ j ∧ rs[j]? = some r ∧ behind j = false ∧ behind (j+1) = e.pair ∧ Turning M D I look S relas old Ready rs Q j r e := by
  intro first le free l ready
  induction left : rs.length-first.val using Nat.strong_induction_on generalizing first l with
  | _ n ih =>
    by_cases done : first.val = rs.length
    · refine ⟨l,[],ready,?_,by simp⟩
      have all : rank rs first.val = (rs.filter loud).length := by unfold rank; rw [done,List.take_length]
      rw [all]
      exact .done (by omega)
    have lt : first.val < rs.length := by omega
    have at_ := List.getElem?_eq_getElem lt
    have small : rs.length ≤ Std.Usize.max := by rw [← count]; scalar_tac
    have go (m : Nat) (fits : first.val+m ≤ rs.length) : ∃ k : Std.Usize, k.val = first.val+m := ⟨Std.Usize.ofNatCore (first.val+m) (by scalar_tac),by simp⟩
    rcases each _ _ at_ free with ⟨quiet,type,after⟩ | ⟨e,turn,after⟩
    · obtain ⟨k,is⟩ := go 1 (by omega)
      obtain ⟨l',es,ready',all,known⟩ := ih (rs.length-k.val) (by omega) k (by omega) (by rw [is]; exact after) l ready rfl
      rw [is,rank_next at_,type] at all
      exact ⟨l',es,ready',.skip (by omega) (table first _ at_) quiet is all,fun e mem => by obtain ⟨j,r,low,rest⟩ := known e mem; exact ⟨j,r,by omega,rest⟩⟩
    · have fits : first.val+(1+e.pair.toNat) ≤ rs.length := by
        cases p : e.pair with
        | false => simp only [Bool.toNat_false]; omega
        | true =>
          obtain ⟨r',there,_⟩ := turn.pair p
          have := (List.getElem?_eq_some_iff.mp there).1
          simp only [Bool.toNat_true]; omega
      obtain ⟨k,is⟩ := go _ fits
      obtain ⟨l1,ready1,one⟩ := turn.step first k rfl (by omega) l ready
      obtain ⟨l',es,ready',all,known⟩ := ih (rs.length-k.val) (by omega) k (by omega) (by
        rw [is]
        cases p : e.pair with
        | false => rw [p] at after; exact after
        | true => rw [p] at after; exact single _ after) l1 ready1 rfl
      have next : rank rs k.val = e.record+1+e.pair.toNat := by
        rw [is,turn.record]
        cases p : e.pair with
        | false => simp only [Bool.toNat_false,Nat.add_zero]; rw [rank_next at_,turn.loud]; rfl
        | true =>
          obtain ⟨r',there,some_⟩ := turn.pair p
          simp only [Bool.toNat_true]
          rw [show first.val+(1+1) = first.val+1+1 by omega,rank_next there,rank_next at_,turn.loud,some_]; rfl
      rw [next] at all
      refine ⟨l',e :: es,ready',?_,?_⟩
      · rw [← turn.record]
        exact .step (by omega) one all
      · refine List.forall_mem_cons.mpr ⟨⟨_,_,Nat.le_refl _,at_,free,after,turn⟩,fun x mem => ?_⟩
        obtain ⟨j,r,low,rest⟩ := known x mem
        exact ⟨j,r,by omega,rest⟩

/-- The turns are in the order of their records. -/
theorem All.ordered {l' l : L} {stop i : Std.Usize} {count m : Nat} {es : List Effect} (all : All M D I look S relas stop old l' count i m l es) : es.Pairwise fun a b => a.record < b.record := by
  induction all with
  | done => exact .nil
  | skip _ _ _ _ _ ih => exact ih
  | step _ _ rest ih => exact .cons (fun x mem => by have := (rest.records.2.1 x mem).1; omega) ih

open SystemLink SystemLink.Meaning

/-- The record as the reader of the claim has it. -/
def row (r : bald_elf_abi.Rela) : Reloc := {offset := r.r_offset.val, code := r.r_info.val % 2^32, symbol := r.r_info.val / 2^32, addend := r.r_addend.val}

theorem row_at {rs : List bald_elf_abi.Rela} {d : Contribution} (rows : d.relocs.toList = (rs.filter loud).map row) {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (some_ : loud r = true) :
    d.relocs[rank rs j]! = row r := by
  have there : d.relocs[rank rs j]? = some (row r) := by rw [← Array.getElem?_toList,rows,List.getElem?_map,rank_at at_ some_]; rfl
  rw [getElem!_def,there]

/-- **Bald's loop leaves a section that the claim accepts**, given one statement for each record of the table: it is of type 0, belongs to the one before it (`behind`), or has a turn, in a part
(`span`) of the section that no other record has, and the claim accepts what the turn leaves (`good`). -/
theorem table_right {Ready : L → Prop} {l : L} (ready : Ready l) {rs : List bald_elf_abi.Rela} {behind : Nat → Bool} {Q : Nat → bald_elf_abi.Rela → Effect → Prop} {span : Nat → Nat × Nat} {first stop : Std.Usize} (start : first.val = 0) (count : stop.val = rs.length)
    (table : ∀ (i : Std.Usize) r, rs[i.val]? = some r → bald_reloc_records.Relocations.at relas i = ok r)
    (each : ∀ j r, rs[j]? = some r → behind j = false → Apply.Quiet S r old.length ∧ loud r = false ∧ behind (j+1) = false ∨
      ∃ e, Turning M D I look S relas old Ready rs (fun j r e => e.part = span j ∧ Q j r e) j r e ∧ behind (j+1) = e.pair)
    (free : behind 0 = false) (single : ∀ j, behind j = true → behind (j+1) = false)
    (apart : ∀ j j' r r', rs[j]? = some r → rs[j']? = some r' → loud r = true → loud r' = true → behind j = false → behind j' = false → j ≠ j' → Apart (span j) (span j'))
    (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    ∃ (l' : L) (u : Slice Std.U8), Ready l' ∧ bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok false, l', u) ∧ u.val.length = old.length ∧
      (∀ j r, rs[j]? = some r → loud r = true → behind j = false → ∃ e, Turning M D I look S relas old Ready rs (fun j r e => e.part = span j ∧ Q j r e) j r e ∧ e.holds u.val) ∧
      (∀ q, (∀ j r, rs[j]? = some r → loud r = true → behind j = false → Outside (span j) q) → u.val[q]? = old[q]?) ∧
      ∀ (c : Case) (i base p : Nat) (start : Option Nat) (keeps : Key → Bool), (c.data i).relocs.toList = (rs.filter loud).map row → (c.data i).size = old.length →
        (∀ q (h : q < old.length), Relr.Elf.bytes (c.data i).data q = old[q].val) → SectionMeans.Placed c (c.data i) base p →
        (∀ q (h : q < u.val.length), Relr.Elf.bytes c.bytes (p+q) = u.val[q].val) →
        (∀ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = true →
          ∃ t, c.access base c.program.atoms[i]!.file (c.data i) (c.data i).relocs[n]! (c.data i).relocs[n+1]? none = some t ∧ t.start = start) →
        ((∀ n < (c.data i).relocs.size, SectionMeans.anchors c c.program.atoms[i]!.file (c.data i).relocs[n]! = false) → start = none) →
        (∀ j r e, rs[j]? = some r → behind j = false → Turning M D I look S relas old Ready rs (fun j r e => e.part = span j ∧ Q j r e) j r e → e.holds u.val → (c.data i).relocs[e.record]! = row r →
          Right c base c.program.atoms[i]!.file (c.data i) (SectionMeans.origin c base c.program.atoms[i]!.file (c.data i) start) keeps old u.val e) →
        (∀ w ∈ c.view.writes c.bytes, w.1+w.2 ≤ base ∨ base+(c.data i).size ≤ w.1 ∨
          ∃ j r, rs[j]? = some r ∧ loud r = true ∧ behind j = false ∧ (row r).code ≠ 35 ∧ base+(row r).offset = w.1 ∧ (row r).offset+w.2 ≤ (span j).1+(span j).2) → c.holds i base = true := by
  obtain ⟨l',es,ready',all,known⟩ := All.of_table count table each single first (by omega) (by rw [start]; exact free) l ready
  have zero : rank rs first.val = 0 := by rw [start]; rfl
  rw [zero] at all
  have separate : es.Pairwise fun a b => Apart a.part b.part := by
    refine (List.Pairwise.and_mem.mp all.ordered).imp ?_
    rintro a b ⟨ma,mb,lt⟩
    obtain ⟨j,r,_,at_,fa,_,ta⟩ := known a ma
    obtain ⟨j',r',_,at',fb,_,tb⟩ := known b mb
    rw [ta.more.1,tb.more.1]
    refine apart j j' r r' at_ at' ta.loud tb.loud fa fb fun same => ?_
    subst same
    have := ta.record.trans tb.record.symm
    omega
  -- A record that has its own turn is the first one of an effect.
  have mine {j : Nat} {r : bald_elf_abi.Rela} (at_ : rs[j]? = some r) (some_ : loud r = true) (alone : behind j = false) :
      ∃ e ∈ es, e.record = rank rs j ∧ Turning M D I look S relas old Ready rs (fun j r e => e.part = span j ∧ Q j r e) j r e := by
    have low : rank rs j < (rs.filter loud).length := (List.getElem?_eq_some_iff.mp (rank_at at_ some_)).1
    rcases all.records.2.2 (rank rs j) (Nat.zero_le _) low with ⟨e,me,is⟩ | ⟨e,me,pair,is⟩
    · obtain ⟨j',r',_,at',_,_,turn⟩ := known e me
      obtain rfl : j' = j := rank_one at' at_ turn.loud some_ (turn.record.symm.trans is)
      obtain rfl : r' = r := Option.some.inj (at'.symm.trans at_)
      exact ⟨e,me,is,turn⟩
    · obtain ⟨j',r',_,at',_,after,turn⟩ := known e me
      obtain ⟨r2,next,some2⟩ := turn.pair pair
      have step := rank_next at'
      rw [turn.loud,Bool.toNat_true,← turn.record,is] at step
      obtain rfl : j'+1 = j := rank_one next at_ some2 some_ step
      exact absurd (alone.symm.trans (after.trans pair)) (by decide)
  obtain ⟨u,run,size,holds,rest,right⟩ := all.right separate s big copied
  refine ⟨l',u,ready',run,size,fun j r at_ some_ alone => ?_,fun q out => rest q fun e mem => ?_,fun c i base p start keeps rows wide data placed there starts alone good loader => ?_⟩
  · obtain ⟨e,me,_,turn⟩ := mine at_ some_ alone
    exact ⟨e,turn,holds e me⟩
  · obtain ⟨j,r,_,at_,alone,_,turn⟩ := known e mem
    rw [turn.more.1]; exact out j r at_ turn.loud alone
  have many : (c.data i).relocs.size = (rs.filter loud).length := by rw [← Array.length_toList,rows,List.length_map]
  refine right c i base p start keeps many wide data placed there starts alone (fun e mem => ?_) fun w mem => ?_
  · obtain ⟨j,r,_,at_,alone,_,turn⟩ := known e mem
    exact good j r e at_ alone turn (holds e mem) (by rw [turn.record]; exact row_at rows at_ turn.loud)
  · rcases loader w mem with h | h | ⟨j,r,at_,some_,alone,other,place,fits⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨e,me,is,turn⟩ := mine at_ some_ alone
      rw [← turn.more.1] at fits
      exact .inr (.inr ⟨e,me,by rw [is,row_at rows at_ some_]; exact other,by rw [is,row_at rows at_ some_]; exact place,by rw [is,row_at rows at_ some_]; exact fits⟩)

#print axioms All.of_table
#print axioms table_right
end Steps
