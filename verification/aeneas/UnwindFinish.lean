import UnwindMerge

/-! What the compaction of sorted entries keeps: increasing addresses, and at
each address the rules of the first entry there. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open UnwindMerge (Item Boundary key Ordered)
namespace UnwindFinish

set_option linter.unusedSimpArgs false

/-- The two spellings of a step that a `do` block can have. -/
theorem step_eq {A B : Type} (x : Result A) (f : A → Result B) : (x >>= f) = Std.bind x f := rfl

/-- The entry before already says what `e` does. -/
def Repeats (e : Item) : Option Item → Bool
  | none => false
  | some l => e.func_off.val = l.func_off.val || Boundary e && Boundary l

theorem repeats_run (e : Item) (last : Option Item) : repeats e last = ok (Repeats e last) := by
  cases last with
  | none => rfl
  | some l =>
    unfold repeats
    dsimp only
    by_cases same : e.func_off = l.func_off
    · simp [same,Repeats]
    · have : e.func_off.val ≠ l.func_off.val := fun h => same (UScalar.eq_of_val_eq h)
      rw [ite_eq_right same]
      refine (Straight.pass (UnwindMerge.boundary_run e) _).trans ?_
      cases h : Boundary e <;> simp [UnwindMerge.boundary_run,Repeats,this,h]

/-- After the entries `es`, the last that was not a repeat and those kept. -/
inductive Run (limit : Nat) : List Item → Option Item → List Item → Prop
  | nil : Run limit [] none []
  | skip {es last ks e} : Run limit es last ks → Repeats e last = true → Run limit (es ++ [e]) last ks
  | keep {es last ks e} : Run limit es last ks → Repeats e last = false →
      (e.func_off.val < limit ∨ Boundary e = false) → Run limit (es ++ [e]) (some e) (ks ++ [e])
  | drop {es last ks e} : Run limit es last ks → Repeats e last = false →
      ¬ e.func_off.val < limit → Boundary e = true → Run limit (es ++ [e]) (some e) ks

/-- The kept entries come first, in the slice that is returned. -/
theorem compact_run (es : Slice Item) (limit : Std.U32) : ∃ n s last, compact es limit = ok (n,s) ∧
    n.val ≤ s.val.length ∧ Run limit.val es.val last (s.val.take n.val) := by
  have top : es.val.length ≤ Std.Usize.max := es.property
  obtain ⟨⟨n,s⟩,run,small,last,is⟩ := Straight.result (loop.spec_decr_nat
    (body := fun p : Slice Item × Option Item × Std.Usize × Std.Usize => compact_loop.body limit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (measure := fun p => es.val.length - p.2.2.2.val)
    (inv := fun p => p.1.val.length = es.val.length ∧ p.2.2.1.val ≤ p.2.2.2.val ∧ p.2.2.2.val ≤ es.val.length ∧
      p.1.val.drop p.2.2.2.val = es.val.drop p.2.2.2.val ∧
      Run limit.val (es.val.take p.2.2.2.val) p.2.1 (p.1.val.take p.2.2.1.val))
    (post := fun r => r.1.val ≤ r.2.val.length ∧ ∃ last, Run limit.val es.val last (r.2.val.take r.1.val))
    (x := (es,none,0#usize,0#usize)) (fun ⟨s,last,kept,at_⟩ h => by
      obtain ⟨len,le,inside,same,is⟩ := h
      dsimp only at len le inside same is ⊢
      have slen : (Slice.len s).val = es.val.length := by simp [len]
      by_cases more : at_ < Slice.len s
      · have more' : at_.val < es.val.length := by rw [← slen]; exact more
        have here : at_.val < s.val.length := by omega
        obtain ⟨e,read,ise⟩ := Straight.result (Slice.index_usize_spec s at_ here)
        obtain ⟨next,add,wadd,isn⟩ := Straight.plusSize at_ 1#usize (by change _ + 1 ≤ _; omega)
        have isn : next.val = at_.val + 1 := isn
        have ise : e = es.val[at_.val] := by
          rw [ise]
          have := congrArg (fun l => l[0]?) same
          simpa [List.getElem?_eq_getElem here,List.getElem?_eq_getElem more'] using this
        have taken : es.val.take next.val = es.val.take at_.val ++ [e] := by
          rw [isn,ise,List.take_append_getElem]
        have rest : s.val.drop next.val = es.val.drop next.val := by
          rw [isn,← List.drop_drop,← List.drop_drop,same]
        have go : es.val.length - next.val < es.val.length - at_.val := by omega
        have body : compact_loop.body limit s last kept at_ = _ :=
          (ite_eq_left more).trans ((Straight.pass read _).trans rfl)
        rw [body]
        by_cases again : Repeats e last
        · simp only [lift,step_eq,bind_ok,add,wadd,repeats_run,again,ite_true,WP.spec_ok]
          exact ⟨⟨len,by omega,by omega,rest,by rw [taken]; exact is.skip again⟩,go⟩
        have again' : Repeats e last = false := by simpa using again
        by_cases below : e.func_off.val < limit.val ∨ Boundary e = false
        · have pass : (decide (e.func_off.val < limit.val) || !Boundary e) = true := by simpa using below
          obtain ⟨t,put,ist⟩ := Straight.result (Slice.update_spec s kept e (by change kept.val < s.val.length; omega))
          obtain ⟨n,add',wadd',isn'⟩ := Straight.plusSize kept 1#usize (by change _ + 1 ≤ _; omega)
          have isn' : n.val = kept.val + 1 := isn'
          simp only [lift,step_eq,bind_ok,add,wadd,repeats_run,again',UnwindMerge.keep_run,pass,Bool.false_eq_true,
            ite_false,ite_true,put,add',wadd',WP.spec_ok]
          have ist : t.val = s.val.set kept.val e := by rw [ist]; simp
          refine ⟨⟨by simp [ist,len],by omega,by omega,?_,?_⟩,go⟩
          · rw [ist,List.drop_set_of_lt (by omega)]; exact rest
          · rw [taken,ist,isn',List.take_add_one,List.take_set_of_le (Nat.le_refl _)]
            simp only [List.getElem?_set,show kept.val < s.val.length by omega,ite_true,Option.toList]
            exact is.keep again' below
        · have pass : (decide (e.func_off.val < limit.val) || !Boundary e) = false := by simpa using below
          simp only [lift,step_eq,bind_ok,add,wadd,repeats_run,again',UnwindMerge.keep_run,pass,Bool.false_eq_true,
            ite_false,WP.spec_ok]
          refine ⟨⟨len,by omega,by omega,rest,?_⟩,go⟩
          rw [taken]
          exact is.drop again' (fun h => below (.inl h)) (by
            cases h : Boundary e with
            | true => rfl
            | false => exact absurd (.inr h) below)
      · have more' : ¬ at_.val < es.val.length := by rw [← slen]; exact more
        rw [show compact_loop.body limit s last kept at_ = _ from ite_eq_right more]
        simp only [WP.spec_ok]
        refine ⟨by omega,last,?_⟩
        rwa [List.take_of_length_le (by omega)] at is)
    ⟨rfl,Nat.le_refl _,Nat.zero_le _,rfl,by simpa using Run.nil⟩)
  exact ⟨n,s,last,run,small,is⟩

theorem Run.sublist {limit : Nat} {es ks : List Item} {last : Option Item} (h : Run limit es last ks) :
    ks.Sublist es := by
  induction h with
  | nil => exact .refl _
  | skip _ _ ih => exact ih.trans (List.sublist_append_left _ _)
  | keep _ _ _ ih => exact ih.append (.refl _)
  | drop _ _ _ _ ih => exact ih.trans (List.sublist_append_left _ _)

theorem Ordered.address {es : List Item} (h : Ordered es) : es.Pairwise fun a b => a.func_off.val ≤ b.func_off.val :=
  h.imp fun {a b} le => by
    unfold key at le
    have := Bool.toNat_le (Boundary a)
    have := Bool.toNat_le (Boundary b)
    omega

/-- The last entry is the first at its address, or neither says anything.
It is kept unless it is a boundary from the limit on. -/
theorem Run.last {limit : Nat} {es ks : List Item} {last : Option Item} (h : Run limit es last ks) (sorted : Ordered es) :
    match es.getLast? with
    | none => last = none
    | some g => ∃ l f, last = some l ∧ l ∈ es ∧ l.func_off.val ≤ g.func_off.val ∧
      es.find? (·.func_off.val = g.func_off.val) = some f ∧ (l = f ∨ Boundary l = true ∧ Boundary f = true) ∧
      (l.func_off.val < limit ∨ Boundary l = false → ks.getLast? = some l) := by
  have step {es : List Item} {last : Option Item} {ks : List Item} (e : Item) (sorted : Ordered (es ++ [e]))
      (new : Repeats e last = false)
      (ih : match es.getLast? with
        | none => last = none
        | some g => ∃ l f, last = some l ∧ l ∈ es ∧ l.func_off.val ≤ g.func_off.val ∧
          es.find? (·.func_off.val = g.func_off.val) = some f ∧ (l = f ∨ Boundary l = true ∧ Boundary f = true) ∧
          (l.func_off.val < limit ∨ Boundary l = false → ks.getLast? = some l)) :
      (es ++ [e]).find? (·.func_off.val = e.func_off.val) = some e := by
    have parts := List.pairwise_append.mp sorted
    have fresh : ∀ a ∈ es, a.func_off.val ≠ e.func_off.val := by
      cases none : es.getLast? with
      | none => rw [List.getLast?_eq_none_iff.mp none]; simp
      | some g =>
        rw [none] at ih
        obtain ⟨l,f,rfl,mem,le,found,alike,_⟩ := ih
        simp only [Repeats,Bool.or_eq_false_iff,decide_eq_false_iff_not] at new
        intro a mema eq
        have gmem := List.mem_of_getLast? none
        have ale : a.func_off.val ≤ g.func_off.val := by
          obtain ⟨before,rfl⟩ := List.getLast?_eq_some_iff.mp none
          rcases List.mem_append.mp mema with m | m
          · exact (List.pairwise_append.mp (Ordered.address parts.1)).2.2 a m g (by simp)
          · rw [List.mem_singleton.mp m]
        have gle := (List.pairwise_append.mp (Ordered.address sorted)).2.2 g gmem e (by simp)
        have at_ : g.func_off.val = e.func_off.val := by omega
        have foff : f.func_off.val = g.func_off.val := by simpa using List.find?_some found
        rcases alike with rfl | ⟨bl,bf⟩
        · omega
        · have := parts.2.2 f (List.mem_of_find?_eq_some found) e (by simp)
          unfold key at this
          have be : Boundary e = true := by
            cases h : Boundary e with
            | true => rfl
            | false => rw [bf,h] at this; simp at this; omega
          simp [be,bl] at new
    rw [List.find?_append,List.find?_eq_none.mpr (by simpa using fresh)]
    simp
  induction h with
  | nil => rfl
  | @skip es last ks e run again ih =>
    have parts := List.pairwise_append.mp sorted
    have ih := ih parts.1
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
    cases none : es.getLast? with
    | none =>
      rw [none] at ih
      subst ih
      simp [Repeats] at again
    | some g =>
      rw [none] at ih
      obtain ⟨l,f,rfl,mem,le,found,alike,kept⟩ := ih
      have gmem := List.mem_of_getLast? none
      have gle := (List.pairwise_append.mp (Ordered.address sorted)).2.2 g gmem e (by simp)
      by_cases at_ : g.func_off.val = e.func_off.val
      · exact ⟨l,f,rfl,by simp [mem],by omega,by rw [← at_,List.find?_append,found]; rfl,alike,kept⟩
      · simp only [Repeats,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at again
        rcases again with eq | ⟨be,bl⟩
        · omega
        · refine ⟨l,e,rfl,by simp [mem],by omega,?_,.inr ⟨bl,be⟩,kept⟩
          rw [List.find?_append,List.find?_eq_none.mpr]
          · simp
          · intro a mema
            have ale : a.func_off.val ≤ g.func_off.val := by
              obtain ⟨before,rfl⟩ := List.getLast?_eq_some_iff.mp none
              rcases List.mem_append.mp mema with m | m
              · exact (List.pairwise_append.mp (Ordered.address parts.1)).2.2 a m g (by simp)
              · rw [List.mem_singleton.mp m]
            simp; omega
  | @keep es last ks e run new below ih =>
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
    exact ⟨e,e,rfl,by simp,Nat.le_refl _,step e sorted new (ih (List.pairwise_append.mp sorted).1),.inl rfl,fun _ => rfl⟩
  | @drop es last ks e run new above bound ih =>
    simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or]
    refine ⟨e,e,rfl,by simp,Nat.le_refl _,step e sorted new (ih (List.pairwise_append.mp sorted).1),.inl rfl,?_⟩
    rintro (h | h)
    · exact absurd h above
    · simp [bound] at h

/-- The kept addresses increase. -/
theorem Run.increasing {limit : Nat} {es ks : List Item} {last : Option Item} (h : Run limit es last ks)
    (sorted : Ordered es) : ks.Pairwise (fun a b => a.func_off.val < b.func_off.val) ∧
      ∀ k ∈ ks, ∃ l, last = some l ∧ k.func_off.val ≤ l.func_off.val := by
  have next {es : List Item} {last : Option Item} {ks : List Item} (e : Item) (run : Run limit es last ks)
      (sorted : Ordered (es ++ [e])) (new : Repeats e last = false)
      (ih : ∀ k ∈ ks, ∃ l, last = some l ∧ k.func_off.val ≤ l.func_off.val) : ∀ k ∈ ks, k.func_off.val < e.func_off.val := by
    intro k mem
    obtain ⟨l,rfl,le⟩ := ih k mem
    have parts := List.pairwise_append.mp sorted
    have of := run.last parts.1
    cases none : es.getLast? with
    | none => rw [none] at of; cases of
    | some g =>
      rw [none] at of
      obtain ⟨l',_,eq,lmem,_⟩ := of
      cases eq
      have := (List.pairwise_append.mp (Ordered.address sorted)).2.2 l lmem e (by simp)
      simp only [Repeats,Bool.or_eq_false_iff,decide_eq_false_iff_not] at new
      omega
  induction h with
  | nil => simp
  | skip _ _ ih => exact ih (List.pairwise_append.mp sorted).1
  | @keep es last ks e run new _ ih =>
    obtain ⟨up,le⟩ := ih (List.pairwise_append.mp sorted).1
    have next := next e run sorted new le
    refine ⟨List.pairwise_append.mpr ⟨up,by simp,by simpa using next⟩,?_⟩
    intro k mem
    refine ⟨e,rfl,?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact Nat.le_of_lt (next k mem)
    · rw [List.mem_singleton.mp mem]
  | @drop es last ks e run new _ _ ih =>
    obtain ⟨up,le⟩ := ih (List.pairwise_append.mp sorted).1
    exact ⟨up,fun k mem => ⟨e,rfl,Nat.le_of_lt (next e run sorted new le k mem)⟩⟩

/-- The last entry that starts at the address or before. -/
def governs (es : List Item) (pc : Nat) : Option Item := (es.filter fun e => e.func_off.val ≤ pc).getLast?

/-- The first entry at the closest address with entries, up to `pc`. -/
def leads (es : List Item) (pc : Nat) : Option Item :=
  (governs es pc).bind fun g => es.find? (·.func_off.val = g.func_off.val)

/-- No rules: no entry, or one that only ends a function. -/
def Blank (o : Option Item) : Prop := ∀ e ∈ o, Boundary e = true

/-- Below the end, each address keeps the rules of the first entry at the
closest address before it. -/
theorem Run.serves {limit : Nat} {es ks : List Item} {last : Option Item} (h : Run limit es last ks)
    (sorted : Ordered es) (pc : Nat) (below : pc < limit) :
    governs ks pc = leads es pc ∨ Blank (governs ks pc) ∧ Blank (leads es pc) := by
  have whole {l : List Item} (h : ∀ a ∈ l, a.func_off.val ≤ pc) : governs l pc = l.getLast? := by
    rw [governs,List.filter_eq_self.mpr (by simpa using h)]
  -- Past every address, the claim is about the last entry.
  have ends {es ks : List Item} {last : Option Item} (h : Run limit es last ks) (sorted : Ordered es)
      (all : ∀ a ∈ es, a.func_off.val ≤ pc) :
      governs ks pc = leads es pc ∨ Blank (governs ks pc) ∧ Blank (leads es pc) := by
    have of := h.last sorted
    rw [leads,whole all,whole fun a mem => all a (h.sublist.subset mem)]
    cases none : es.getLast? with
    | none =>
      have : es = [] := List.getLast?_eq_none_iff.mp none
      subst this
      have := List.sublist_nil.mp h.sublist
      subst this
      exact .inl rfl
    | some g =>
      rw [none] at of
      obtain ⟨l,f,_,mem,_,found,alike,kept⟩ := of
      have := all l mem
      rw [Option.bind_some,found,kept (.inl (by omega))]
      rcases alike with rfl | ⟨bl,bf⟩
      · exact .inl rfl
      · exact .inr ⟨by simpa [Blank] using bl,by simpa [Blank] using bf⟩
  have before {es : List Item} {e : Item} (high : ¬ e.func_off.val ≤ pc) : governs (es ++ [e]) pc = governs es pc := by
    simp [governs,List.filter_append,List.filter_cons,high]
  have ahead {es : List Item} {e : Item} (high : ¬ e.func_off.val ≤ pc) : leads (es ++ [e]) pc = leads es pc := by
    rw [leads,leads,before high]
    cases h : governs es pc with
    | none => rfl
    | some g =>
      have mem := List.mem_of_getLast? h
      simp only [List.mem_filter,decide_eq_true_eq] at mem
      simp only [Option.bind_some,List.find?_append]
      rw [show [e].find? (·.func_off.val = g.func_off.val) = none by simp; omega,Option.or_none]
  have upTo {es : List Item} {e : Item} (sorted : Ordered (es ++ [e])) (low : e.func_off.val ≤ pc) :
      ∀ a ∈ es ++ [e], a.func_off.val ≤ pc := by
    intro a mem
    rcases List.mem_append.mp mem with mem | mem
    · have := (List.pairwise_append.mp (Ordered.address sorted)).2.2 a mem e (by simp); omega
    · rw [List.mem_singleton.mp mem]; exact low
  induction h with
  | nil => exact .inl rfl
  | @skip es last ks e run again ih =>
    by_cases low : e.func_off.val ≤ pc
    · exact ends (run.skip again) sorted (upTo sorted low)
    · rw [ahead low]; exact ih (List.pairwise_append.mp sorted).1
  | @keep es last ks e run new pass ih =>
    by_cases low : e.func_off.val ≤ pc
    · exact ends (run.keep new pass) sorted (upTo sorted low)
    · rw [ahead low,before low]; exact ih (List.pairwise_append.mp sorted).1
  | @drop es last ks e run new above bound ih =>
    by_cases low : e.func_off.val ≤ pc
    · exact ends (run.drop new above bound) sorted (upTo sorted low)
    · rw [ahead low]; exact ih (List.pairwise_append.mp sorted).1

/-- Compaction leaves entries that the encoder accepts, where every address
up to the end keeps its rules. -/
theorem compacted (es : Slice Item) (limit : Std.U32) (sorted : Ordered es.val)
    (functions : ∀ e ∈ es.val, Boundary e = false → e.func_off.val ≤ limit.val) :
    ∃ n s, compact es limit = ok (n,s) ∧ n.val ≤ s.val.length ∧
      (s.val.take n.val).Pairwise (fun a b => a.func_off.val < b.func_off.val) ∧
      (∀ e ∈ s.val.take n.val, e ∈ es.val ∧ e.func_off.val ≤ limit.val) ∧
      ∀ pc < limit.val, governs (s.val.take n.val) pc = leads es.val pc ∨
        Blank (governs (s.val.take n.val) pc) ∧ Blank (leads es.val pc) := by
  obtain ⟨n,s,last,run,small,is⟩ := compact_run es limit
  refine ⟨n,s,run,small,(is.increasing sorted).1,fun e mem => ⟨is.sublist.subset mem,?_⟩,is.serves sorted⟩
  have kept : ∀ {es ks : List Item} {last : Option Item}, Run limit.val es last ks → ∀ e ∈ ks,
      e.func_off.val < limit.val ∨ Boundary e = false := by
    intro es ks last h
    induction h with
    | nil => simp
    | skip _ _ ih => exact ih
    | keep _ _ pass ih =>
      intro e mem
      rcases List.mem_append.mp mem with mem | mem
      · exact ih e mem
      · rw [List.mem_singleton.mp mem]; exact pass
    | drop _ _ _ _ ih => exact ih
  rcases kept is e mem with low | function
  · exact Nat.le_of_lt low
  · exact functions e (is.sublist.subset mem) function

#print axioms compacted

end UnwindFinish
