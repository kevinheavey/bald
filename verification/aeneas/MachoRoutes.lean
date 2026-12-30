import MachoRows

/-! Which output section takes an input section: the one with the names that `section_names` gives. `Routes` remembers this by the input's own names, and by the
last input. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got)
namespace MachoRoutes
set_option linter.unusedSimpArgs false

/-! ## Maps -/

/-- An equality that says whether two things are the same. -/
def Lawful {K : Type} (eq : core.cmp.Eq K) : Prop := ∀ a b r, eq.partialEqInst.eq a b = ok r → (r = true ↔ a = b)

theorem searched {K V : Type} {eq : core.cmp.Eq K} (law : Lawful eq) {k : K} {l : List (K × V)} {o : Option V}
    (run : std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k l = ok o) : ∀ v, o = some v → (k,v) ∈ l := by
  induction l with
  | nil =>
    unfold std.collections.hash.map.search at run
    obtain rfl := got run
    simp
  | cons e l ih =>
    obtain ⟨q,w⟩ := e
    unfold std.collections.hash.map.search at run
    obtain ⟨q',b,run⟩ := step run
    obtain rfl : q = q' := got b
    obtain ⟨r,cmp,run⟩ := step run
    have same := law _ _ _ cmp
    intro v o_
    cases r with
    | true =>
      obtain rfl := got (show ok (some w) = ok o from run)
      obtain rfl := Option.some.inj o_
      simp [same.mp rfl]
    | false => exact List.mem_cons_of_mem _ (ih run v o_)

theorem placed {K V : Type} {eq : core.cmp.Eq K} (law : Lawful eq) {k : K} {l : List (K × V)} {o : Option Nat} (run : std.collections.hash.map.place eq k l = ok o) :
    ∀ n, o = some n → ∃ v, l[n]? = some (k,v) := by
  induction l generalizing o with
  | nil =>
    unfold std.collections.hash.map.place at run
    obtain rfl := got run
    simp
  | cons e l ih =>
    obtain ⟨q,w⟩ := e
    unfold std.collections.hash.map.place at run
    obtain ⟨r,cmp,run⟩ := step run
    have same := law _ _ _ cmp
    intro n o_
    cases r with
    | true =>
      obtain rfl := got (show ok (some 0) = ok o from run)
      obtain rfl := Option.some.inj o_
      exact ⟨w,by simp [same.mp rfl]⟩
    | false =>
      obtain ⟨m,rest,run⟩ := step (show (std.collections.hash.map.place eq k l >>= fun n => ok (n.map (· + 1))) = ok o from run)
      obtain rfl := got run
      cases m with
      | none => simp at o_
      | some m =>
        obtain rfl : m+1 = n := by simpa using o_
        simpa using ih rest m rfl

/-- `entry(k).or_insert(v)` finds what the map has for `k`, or adds `v`. -/
theorem inserted {K V : Type} {eq : core.cmp.Eq K} (law : Lawful eq) {m : std.collections.hash.map.HashMap K V} {k : K} {v w : V} {e back back'}
    (run : std.collections.hash.map.HashMap.entry eq m k = ok (e,back)) (more : std.collections.hash.map.Entry.or_insert e v = ok (w,back')) :
    ((k,w) ∈ m.entries ∧ (back (back' w)).entries = m.entries) ∨ (w = v ∧ (back (back' w)).entries = (k,v) :: m.entries) := by
  unfold std.collections.hash.map.HashMap.entry at run
  obtain ⟨o,at_,run⟩ := step run
  obtain ⟨rfl,rfl⟩ : _ = e ∧ _ = back := by simpa using got run
  cases o with
  | none =>
    simp only [std.collections.hash.map.Entry.or_insert] at more
    obtain ⟨rfl,rfl⟩ : v = w ∧ _ = back' := by simpa using got more
    exact .inr ⟨rfl,rfl⟩
  | some n =>
    obtain ⟨x,x_⟩ := placed law at_ n rfl
    simp only [std.collections.hash.map.Entry.or_insert,x_] at more
    obtain ⟨rfl,rfl⟩ : x = w ∧ _ = back' := by simpa using got more
    refine .inl ⟨List.mem_of_getElem? x_,?_⟩
    show m.entries.set n (k,x) = _
    obtain ⟨h,x_⟩ := List.getElem?_eq_some_iff.mp x_
    rw [← x_,List.set_getElem_self]

/-! ## Keys -/

/-- A name that fits a field of a load command: at most 16 bytes, none of them zero. -/
structure Fits (s : Str) : Prop where
  short : s.val.length ≤ 16
  full : ∀ b ∈ s.val, b.val ≠ 0

/-- Padding loses nothing. -/
theorem unpadded {l m : List Std.U8} (hl : ∀ b ∈ l, b.val ≠ 0) (hm : ∀ b ∈ m, b.val ≠ 0) {i j : Nat} (h : l ++ List.replicate i 0#u8 = m ++ List.replicate j 0#u8) : l = m := by
  have keep : ∀ (l : List Std.U8) (i : Nat), (∀ b ∈ l, b.val ≠ 0) → (l ++ List.replicate i 0#u8).filter (·.val ≠ 0) = l := by
    intro l i h
    rw [List.filter_append,List.filter_eq_self.mpr (by simpa using h),List.filter_eq_nil_iff.mpr (by intro b m; obtain rfl := (List.mem_replicate.mp m).2; simp),List.append_nil]
  rw [← keep l i hl,h,keep m j hm]

theorem field_is {s t : Str} (hs : Fits s) (ht : Fits t) {a : Std.Array Std.U8 16#usize} (x : bald_macho_section_name.SectionName.field s = ok a)
    (y : bald_macho_section_name.SectionName.field t = ok a) : s = t := by
  unfold bald_macho_section_name.SectionName.field at x y
  have same := congrArg (·.val) ((got x).trans (got y).symm)
  simp only [Array.make,Array.from_val,List.take_of_length_le hs.short,List.take_of_length_le ht.short] at same
  exact Slice.eq_iff .. |>.mpr (unpadded hs.full ht.full same)

/-- An input section whose names fit. -/
def Named (s : bald_macho_input.MachoSection) : Prop := Fits s.segname ∧ Fits s.sectname

theorem key_fields {s t : bald_macho_input.MachoSection} (hs : Named s) (ht : Named t) {k} (x : input_key s = ok k) (y : input_key t = ok k) :
    s.segname = t.segname ∧ s.sectname = t.sectname ∧ ∃ c d, bald_macho_input.MachoSection.sect_type s = ok c ∧ bald_macho_input.MachoSection.sect_type t = ok d ∧
      (c = bald_macho_types.S_CSTRING_LITERALS ↔ d = bald_macho_types.S_CSTRING_LITERALS) := by
  unfold input_key at x y
  obtain ⟨a,xa,x⟩ := step x
  obtain ⟨b,xb,x⟩ := step x
  obtain ⟨c,xc,x⟩ := step x
  obtain ⟨a',ya,y⟩ := step y
  obtain ⟨b',yb,y⟩ := step y
  obtain ⟨c',yc,y⟩ := step y
  have := (got x).trans (got y).symm
  simp only [Prod.mk.injEq,decide_eq_decide] at this
  obtain ⟨rfl,rfl,same⟩ := this
  exact ⟨field_is hs.1 ht.1 xa ya,field_is hs.2 ht.2 xb yb,c,c',xc,yc,same⟩

/-- **The key of an input section decides its names in the output.** -/
theorem key_names {s t : bald_macho_input.MachoSection} (hs : Named s) (ht : Named t) {k} (x : input_key s = ok k) (y : input_key t = ok k) (separate : Bool)
    (routing : bald_macho_section_renames.Routing) : section_names s separate routing = section_names t separate routing := by
  obtain ⟨one,two,c,d,xc,yc,same⟩ := key_fields hs ht x y
  unfold section_names
  simp only [xc,yc,one,two,bind_ok,same]

/-! ## Equality of the keys -/

theorem array_law {a b : Std.Array Std.U8 16#usize} {r : Bool} (run : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok r) : r = true ↔ a = b := by
  have slices := core.slice.cmp.PartialEqSlice.eq_u8 a.to_slice b.to_slice
  have same : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a.to_slice b.to_slice = core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b := by
    unfold core.slice.cmp.PartialEqSlice.eq core.array.equality.PartialEqArray.eq
    simp [Array.to_slice]
  rw [same,run] at slices
  rw [got slices,beq_iff_eq,(List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h)).eq_iff]
  simp only [Array.to_slice,Slice.from_val]
  exact (Array.eq_iff ..).symm

theorem key_law : Lawful (TupleVUT.Insts.CoreCmpEq (Array.Insts.CoreCmpEq 16#usize core.cmp.EqU8) (Array.Insts.CoreCmpEq 16#usize core.cmp.EqU8) Bool.Insts.CoreCmpEq) := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ r run
  change core.tuple.PartialEqTriple.eq _ _ _ _ _ = _ at run
  unfold core.tuple.PartialEqTriple.eq core.tuple.PartialEqPair.eq at run
  obtain ⟨p,p_,run⟩ := step run
  have p_ := array_law p_
  cases p with
  | false => obtain rfl := got (show ok false = ok r from run); simp at p_; simp [p_]
  | true =>
  obtain ⟨q,q_,run⟩ := step run
  have q_ := array_law q_
  cases q with
  | false => obtain rfl := got (show ok false = ok r from run); simp at q_; simp [q_]
  | true =>
  obtain rfl := got (show ok (decide (c = z)) = ok r from run)
  simp at p_ q_
  simp [p_,q_]

theorem names_law : Lawful (Pair.Insts.CoreCmpEq (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq) (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)) := by
  rintro ⟨a,b⟩ ⟨x,y⟩ r run
  change core.tuple.PartialEqPair.eq _ _ _ _ = _ at run
  unfold core.tuple.PartialEqPair.eq at run
  obtain ⟨p,p_,run⟩ := step run
  obtain rfl : decide (a = x) = p := got p_
  by_cases same : a = x
  · simp only [same,decide_true,ite_true] at run
    obtain rfl : decide (b = y) = r := got run
    simp [same]
  · simp only [same,decide_false,Bool.false_eq_true,ite_false] at run
    obtain rfl := got run
    simp [same]

/-! ## The sections so far -/

/-- An output section with these names. -/
def Bears (s : bald_macho_core.OutSec) (n : Str × Str) : Prop :=
  Str.Insts.AllocBorrowToOwnedString.to_owned n.1 = ok s.segname ∧ Str.Insts.AllocBorrowToOwnedString.to_owned n.2 = ok s.sectname

/-- **What `Routes` remembers** about the output sections `l`, or whatever stands for them, which `Has` names. -/
structure Knows {T : Type} (Has : T → Str × Str → Prop) (r : Routes) (separate : Bool) (routing : bald_macho_section_renames.Routing) (l : List T) : Prop where
  count : r.by_name.entries.length = l.length
  names : ∀ n i, (n,i) ∈ r.by_name.entries → ∃ s, l[i.val]? = some s ∧ Has s n
  inputs : ∀ k i, (k,i) ∈ r.by_input.entries → ∀ s, Named s → input_key s = ok k → ∃ n t, section_names s separate routing = ok n ∧ l[i.val]? = some t ∧ Has t n
  last : ∀ k i, r.previous = some (k,i) → ∀ s, Named s → input_key s = ok k → ∃ n t, section_names s separate routing = ok n ∧ l[i.val]? = some t ∧ Has t n

variable {T : Type} {Has : T → Str × Str → Prop} {separate : Bool} {routing : bald_macho_section_renames.Routing}

theorem Knows.none : Knows Has ⟨none,⟨[]⟩,⟨[]⟩⟩ separate routing [] := ⟨rfl,by simp,by simp,by simp⟩

/-- **The output section of an input**: one of those that are there, which has the right names, or a new one at the end. -/
theorem look_up_is {r r' : Routes} {l : List T} (h : Knows Has r separate routing l) {s : bald_macho_input.MachoSection} (fits : Named s) {k i}
    (key : input_key s = ok k) (run : Routes.look_up r k s separate routing = ok (i,r')) :
    ∃ n, section_names s separate routing = ok n ∧ r'.previous = r.previous ∧ (((∃ t, l[i.val]? = some t ∧ Has t n) ∧ Knows Has r' separate routing l) ∨
      (i.val = l.length ∧ ∀ t, Has t n → Knows Has r' separate routing (l ++ [t]))) := by
  unfold Routes.look_up std.collections.hash.map.HashMap.get at run
  obtain ⟨o,found,run⟩ := step run
  cases o with
  | some i' =>
    obtain ⟨rfl,rfl⟩ : i' = i ∧ r = r' := by simpa using got run
    obtain ⟨n,t,n_,at_,bears⟩ := h.inputs k i' (searched key_law found _ rfl) s fits key
    exact ⟨n,n_,rfl,.inl ⟨⟨t,at_,bears⟩,h⟩⟩
  | none =>
  obtain ⟨m,m_,run⟩ := step run
  obtain ⟨n,n_,run⟩ := step run
  obtain ⟨⟨e,back⟩,entry,run⟩ := step run
  obtain ⟨⟨w,back'⟩,insert,run⟩ := step run
  obtain ⟨⟨old,hm⟩,more,done_⟩ := step run
  have m_ : m.val = l.length := by
    unfold std.collections.hash.map.HashMap.len at m_
    split at m_
    · rw [← got m_,← h.count]; rfl
    · simp at m_
  have hm_ : hm.entries = (k,w) :: r.by_input.entries := by
    unfold std.collections.hash.map.HashMap.insert at more
    obtain ⟨_,_,more⟩ := step more
    obtain ⟨_,rfl⟩ : _ = old ∧ _ = hm := by simpa using got more
    rfl
  have fresh : ∀ k' i', (k',i') ∈ hm.entries → (k' = k ∧ i' = w) ∨ (k',i') ∈ r.by_input.entries := by
    rw [hm_]; intro k' i' m
    rcases List.mem_cons.mp m with m | m
    · exact .inl (by simpa using m)
    · exact .inr m
  refine ⟨n,n_,?_⟩
  rcases inserted names_law entry insert with ⟨mem,same⟩ | ⟨rfl,same⟩
  · obtain ⟨t,at_,bears⟩ := h.names _ _ mem
    obtain ⟨rfl,rfl⟩ : w = i ∧ _ = r' := by simpa using got done_
    refine ⟨rfl,.inl ⟨⟨t,at_,bears⟩,⟨by rw [← h.count]; exact congrArg _ same,by intro n i m; exact h.names n i (same ▸ m),?_,h.last⟩⟩⟩
    intro k' i' m s' fits' key'
    rcases fresh k' i' m with ⟨rfl,rfl⟩ | m
    · exact ⟨n,t,(key_names fits' fits key' key ..).trans n_,at_,bears⟩
    · exact h.inputs k' i' m s' fits' key'
  · obtain ⟨rfl,rfl⟩ : w = i ∧ _ = r' := by simpa using got done_
    refine ⟨rfl,.inr ⟨m_,fun t bears => ?_⟩⟩
    have old : ∀ {i : Nat} {u}, l[i]? = some u → (l ++ [t])[i]? = some u := fun h => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h
    have here_ : (l ++ [t])[w.val]? = some t := by rw [m_]; simp
    refine ⟨?_,?_,?_,?_⟩
    · show (back (back' w)).entries.length = _
      rw [same]; simp [h.count]
    · intro n' i' m
      rcases List.mem_cons.mp (same ▸ m) with m | m
      · obtain ⟨rfl,rfl⟩ : n' = n ∧ i' = w := by simpa using m
        exact ⟨t,here_,bears⟩
      · obtain ⟨u,at_,b⟩ := h.names n' i' m
        exact ⟨u,old at_,b⟩
    · intro k' i' m s' fits' key'
      rcases fresh k' i' m with ⟨rfl,rfl⟩ | m
      · exact ⟨n,t,(key_names fits' fits key' key ..).trans n_,here_,bears⟩
      · obtain ⟨n',u,x,at_,b⟩ := h.inputs k' i' m s' fits' key'
        exact ⟨n',u,x,old at_,b⟩
    · intro k' i' m s' fits' key'
      obtain ⟨n',u,x,at_,b⟩ := h.last k' i' m s' fits' key'
      exact ⟨n',u,x,old at_,b⟩

/-- **`find` agrees**, also when it only remembers the last input. -/
theorem find_is {r r' : Routes} {l : List T} (h : Knows Has r separate routing l) {s : bald_macho_input.MachoSection} (fits : Named s) {i}
    (run : Routes.find r s separate routing = ok (i,r')) :
    ∃ n, section_names s separate routing = ok n ∧ (((∃ t, l[i.val]? = some t ∧ Has t n) ∧ Knows Has r' separate routing l) ∨
      (i.val = l.length ∧ ∀ t, Has t n → Knows Has r' separate routing (l ++ [t]))) := by
  unfold Routes.find at run
  obtain ⟨k,key,run⟩ := step run
  have go : ∀ {i r1}, Routes.look_up r k s separate routing = ok (i,r1) →
      ∃ n, section_names s separate routing = ok n ∧ (((∃ t, l[i.val]? = some t ∧ Has t n) ∧ Knows Has { r1 with previous := some (k,i) } separate routing l) ∨
      (i.val = l.length ∧ ∀ t, Has t n → Knows Has { r1 with previous := some (k,i) } separate routing (l ++ [t]))) := by
    intro i r1 run
    obtain ⟨n,n_,_,cases_⟩ := look_up_is h fits key run
    refine ⟨n,n_,?_⟩
    rcases cases_ with ⟨⟨t,at_,bears⟩,h'⟩ | ⟨at_,h'⟩
    · refine .inl ⟨⟨t,at_,bears⟩,⟨h'.count,h'.names,h'.inputs,?_⟩⟩
      intro k' i' m s' fits' key'
      obtain ⟨rfl,rfl⟩ : k = k' ∧ i = i' := by simpa using m
      exact ⟨n,t,(key_names fits' fits key' key ..).trans n_,at_,bears⟩
    · refine .inr ⟨at_,fun t bears => ⟨(h' t bears).count,(h' t bears).names,(h' t bears).inputs,?_⟩⟩
      intro k' i' m s' fits' key'
      obtain ⟨rfl,rfl⟩ : k = k' ∧ i = i' := by simpa using m
      exact ⟨n,t,(key_names fits' fits key' key ..).trans n_,by rw [at_]; simp,bears⟩
  cases prev : r.previous with
  | none =>
    simp only [prev] at run
    obtain ⟨⟨i1,r1⟩,look,run⟩ := step run
    obtain ⟨rfl,rfl⟩ : i1 = i ∧ _ = r' := by simpa using got run
    exact go look
  | some p =>
    obtain ⟨prior,i0⟩ := p
    simp only [prev] at run
    obtain ⟨b,cmp,run⟩ := step run
    have same := key_law _ _ _ cmp
    cases b with
    | true =>
      obtain rfl := same.mp rfl
      obtain ⟨rfl,rfl⟩ : i0 = i ∧ r = r' := by simpa using got run
      obtain ⟨n,t,n_,at_,bears⟩ := h.last _ _ prev s fits key
      exact ⟨n,n_,.inl ⟨⟨t,at_,bears⟩,h⟩⟩
    | false =>
      obtain ⟨⟨i1,r1⟩,look,run⟩ := step run
      obtain ⟨rfl,rfl⟩ : i1 = i ∧ _ = r' := by simpa using got run
      exact go look

#print axioms key_names
#print axioms look_up_is
end MachoRoutes
