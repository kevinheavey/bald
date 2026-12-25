import ShortSettleProofs

/-! Both descriptions find the same code for an unwind record. -/
namespace Short
open SystemLink (ObjectFile InputSymbol Place Key)
open SystemLink.Meaning
open Relr

variable {c : Case} {x : Inputs} {l : Layout}

theorem wins_one {p i q j : Nat} (a : Wins x p i) (b : Wins x q j) (same : x[p]!.symbols[i]!.name = x[q]!.symbols[j]!.name) : p = q ∧ i = j := by
  have one := a.2.2.2 q b.1 j b.2.1 same.symm
  have two := b.2.2.2 p a.1 i a.2.1 same
  have := one.2 (by omega)
  have := two.2 (by omega)
  omega

/-- A symbol refers to one thing. -/
theorem refers_one {o i : Nat} {t u : Target} {m n : Nat} (a : Refers x o i t m) (b : Refers x o i u n) : t = u ∧ m = n := by
  unfold Refers at a b
  dsimp only at a b
  split at a
  · rename_i z
    rw [ite_eq_left z] at b
    exact ⟨a.2.1.trans b.2.1.symm,a.2.2.trans b.2.2.symm⟩
  · rename_i z
    rw [ite_eq_right z] at b
    rcases a with ⟨p,j,w,name,rfl,rfl⟩ | ⟨none_,rfl,rfl⟩
    · rcases b with ⟨q,k,v,name',rfl,rfl⟩ | ⟨none_,_,_⟩
      · obtain ⟨rfl,rfl⟩ := wins_one w v (name.trans name'.symm)
        exact ⟨rfl,rfl⟩
      · exact absurd (none_ p w.1 j w.2.1 name) w.2.2.1
    · rcases b with ⟨q,k,v,name',_,_⟩ | ⟨_,rfl,rfl⟩
      · exact absurd (none_ q v.1 k v.2.1 name') v.2.2.1
      · exact ⟨rfl,rfl⟩

theorem subject_of {r : SystemLink.Frames.Record} {s : SystemLink.Reloc} (mem : s ∈ r.relocs) (at_ : s.offset = r.start+8)
    (one : ∀ s' ∈ r.relocs, s'.offset = s.offset → s' = s) : r.subject = .ok s := by
  unfold SystemLink.Frames.Record.subject
  cases found : r.relocs.find? (·.offset == r.start+8) with
  | none =>
    have := Array.find?_eq_none.mp found s mem
    simp [at_] at this
  | some s' =>
    have a := Array.mem_of_find?_eq_some found
    have b := Array.find?_some found
    rw [one s' a (by rw [at_]; simpa using b)]

/-- The size of a field, for the relocations of an unwind record. -/
theorem width_same {code : Nat} (mem : code ∈ [1,2,10,24]) {rule : SystemLink.Rule} (ok : SystemLink.X86.rule code = some rule) {n : Nat}
    (width : (formula code).map (·.2.1) = some n) : rule.width = n ∧ (n = 4 ∨ n = 8) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> cases ok <;> cases width <;> simp [SystemLink.Rule.whole]

theorem num_same {o : Object} {s : Nat} {d : SystemLink.Contribution} (same : Contents o s d) (stored : o.sections[s]!.zeros = false)
    (forward : o.sections[s]!.backwards = false) {u n : Nat} (fits : u+n ≤ d.size) : num d.data u n = num o.bytes (o.sections[s]!.offset+u) n := by
  have bytes : ∀ v, v < d.size → byte d.data v = byte o.bytes (o.sections[s]!.offset+v) := by
    intro v lt
    rw [← byte_eq d.data,same.data stored v]
    unfold Object.byteAt Section.source
    dsimp only
    rw [ite_eq_left (by rw [← same.size]; omega),forward]
    rfl
  unfold num
  have all : ∀ (xs : List Nat), (∀ i ∈ xs, i < n) → xs.foldr (fun i v => byte d.data (u+i)+256*v) 0 = xs.foldr (fun i v => byte o.bytes (o.sections[s]!.offset+u+i)+256*v) 0 := by
    intro xs h
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldr_cons,List.foldr_cons,ih fun i m => h i (List.mem_cons_of_mem _ m),Nat.add_assoc,bytes _ (by have := h i List.mem_cons_self; omega)]
  exact all _ fun i m => List.mem_range.mp m

/-- **The code of a record**, as the detailed description finds it. -/
theorem covers_for {common : Nat × Nat → Option Name} (ad : Addressed x l c common) {i o s : Nat} {rs : Array SystemLink.Frames.Record}
    (file : c.program.atoms[i]!.file = o) (same : Contents x[o]! s c.program.atoms[i]!.data) (alike : Alike x[o]! s c.program.atoms[i]!.data rs)
    (tidy : Tidy x[o]!.sections[s]! c.program.atoms[i]!.data) (based : ∀ q ∈ l.kept, common q = none → Case.mergeable (origin_ c q) = false → SystemLink.Frames.named (origin_ c q) = false → ∃ base, c.places.base[q]? = some base)
    (named : ∀ r ∈ c.program.atoms[i]!.data.relocs, ∃ t kind, Refers x o r.symbol t kind ∧ Meets x c common (c.link.key o r.symbol) (c.place (c.link.key o r.symbol)) t)
    {r header : SystemLink.Frames.Record} (mr : r ∈ rs) (cie : r.cie = some header.start) (described : c.described c.program.atoms[i]! r = true)
    {f : Frame} (matches_ : Matches r f) {code size : Nat} (covers : l.covers x o s f code size) : For c i r header code size := by
  obtain ⟨_,y,my,at_,to,j,kind,n,refers,kept,width,rfl,rfl⟩ := covers
  rw [same.relocs,List.mem_map] at my
  obtain ⟨z,mz,rfl⟩ := my
  have mz := Array.mem_toList_iff.mp mz
  dsimp only at at_ refers width
  rw [matches_.1] at at_
  -- The relocation is one of the record.
  have long := alike.long r mr
  have more : r.start+8 < r.start+r.size := by
    unfold Case.described at described
    rw [cie] at described
    have described := getD_true described
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at described
    obtain ⟨_,_,y,found,_⟩ := described
    unfold SystemLink.Frames.Record.subject at found
    cases e : r.relocs.find? (·.offset == r.start+8) with
    | none => rw [e] at found; cases found
    | some y =>
      have a := (alike.inside r mr y (Array.mem_toList_iff.mpr (Array.mem_of_find?_eq_some e))).2
      have b : y.offset = r.start+8 := by simpa using Array.find?_some e
      omega
  have own : z ∈ r.relocs := by
    rcases alike.relocs z mz with ⟨r',mr',h⟩ | late
    · have in_ := (alike.inside r' mr' z h).2
      rcases alike.apart r mr r' mr' with e | e | e
      · rw [e]; exact Array.mem_toList_iff.mp h
      · omega
      · omega
    · have := late r mr; omega
  have one : ∀ s' ∈ r.relocs, s'.offset = z.offset → s' = z := by
    intro s' ms e
    have ms := (alike.inside r mr s' (Array.mem_toList_iff.mpr ms)).1
    obtain ⟨a,ha,ea⟩ := Array.getElem_of_mem ms
    obtain ⟨b,hb,eb⟩ := Array.getElem_of_mem mz
    rcases Nat.lt_trichotomy a b with lt | rfl | lt
    · have := tidy.ascend a b lt hb
      rw [getElem!_pos _ a ha,getElem!_pos _ b hb,ea,eb] at this; omega
    · exact ea.symm.trans eb
    · have := tidy.ascend b a lt ha
      rw [getElem!_pos _ a ha,getElem!_pos _ b hb,ea,eb] at this; omega
  have subject := subject_of own at_ one
  obtain ⟨codes,positive⟩ := tidy.codes z mz
  unfold Case.described at described
  rw [cie] at described
  have described := getD_true described
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,subject] at described
  obtain ⟨enc,encoding,_,found,rule,rule_,⟨pointer,wide⟩,solid⟩ := described
  cases found
  obtain ⟨width_,four⟩ := width_same codes rule_ width
  -- Its symbol is the function for both.
  obtain ⟨t,kind',refers',meets⟩ := named z mz
  obtain ⟨rfl,_⟩ := refers_one refers refers'
  rw [file] at solid
  generalize place : c.place (c.link.key o z.symbol) = p at meets solid
  cases meets with
  | inside own_ =>
    obtain ⟨g,m⟩ := to
    dsimp only at *
    rw [Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true'] at solid
    obtain ⟨solid,other⟩ := solid
    obtain ⟨base,home⟩ := based (g,m) kept own_ solid other
    refine ⟨⟨z,g,m,j,base+j,by rw [subject]; rfl,by rw [file]; exact place,by unfold Case.home; rw [home]; rfl,?_⟩,enc,encoding,?_⟩
    · rw [ad.whole (g,m) own_ solid base home]
      omega
    · unfold SystemLink.Frames.extent
      rw [pointer,width_]
      simp only [machine_read]
      refine congrArg some ?_
      rw [matches_.1,num_same same alike.stored alike.forward (by omega)]
      congr 1
      show x[o]!.sections[s]!.offset+_ = x[o]!.sections[s]!.offset+_+_+_
      omega

end Short
