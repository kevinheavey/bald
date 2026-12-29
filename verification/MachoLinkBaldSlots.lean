import MachoLinkBaldFile

/-! Pointers of the indirect symbol table. Bald adds relocation records for them and drops those that they replace, before the records are joined.
The Lean linker does the same to the joined fixups. -/
namespace MachoLink.Bald
open CoreLink Read

variable {arch : Arch} {resolve : Raw → Result Target}

/-- What one more record leads to is at its place, and so was the half before it. -/
theorem join_ok {pending : Option Pending} {r : Raw} {x} (h : joinRecord arch resolve pending r = .ok x) : (∀ p ∈ pending, p.record.address = r.address) ∧
    match x with
    | .inl half => half.record.address = r.address ∧ pending = none
    | .inr f => f.offset = r.address := by
  unfold joinRecord at h
  obtain ⟨_,near,h⟩ := bind_ok.mp h
  have near : ∀ p ∈ pending, p.record.address = r.address := by
    intro p hp
    have := require_ok.mp near
    rw [Option.mem_def.mp hp] at this
    simpa using this
  refine ⟨near,?_⟩
  split at h
  · obtain ⟨_,none_,h⟩ := bind_ok.mp h
    cases h
    exact ⟨rfl,by simpa using require_ok.mp none_⟩
  · split at h
    · obtain ⟨_,none_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
      exact ⟨rfl,by simpa using require_ok.mp none_⟩
    · obtain ⟨_,_,h⟩ := bind_ok.mp h
      obtain ⟨_,_,h⟩ := bind_ok.mp h
      cases h
      rfl

private theorem joined_next {pending : Option Pending} {r : Raw} {rs : List Raw} {f : Fixup} {tail : List Fixup} (step : joinRecord arch resolve pending r = .ok (.inr f))
    (run : joined arch resolve none rs = .ok tail) : joined arch resolve pending (r :: rs) = .ok (f :: tail) := by
  unfold joined
  rw [step]
  show (joined arch resolve none rs >>= _) = _
  rw [run]; rfl

/-- Without the records at some places, only the fixups there are missing. -/
theorem joined_dropped (drop : Nat → Bool) : ∀ {rs : List Raw} {pending : Option Pending} {fs : List Fixup}, joined arch resolve pending rs = .ok fs →
    joined arch resolve (pending.filter fun p => !drop p.record.address) (rs.filter fun r => !drop r.address) = .ok (fs.filter fun f => !drop f.offset)
  | [], pending, fs, h => by
    unfold joined at h
    obtain ⟨_,last,h⟩ := bind_ok.mp h
    cases h
    have last : pending = none := by simpa using require_ok.mp last
    subst last
    rfl
  | r :: rs, pending, fs, h => by
    unfold joined at h
    obtain ⟨x,step,h⟩ := bind_ok.mp h
    obtain ⟨near,what⟩ := join_ok step
    cases gone : drop r.address
    · have : pending.filter (fun p => !drop p.record.address) = pending := by
        cases pending with
        | none => rfl
        | some p => simp [Option.filter,near p (by simp),gone]
      rw [List.filter_cons_of_pos (by simp [gone]),this]
      cases x with
      | inl half =>
        unfold joined
        rw [step]
        have := joined_dropped drop h
        rw [show Option.filter (fun p => !drop p.record.address) (some half) = some half by simp [Option.filter,what.1,gone]] at this
        exact this
      | inr f =>
        obtain ⟨tail,run,h⟩ := bind_ok.mp h
        cases h
        rw [List.filter_cons_of_pos (by simp [show f.offset = r.address from what,gone])]
        exact joined_next step (joined_dropped drop run)
    · have : pending.filter (fun p => !drop p.record.address) = none := by
        cases pending with
        | none => rfl
        | some p => simp [Option.filter,near p (by simp),gone]
      rw [List.filter_cons_of_neg (by simp [gone]),this]
      cases x with
      | inl half =>
        have := joined_dropped drop h
        rwa [show Option.filter (fun p => !drop p.record.address) (some half) = none by simp [Option.filter,what.1,gone]] at this
      | inr f =>
        obtain ⟨tail,run,h⟩ := bind_ok.mp h
        cases h
        rw [List.filter_cons_of_neg (by simp [show f.offset = r.address from what,gone])]
        exact joined_dropped drop run

/-- The fixups are where the records are. -/
theorem joined_places : ∀ {rs : List Raw} {pending : Option Pending} {fs : List Fixup}, joined arch resolve pending rs = .ok fs →
    ∀ a, ((∃ f ∈ fs, f.offset = a) ↔ (∃ p ∈ pending, p.record.address = a) ∨ ∃ r ∈ rs, r.address = a)
  | [], pending, fs, h, a => by
    unfold joined at h
    obtain ⟨_,last,h⟩ := bind_ok.mp h
    cases h
    have last : pending = none := by simpa using require_ok.mp last
    simp [last]
  | r :: rs, pending, fs, h, a => by
    unfold joined at h
    obtain ⟨x,step,h⟩ := bind_ok.mp h
    obtain ⟨near,what⟩ := join_ok step
    have here : (∃ p ∈ pending, p.record.address = a) → r.address = a := fun ⟨p,hp,e⟩ => (near p hp).symm.trans e
    cases x with
    | inl half =>
      rw [joined_places h a]
      simp only [List.mem_cons,Option.mem_def,Option.some.injEq,exists_eq_left',what.1,exists_eq_or_imp]
      constructor
      · exact .inr
      · rintro (h | h)
        · exact .inl (here h)
        · exact h
    | inr f =>
      obtain ⟨tail,run,h⟩ := bind_ok.mp h
      cases h
      have more := joined_places run a
      simp only [List.mem_cons,exists_eq_or_imp,more,show f.offset = r.address from what]
      constructor
      · rintro (h | h | h)
        · exact .inr (.inl h)
        · simp at h
        · exact .inr (.inr h)
      · rintro (h | h | h)
        · exact .inl (here h)
        · exact .inl h
        · exact .inr (.inr h)

/-- More records after those that end a pair. -/
theorem joined_append {ss : List Raw} {gs : List Fixup} (more : joined arch resolve none ss = .ok gs) : ∀ {rs : List Raw} {pending : Option Pending} {fs : List Fixup},
    joined arch resolve pending rs = .ok fs → joined arch resolve pending (rs++ss) = .ok (fs++gs)
  | [], pending, fs, h => by
    unfold joined at h
    obtain ⟨_,last,h⟩ := bind_ok.mp h
    cases h
    have last : pending = none := by simpa using require_ok.mp last
    subst last
    exact more
  | r :: rs, pending, fs, h => by
    unfold joined at h
    obtain ⟨x,step,h⟩ := bind_ok.mp h
    rw [List.cons_append]
    cases x with
    | inl half =>
      unfold joined
      rw [step]
      exact joined_append more h
    | inr f =>
      obtain ⟨tail,run,h⟩ := bind_ok.mp h
      cases h
      exact joined_next step (joined_append more run)

/-- A record like the ones that Bald makes. -/
theorem joined_plain : ∀ {ss : List (Raw × Target)}, (∀ x ∈ ss, x.1.code = 0 ∧ resolve x.1 = .ok x.2) →
    joined arch resolve none (ss.map (·.1)) = .ok (ss.map fun x => ⟨x.1.address,⟨0,x.1.width,x.1.pcrel,none⟩,x.2,0⟩)
  | [], _ => rfl
  | (r,t) :: ss, h => by
    obtain ⟨code,to⟩ := h (r,t) (by simp)
    have more := joined_plain fun x m => h x (List.mem_cons_of_mem _ m)
    rw [List.map_cons]
    have a : (some r.code == addendCode arch) = false := by rw [show r.code = 0 from code]; cases arch <;> rfl
    have b : (r.code == subtractorCode arch) = false := by rw [show r.code = 0 from code]; cases arch <;> rfl
    have step : joinRecord arch resolve none r = .ok (.inr ⟨r.address,⟨0,r.width,r.pcrel,none⟩,t,0⟩) := by
      unfold joinRecord
      simp only [a,b,Bool.false_eq_true,ite_false]
      simp only [show resolve r = .ok t from to,show r.code = 0 from code]
      rfl
    exact joined_next step more

/-! ## Contents -/

private theorem fill_get (p k : Nat) : ∀ (n : Nat) (d : ByteArray), ((List.range n).foldl (fun d j => d.set! (p+j) 0) d).size = d.size ∧
    (k < d.size → ((List.range n).foldl (fun d j => d.set! (p+j) 0) d).data[k]? = if p ≤ k ∧ k < p+n then some 0 else d.data[k]?)
  | 0, d => ⟨rfl,fun _ => by rw [ite_eq_right (by omega)]; rfl⟩
  | n+1, d => by
    obtain ⟨size,get⟩ := fill_get p k n d
    rw [List.range_succ,List.foldl_append]
    generalize (List.range n).foldl (fun d j => d.set! (p+j) 0) d = e at size get
    have data : (e.set! (p+n) 0).data = e.data.set! (p+n) 0 := rfl
    have long : (e.set! (p+n) 0).size = e.size := by show (e.set! (p+n) 0).data.size = e.data.size; rw [data]; simp
    refine ⟨long.trans size,fun h => ?_⟩
    show (e.set! (p+n) 0).data[k]? = _
    rw [data,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,get h]
    have inside : k < e.data.size := by rw [← size] at h; exact h
    by_cases same : p+n = k
    · rw [ite_eq_left same,ite_eq_left (by omega),ite_eq_left (by omega)]
    · rw [ite_eq_right same]
      by_cases low : p ≤ k ∧ k < p+n
      · rw [ite_eq_left low,ite_eq_left (by omega)]
      · rw [ite_eq_right low,ite_eq_right (by omega)]

theorem clear_size (d : ByteArray) (p : Nat) : (clearSlot d p).size = d.size := (fill_get p 0 8 d).1

theorem clear_get (d : ByteArray) (p k : Nat) (h : k < d.size) : (clearSlot d p).data[k]? = if p ≤ k ∧ k < p+8 then some 0 else d.data[k]? :=
  (fill_get p k 8 d).2 h

/-- Eight bytes that are zero. -/
def Blank (d : ByteArray) (p : Nat) : Prop := ∀ k, p ≤ k → k < p+8 → d.data[k]? = some 0

theorem clear_blank {d : ByteArray} {p : Nat} (h : Blank d p) : clearSlot d p = d := by
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro k
  by_cases inside : k < d.size
  · rw [clear_get d p k inside]
    split
    · rename_i c; exact (h k c.1 c.2).symm
    · rfl
  · have e := clear_size d p
    generalize clearSlot d p = c at e
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt fun h => inside (e ▸ h)),Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

theorem blank_kept {d : ByteArray} {p : Nat} (q : Nat) (h : Blank d p) : Blank (clearSlot d q) p := by
  intro k low high
  have here := h k low high
  rw [clear_get d q k (Array.getElem?_eq_some_iff.mp here).1]
  split
  · rfl
  · exact here

/-! ## Slots -/

abbrev Found := Option (Reloc.Record × Bool)

/-- What Bald has found for slot `i`, against what the Lean linker finds: a record, and whether it replaces what the slot holds. -/
def Finds (s : Section) (resolve : Raw → Result Target) (covered : Bool) (i : Nat) (x : Found) (t : Option Target) : Prop :=
  (x = none ∧ t = none) ∨ ∃ rec rep to, x = some (rec,rep) ∧ t = some to ∧
    rec.offset = 8*i ∧ rec.code = 0 ∧ rec.pcrel = false ∧ rec.length = 3 ∧ resolve (raw rec) = .ok to ∧
    (rep = true → s.flags % 256 = 7 ∧ ∃ k, to = .symbol k) ∧
    (rep = false → s.flags % 256 = 7 → (∃ k, to = .symbol k) → covered = false ∧ Blank s.data (8*i))

def recordsOf (found : List Found) : List Reloc.Record := found.filterMap fun x => x.map (·.1)
def replacedOf (found : List Found) : List Nat := found.filterMap fun
  | some (r,true) => some r.offset
  | _ => none

/-- Slot after slot, from `i` on. -/
inductive Matched (P : Nat → Found → Option Target → Prop) : Nat → List Found → List (Nat × Option Target) → Prop
  | nil {i} : Matched P i [] []
  | cons {i x t xs ts} (here : P i x t) (more : Matched P (i+1) xs ts) : Matched P i (x :: xs) ((8*i,t) :: ts)

theorem matched {P : Nat → Found → Option Target → Prop} : ∀ {xs : List Found} {ts : List (Nat × Option Target)} (i : Nat), xs.length = ts.length →
    (∀ (k : Nat) x y, xs[k]? = some x → ts[k]? = some y → y.1 = 8*(i+k) ∧ P (i+k) x y.2) → Matched P i xs ts
  | [], [], _, _, _ => .nil
  | x :: xs, (p,t) :: ts, i, long, all => by
    obtain ⟨at_,here⟩ := all 0 x (p,t) rfl rfl
    have : p = 8*i := at_
    subst this
    refine .cons here (matched (i+1) (by simpa using long) fun k x y hx hy => ?_)
    have := all (k+1) x y (by simpa using hx) (by simpa using hy)
    rwa [show i+(k+1) = i+1+k by omega] at this

variable {s : Section} {covered : Nat → Bool}

private def adds (ts : List (Nat × Option Target)) : List Fixup := ts.filterMap fun (p,t) => t.map fun t => ⟨p,⟨0,8,false,none⟩,t,0⟩
private def lazies (type : Nat) (ts : List (Nat × Option Target)) : List Nat := ts.filterMap fun (p,t) => match t with
  | some (.symbol _) => if type == 7 then some p else none
  | _ => none

private theorem matched_records {i : Nat} {xs : List Found} {ts} (h : Matched (fun i => Finds s resolve (covered i) i) i xs ts) :
    joined arch resolve none ((recordsOf xs).map raw) = .ok (adds ts) := by
  induction h with
  | nil => rfl
  | @cons i x t xs ts here _ ih =>
    rcases here with ⟨rfl,rfl⟩ | ⟨rec,rep,to,rfl,rfl,offset,code,flat,long,named,_⟩
    · exact ih
    · have := joined_plain (arch := arch) (resolve := resolve) (ss := [(raw rec,to)]) (by simpa using ⟨code,named⟩)
      have := joined_append ih this
      simpa [recordsOf,adds,raw,offset,flat,long] using this

private theorem matched_data {i : Nat} {xs : List Found} {ts} (h : Matched (fun i => Finds s resolve (covered i) i) i xs ts) :
    ∀ d : ByteArray, (∀ p, Blank s.data p → Blank d p) → (lazies (s.flags % 256) ts).foldl clearSlot d = (replacedOf xs).foldl clearSlot d := by
  induction h with
  | nil => intro d _; rfl
  | @cons i x t xs ts here _ ih =>
    intro d kept
    rcases here with ⟨rfl,rfl⟩ | ⟨rec,rep,to,rfl,rfl,offset,_,_,_,_,yes,no⟩
    · exact ih d kept
    · cases rep with
      | true =>
        obtain ⟨type,k,rfl⟩ := yes rfl
        have := ih (clearSlot d (8*i)) fun p h => blank_kept _ (kept p h)
        simpa [lazies,replacedOf,type,offset] using this
      | false =>
        by_cases c : s.flags % 256 = 7 ∧ ∃ k, to = .symbol k
        · obtain ⟨type,k,rfl⟩ := c
          have := ih d kept
          rw [type] at this
          simpa [lazies,replacedOf,type,clear_blank (kept _ (no rfl type ⟨k,rfl⟩).2)] using this
        · have : lazies (s.flags % 256) ((8*i,some to) :: ts) = lazies (s.flags % 256) ts := by
            cases to with
            | section_ => rfl
            | symbol k =>
              have : ¬ s.flags % 256 = 7 := fun e => c ⟨e,k,rfl⟩
              simp [lazies,this]
          rw [this]
          exact ih d kept

private theorem matched_places {i : Nat} {xs : List Found} {ts} (h : Matched (fun i => Finds s resolve (covered i) i) i xs ts) (a : Nat)
    (own : ∀ i, a = 8*i → covered i = true) : a ∈ lazies (s.flags % 256) ts ↔ a ∈ replacedOf xs := by
  induction h with
  | nil => simp [lazies,replacedOf]
  | @cons i x t xs ts here _ ih =>
    rcases here with ⟨rfl,rfl⟩ | ⟨rec,rep,to,rfl,rfl,offset,_,_,_,_,yes,no⟩
    · exact ih
    · cases rep with
      | true =>
        obtain ⟨type,k,rfl⟩ := yes rfl
        rw [type] at ih
        have e : lazies (s.flags % 256) ((8*i,some (.symbol k)) :: ts) = 8*i :: lazies 7 ts := by simp [lazies,type]
        have e' : replacedOf (some (rec,true) :: xs) = 8*i :: replacedOf xs := by simp [replacedOf,offset]
        rw [e,e',List.mem_cons,List.mem_cons,ih]
      | false =>
        have e' : replacedOf (some (rec,false) :: xs) = replacedOf xs := rfl
        rw [e',← ih]
        by_cases c : s.flags % 256 = 7 ∧ ∃ k, to = .symbol k
        · obtain ⟨type,k,rfl⟩ := c
          have e : lazies (s.flags % 256) ((8*i,some (.symbol k)) :: ts) = 8*i :: lazies (s.flags % 256) ts := by simp [lazies,type]
          rw [e,List.mem_cons]
          constructor
          · rintro (h | h)
            · have := own i h
              rw [(no rfl type ⟨k,rfl⟩).1] at this
              cases this
            · exact h
          · exact .inr
        · have : lazies (s.flags % 256) ((8*i,some to) :: ts) = lazies (s.flags % 256) ts := by
            cases to with
            | section_ => rfl
            | symbol k =>
              have : ¬ s.flags % 256 = 7 := fun e => c ⟨e,k,rfl⟩
              simp [lazies,this]
          rw [this]

theorem slots_shape {s p : Section} {places table numbers} (lean : addSlots s places table numbers = .ok p) : p = { s with data := p.data, fixups := p.fixups } := by
  unfold addSlots at lean
  dsimp only at lean
  split at lean
  · cases lean; rfl
  · obtain ⟨_,_,lean⟩ := bind_ok.mp lean
    obtain ⟨_,_,lean⟩ := bind_ok.mp lean
    cases lean; rfl

theorem slots_other {s p : Section} {places table numbers} (lean : addSlots s places table numbers = .ok p) (other : [6,7,0x14].contains (s.flags % 256) = false) : p = s := by
  unfold addSlots at lean
  simp only [other,Bool.not_false,ite_true] at lean
  cases lean; rfl

/-- **Bald's records and contents of a section of pointers are those of the Lean linker,** if each slot is found alike. -/
theorem slots_same {p : Section} {places table numbers} {rs : List Reloc.Record} {found : List Found}
    (kind : [6,7,0x14].contains (s.flags % 256) = true) (lean : addSlots s places table numbers = .ok p) (before : joined arch resolve none (rs.map raw) = .ok s.fixups.toList)
    (count : found.length = s.size/8) (each : ∀ (i : Nat) x t, found[i]? = some x →
      slotTarget s places table numbers (decide (∃ r ∈ rs, r.offset = 8*i)) i = .ok t → Finds s resolve (decide (∃ r ∈ rs, r.offset = 8*i)) i x t) :
    s.size % 8 = 0 ∧ joined arch resolve none ((rs.filter (fun r => !(replacedOf found).contains r.offset) ++ recordsOf found).map raw) = .ok p.fixups.toList ∧
    p.data = (replacedOf found).foldl clearSlot s.data ∧ p = { s with data := p.data, fixups := p.fixups } := by
  unfold addSlots at lean
  have kind' : (![6,7,0x14].contains (s.flags % 256)) = false := by simp only [kind,Bool.not_true]
  simp only [kind',Bool.false_eq_true,ite_false] at lean
  obtain ⟨_,whole,lean⟩ := bind_ok.mp lean
  have whole : s.size % 8 = 0 := by simpa using require_ok.mp whole
  obtain ⟨ts,all,lean⟩ := bind_ok.mp lean
  cases lean
  -- The places that have a relocation.
  have own : ∀ a, (Std.HashSet.ofList (s.fixups.toList.map (·.offset))).contains a = decide (∃ r ∈ rs, r.offset = a) := by
    intro a
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Std.HashSet.contains_ofList,List.contains_iff_mem,List.mem_map]
    have := joined_places before a
    refine this.trans ⟨?_,fun ⟨r,hr,e⟩ => .inr ⟨raw r,List.mem_map_of_mem hr,e⟩⟩
    rintro (⟨p,hp,_⟩ | ⟨q,hq,e⟩)
    · cases hp
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
      exact ⟨r,hr,e⟩
  obtain ⟨long,at_⟩ := array_mapM_ok all
  have m : Matched (fun i => Finds s resolve (decide (∃ r ∈ rs, r.offset = 8*i)) i) 0 found ts.toList := by
    refine matched 0 (by rw [count,long]; simp) fun k x y hx hy => ?_
    have inside : k < s.size/8 := by rw [← count]; exact (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨y',there,run⟩ := at_ k k (by simp [inside])
    have : y' = y := by rw [← Array.getElem?_toList] at there; exact Option.some.inj (there.symm.trans hy)
    subst this
    obtain ⟨t,find,h⟩ := bind_ok.mp run
    cases h
    rw [own] at find
    rw [Nat.zero_add]
    exact ⟨rfl,each k x t hx find⟩
  have fixed := joined_dropped (fun a => (replacedOf found).contains a) before
  have added := matched_records (arch := arch) (covered := fun i => decide (∃ r ∈ rs, r.offset = 8*i)) m
  have both := joined_append added (by simpa using fixed)
  refine ⟨whole,?_,?_,rfl⟩
  · rw [List.map_append]
    have e : (rs.filter (fun r => !(replacedOf found).contains r.offset)).map raw = (rs.map raw).filter fun r => !(replacedOf found).contains r.address := by
      rw [List.filter_map]; rfl
    rw [e]
    refine both.trans (congrArg Except.ok ?_)
    simp only [Array.toList_append,Array.toList_filter,Array.toList_filterMap]
    refine (congrArg (· ++ adds ts.toList) (List.filter_congr fun f hf => ?_)).trans rfl
    have there := (joined_places before f.offset).mp ⟨f,hf,rfl⟩
    have there : ∃ r ∈ rs, r.offset = f.offset := by
      rcases there with ⟨p,hp,_⟩ | ⟨q,hq,e⟩
      · cases hp
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
        exact ⟨r,hr,e⟩
    have := matched_places m f.offset fun i e => decide_eq_true (e ▸ there)
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true',Std.HashSet.contains_ofList,← Bool.not_eq_true,List.contains_iff_mem]
    exact not_congr (decide_eq_true_iff.trans (this.symm.trans (by rfl)))
  · rw [← matched_data m s.data fun _ h => h]
    simp only [← Array.foldl_toList,Array.toList_filterMap]
    rfl

end MachoLink.Bald
