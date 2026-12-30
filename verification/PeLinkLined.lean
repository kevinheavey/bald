import PeLinkPlaced

/-! The order in tables such as `.CRT`, from the order in which Bald places sections. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open Std (HashMap)

/-- What a loop keeps true. -/
private theorem kept_true {α β : Type} (P : β → Prop) (f : α → β → Id (ForInStep β)) :
    ∀ (l : List α) (b : β), P b → (∀ a ∈ l, ∀ b, P b → P (f a b).run.value) → P (forIn l b f : Id β).run
  | [], b, h, _ => h
  | a::l, b, h, step => by
    have now := step a (by simp) b h
    rw [List.forIn_cons]
    change P (match (f a b).run with | .done c => pure c | .yield c => forIn l c f : Id β).run
    cases e : (f a b).run with
    | done c => rw [e] at now; exact now
    | yield c => rw [e] at now; exact kept_true P f l c now fun a mem => step a (by simp [mem])

/-- The table that has `s` if it is there, and which kind it is. -/
def Link.seat (l : Link) (s : Section) : Option (String × Nat) :=
  let name := tableName l.options.job s.name
  if !l.options.bfd && (s.discardable || s.flags &&& 0x20000000 != 0) then none else some (name,l.kind name s)

/-- What is in a table: a section of that name that the image has or needs. -/
structure Link.Belongs (l : Link) (kept : Thing → Bool) (name : String) (m : Member) : Prop where
  file : ∃ o, l.object? m.file = some o ∧ o.sections[m.number]? = some m.section_
  seat : l.seat m.section_ = some (name,l.kind name m.section_)
  there : m.needed = true ∨ kept (.part m.file m.number) = true

/-- What a table has stays true if it gets one more that belongs there. -/
private theorem added {l : Link} {kept : Thing → Bool} {out : HashMap String (List Member)} {name : String} {m : Member}
    (h : ∀ (k : String) (v : List Member), out[k]? = some v → ∀ m ∈ v, l.Belongs kept k m) (one : l.Belongs kept name m) :
    ∀ (k : String) (v : List Member), (out.insert name (m :: out.getD name []))[k]? = some v → ∀ m ∈ v, l.Belongs kept k m := by
  intro k v hv p hp
  rw [HashMap.getElem?_insert] at hv
  split at hv
  · rename_i same
    obtain rfl := eq_of_beq same
    cases hv
    rcases List.mem_cons.mp hp with rfl | hp
    · exact one
    · rw [HashMap.getD_eq_getD_getElem?] at hp
      cases old : out[name]? with
      | none => rw [old] at hp; cases hp
      | some w => rw [old] at hp; exact h name w old p hp
  · exact h k v hv p hp

theorem Link.belongs {l : Link} {kept : Thing → Bool} : ∀ t ∈ (l.tablesOf kept).toList, ∀ m ∈ t.2, l.Belongs kept t.1 m := by
  suffices h : ∀ (k : String) (v : List Member), (l.tablesOf kept)[k]? = some v → ∀ m ∈ v, l.Belongs kept k m from
    fun t ht => h t.1 t.2 (HashMap.mem_toList_iff_getElem?_eq_some.mp ht)
  let P : HashMap String (List Member) → Prop := fun out => ∀ (k : String) (v : List Member), out[k]? = some v → ∀ m ∈ v, l.Belongs kept k m
  change P _
  unfold Link.tablesOf
  simp only [Id.run_bind,Id.run_pure]
  refine kept_true P _ _ _ (fun k v h => by simp at h) fun f _ out hout => ?_
  cases ho : l.object? f with
  | none => simpa [ho] using hout
  | some o =>
    simp only
    split
    · exact hout
    · simp only [Id.run_bind,Id.run_pure]
      refine kept_true P _ _ _ hout fun n _ out hout => ?_
      cases hs : o.sections[n]? with
      | none => simpa [hs] using hout
      | some s =>
        simp only
        split
        · exact hout
        · rename_i no
          have seat : l.seat s = some (tableName l.options.job s.name,l.kind (tableName l.options.job s.name) s) := by
            unfold Link.seat
            refine ite_eq_right fun h => no ?_
            simp [h]
          split <;>
          · split
            · exact hout
            · rename_i stays
              refine added hout ⟨⟨o,ho,hs⟩,seat,?_⟩
              simp only [Bool.and_eq_true,Bool.not_eq_true',not_and,Bool.not_eq_false] at stays
              by_cases stay : kept (.part f n) = true
              · exact .inr stay
              · refine .inl (Bool.of_not_eq_false fun need => stay (stays need))

/-- **The parts in the image, in the order in which Bald places them.** `rows` has their addresses. -/
structure Rows (x : Selected) (l : Link) (y : Laid) (kept : Thing → Bool) (rows : List (Member × Nat)) : Prop where
  known : ∀ p ∈ rows, Stands x l y.assigned (.part p.1.file p.1.number) p.2
  /-- One that has the name of a table is a member of it. No other section is put there. -/
  member : ∀ p ∈ rows, ∀ t ∈ (l.tablesOf kept).toList, l.seat p.1.section_ = some (t.1,l.kind t.1 p.1.section_) → p.1.Among t.2
  all : ∀ f o n s, l.object? f = some o → o.sections[n]? = some s → kept (.part f n) = true → ∃ p ∈ rows, p.1.file = f ∧ p.1.number = n ∧ p.1.section_ = s
  /-- By name, and those of one name by file. -/
  sorted : rows.Pairwise fun p q => ∀ name kind, l.seat p.1.section_ = some (name,kind) → l.seat q.1.section_ = some (name,kind) → l.before name p.1 q.1 = true
  /-- Nothing else is between the sections of one kind in a table. -/
  together : ∀ (i j k : Nat) (p q r : Member × Nat) seat, i < j → j < k → rows[i]? = some p → rows[j]? = some q → rows[k]? = some r →
    l.seat p.1.section_ = some seat → l.seat r.1.section_ = some seat → l.seat q.1.section_ = some seat
  /-- One is right behind the other. -/
  near : ∀ (i : Nat) (p q : Member × Nat) name kind, rows[i]? = some p → rows[i+1]? = some q → l.seat p.1.section_ = some (name,kind) → l.seat q.1.section_ = some (name,kind) →
    q.2 = up (l.align q.1.section_) (p.2+p.1.section_.size) ∨ l.spaced name = true ∧ p.2+p.1.section_.size ≤ q.2

private theorem near_of {l : Link} {space : Bool} : ∀ (rest : List (Member × Nat)) (p : Member × Nat),
    (∀ (i : Nat) (p' q : Member × Nat), (p::rest)[i]? = some p' → (p::rest)[i+1]? = some q → q.2 = up (l.align q.1.section_) (p'.2+p'.1.section_.size) ∨ space = true ∧ p'.2+p'.1.section_.size ≤ q.2) →
    l.Near space (p.2+p.1.section_.size) rest
  | [], _, _ => trivial
  | (m,b)::rest, p, h => ⟨h 0 p (m,b) rfl rfl,near_of rest (m,b) fun i p' q hp hq => h (i+1) p' q hp hq⟩

/-- What a test keeps of a list is one piece if nothing else is in between. -/
private theorem piece {α : Type} (P : α → Bool) : ∀ (l : List α), (∀ (i j k : Nat) (a b c : α), i < j → j < k → l[i]? = some a → l[j]? = some b → l[k]? = some c → P a = true → P c = true → P b = true) →
    ∀ (i : Nat) (a b : α), (l.filter P)[i]? = some a → (l.filter P)[i+1]? = some b → ∃ j, l[j]? = some a ∧ l[j+1]? = some b
  | [], _, i, a, b, h, _ => by simp at h
  | x::l, whole, i, a, b, ha, hb => by
    have rest := piece P l fun i j k a b c ij jk hi hj hk => whole (i+1) (j+1) (k+1) a b c (by omega) (by omega) hi hj hk
    cases px : P x with
    | false =>
      rw [List.filter_cons_of_neg (by simp [px])] at ha hb
      obtain ⟨j,h,h'⟩ := rest i a b ha hb
      exact ⟨j+1,h,h'⟩
    | true =>
      rw [List.filter_cons_of_pos px] at ha hb
      cases i with
      | succ i =>
        obtain ⟨j,h,h'⟩ := rest i a b ha hb
        exact ⟨j+1,h,h'⟩
      | zero =>
        cases ha
        -- The next that passes is the very next one.
        have hb : (l.filter P)[0]? = some b := hb
        cases l with
        | nil => simp at hb
        | cons z zs =>
          have pz : P z = true := by
            by_cases pz : P z = true
            · exact pz
            · have mem := List.mem_of_getElem? hb
              obtain ⟨inside,pb⟩ := List.mem_filter.mp mem
              obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp inside
              cases k with
              | zero => cases hk; exact absurd pb pz
              | succ k => exact whole 0 1 (k+2) x z b (by omega) (by omega) rfl rfl hk px pb
          rw [List.filter_cons_of_pos pz] at hb
          cases hb
          exact ⟨0,rfl,rfl⟩

/-- **The order in tables.** `all` is what liveness owes: of the lists that the C runtime walks, all members stay or none. -/
theorem Rows.lined {x : Selected} {l : Link} {y : Laid} {kept : Thing → Bool} {rows : List (Member × Nat)} (h : Rows x l y kept rows)
    (all : ∀ t ∈ (l.tablesOf kept).toList, (∃ m ∈ t.2, kept (.part m.file m.number) = true) → ∀ m ∈ t.2, kept (.part m.file m.number) = true) : Lined x l y kept := by
  intro t ht some_
  let P : Member × Nat → Bool := fun p => l.seat p.1.section_ == some (t.1,l.kind t.1 p.1.section_)
  have is : ∀ {p}, P p = true → l.seat p.1.section_ = some (t.1,l.kind t.1 p.1.section_) := fun h => eq_of_beq h
  refine ⟨rows.filter P,fun p hp => ⟨h.member p (List.mem_filter.mp hp).1 t ht (is (List.mem_filter.mp hp).2),h.known p (List.mem_filter.mp hp).1⟩,?_,?_,?_⟩
  · intro m hm
    obtain ⟨⟨o,ho,hs⟩,seat,_⟩ := l.belongs t ht m hm
    obtain ⟨p,hp,ef,en,es⟩ := h.all m.file o m.number m.section_ ho hs (all t ht some_ m hm)
    exact ⟨p,List.mem_filter.mpr ⟨hp,by simp [P,es,seat]⟩,ef,en⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (h.sorted.filter P)
    intro p q hp hq before same
    exact before t.1 _ (is (List.mem_filter.mp hp).2) (same ▸ is (List.mem_filter.mp hq).2)
  · intro kind
    rw [List.filter_filter]
    let Q : Member × Nat → Bool := fun p => l.kind t.1 p.1.section_ == kind && P p
    have at_ : ∀ {p}, Q p = true ↔ l.seat p.1.section_ = some (t.1,kind) := by
      intro p
      simp only [Q,P,Bool.and_eq_true,beq_iff_eq]
      refine ⟨fun h => h.1 ▸ h.2,fun h => ?_⟩
      have : l.kind t.1 p.1.section_ = kind := by
        unfold Link.seat at h
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj h)
          rw [← a]; exact b
      exact ⟨this,this ▸ h⟩
    have close : ∀ (i : Nat) (p q : Member × Nat), (rows.filter Q)[i]? = some p → (rows.filter Q)[i+1]? = some q →
        q.2 = up (l.align q.1.section_) (p.2+p.1.section_.size) ∨ l.spaced t.1 = true ∧ p.2+p.1.section_.size ≤ q.2 := by
      intro i p q hp hq
      have pp := at_.mp (List.mem_filter.mp (List.mem_of_getElem? hp)).2
      have pq := at_.mp (List.mem_filter.mp (List.mem_of_getElem? hq)).2
      obtain ⟨j,hj,hj'⟩ := piece Q rows (fun i j k a b c ij jk ha hb hc pa pc =>
        at_.mpr (h.together i j k a b c _ ij jk ha hb hc (at_.mp pa) (at_.mp pc))) i p q hp hq
      exact h.near j p q _ _ hj hj' pp pq
    change l.Close t.1 (rows.filter Q)
    cases e : rows.filter Q with
    | nil => trivial
    | cons p rest =>
      rw [e] at close
      exact near_of rest p close

end PeLink.Meaning
