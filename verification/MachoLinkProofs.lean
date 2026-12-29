import MachoLinkAudit
import MachoLinkImageProofs
import MachoLinkRelocProofs

/-! What follows from a successful link. The audit reads the finished
bytes, so nothing here assumes that the writer is right. -/
namespace MachoLink
open CoreLink

/-! ### Lists -/

theorem mapM_into {f : α → Result β} : ∀ {l : List α} {m : List β}, l.mapM f = .ok m → ∀ a ∈ l, ∃ b ∈ m, f a = .ok b
  | [], _, _ => by simp
  | a::l, m, h => by
    simp only [List.mapM_cons,bind_ok] at h
    obtain ⟨b,hb,m,hm,h⟩ := h
    cases h
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨b,List.mem_cons_self,hb⟩
    · obtain ⟨d,hd,e⟩ := mapM_into hm c hc
      exact ⟨d,List.mem_cons_of_mem _ hd,e⟩

/-- A symmetric relation between different places of a list holds between
different members. -/
theorem pairwise_mem {R : α → α → Prop} (symm : ∀ a b, R a b → R b a) {l : List α} (h : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b := by
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
    intro a ha b hb
    rcases List.mem_cons.mp ha with ea | ha <;> rcases List.mem_cons.mp hb with eb | hb
    · exact .inl (ea.trans eb.symm)
    · exact .inr (ea ▸ head b hb)
    · exact .inr (symm _ _ (eb ▸ head a ha))
    · exact ih tail a ha b hb

/-- Spans without a common place. -/
def Off (s t : Nat × Nat) : Prop := s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1

/-! ### Numbers in the file and in memory -/

theorem mapped_position {b : ByteArray} {v : View} (h : Facts b v) {a n p : Nat} (at_ : v.position a n = some p) {k : Nat}
    (lt : k < n) : v.mapped b (a+k) = b.get! (p+k) := by
  unfold View.position at at_
  obtain ⟨s,hs,found⟩ := List.exists_of_findSome?_eq_some at_
  unfold Region.position at found
  split at found
  case isFalse => simp at found
  case isTrue w =>
    cases found
    unfold View.mapped
    rw [position_exact h hs (by omega)]
    unfold Region.position
    rw [ite_eq_left (by omega)]
    simp only
    congr 1
    omega

theorem number_memory (b : ByteArray) : ∀ (n p a : Nat) (m : Memory), p+n ≤ b.size → (∀ k < n, m (a+k) = b.get! (p+k)) →
    Relr.Elf.number b p n = m.read a n
  | 0, _, _, _, _, _ => rfl
  | n+1, p, a, m, fits, h => by
    rw [Tables.number_succ,Memory.read,number_memory b n (p+1) (a+1) m (by omega)
      (fun k hk => by have := h (k+1) (by omega); rwa [show a+1+k = a+(k+1) by omega,show p+1+k = p+(k+1) by omega])]
    have := h 0 (by omega)
    simp only [Nat.add_zero] at this
    rw [this,Relr.Elf.bytes,dite_eq_left (by omega)]
    simp only [ByteArray.get!,ByteArray.get,getElem!_pos b.data p (by simpa using (by omega : p < b.size))]

namespace Output
variable {x : Output} {b : ByteArray} {v : View} {c : Runtime.Contents} {es : List Effect} {rows : List Rule × Nat}

/-- **The linker delivers only sound images.** -/
theorem link_sound (ok : x.link = .ok b) : x.Sound b := by
  unfold link at ok
  obtain ⟨out,_,ok⟩ := bind_ok.mp ok
  obtain ⟨sound,_,ok⟩ := bind_ok.mp ok
  cases ok
  exact sound.down

/-! ### Effects -/

theorem ask_places {a : Nat} {r : Referent} {n : Int} {ps : List Pointer} (ok : x.ask a r n = .ok ps) :
    ∃ p, (ps = [p] ∨ ∃ q, ps = [p,q] ∧ q.address = a ∧ q.stage = .shared) ∧ p.address = a ∧ p.stage = .start := by
  unfold ask at ok
  dsimp only at ok
  split at ok
  · split at ok
    · cases ok; exact ⟨_,.inl rfl,rfl,rfl⟩
    · split at ok <;> cases ok
      · exact ⟨_,.inl rfl,rfl,rfl⟩
      · exact ⟨_,.inr ⟨_,rfl,rfl,rfl⟩,rfl,rfl⟩
  · split at ok
    · split at ok
      · cases ok
        split
        · exact ⟨_,.inl rfl,rfl,rfl⟩
        · exact ⟨_,.inr ⟨_,rfl,rfl,rfl⟩,rfl,rfl⟩
      · cases ok; exact ⟨_,.inl rfl,rfl,rfl⟩
    · cases ok

/-- At most one pointer at the start, and one that a later stage puts in its place. -/
def Effect.Shaped (e : Effect) : Prop :=
  e.pointers = [] ∨ ∃ p, (e.pointers = [p] ∨ ∃ q, e.pointers = [p,q] ∧ q.address = p.address ∧ q.stage = .shared) ∧ p.stage = .start

theorem ask_shaped {a : Nat} {r : Referent} {n : Int} {e : Effect} (ok : x.ask a r n = .ok e.pointers) : e.Shaped := by
  obtain ⟨p,shape,rfl,start⟩ := ask_places ok
  exact .inr ⟨p,shape,start⟩

theorem label_ok {path : String} {r : Result α} {a : α} (h : label path r = .ok a) : r = .ok a := by
  cases r with
  | error => simp [label,Except.mapError] at h
  | ok => simpa [label,Except.mapError] using h

theorem field_shaped {f : Field} {e : Effect} (ok : f.effect x = .ok e) : e.Shaped := by
  obtain ⟨out,_,ok⟩ := bind_ok.mp (label_ok ok)
  split at ok
  · cases ok; exact .inl rfl
  · split at ok
    · cases ok
      exact .inr ⟨_,.inl rfl,rfl⟩
    · obtain ⟨ps,asked,ok⟩ := bind_ok.mp ok
      cases ok
      exact ask_shaped asked

theorem fill_shaped {p : Nat × Referent} {e : Effect} (ok : x.fill p = .ok e) : e.Shaped := by
  unfold fill at ok
  split at ok
  · cases ok; exact .inl rfl
  · obtain ⟨ps,asked,ok⟩ := bind_ok.mp ok
    cases ok
    exact ask_shaped asked

theorem effects_split (ok : x.effects = .ok es) :
    ∃ fs cs, x.fields.mapM (Field.effect x) = .ok fs ∧ x.cells.mapM x.fill = .ok cs ∧ es = fs ++ cs := by
  obtain ⟨fs,hf,ok⟩ := bind_ok.mp ok
  obtain ⟨cs,hc,ok⟩ := bind_ok.mp ok
  cases ok
  exact ⟨fs,cs,hf,hc,rfl⟩

theorem field_effect (ok : x.effects = .ok es) {f : Field} (mem : f ∈ x.fields) : ∃ e ∈ es, f.effect x = .ok e := by
  obtain ⟨fs,cs,hf,_,rfl⟩ := effects_split ok
  obtain ⟨e,he,h⟩ := mapM_into hf f mem
  exact ⟨e,List.mem_append_left _ he,h⟩

theorem cell_effect (ok : x.effects = .ok es) {p : Nat × Referent} (mem : p ∈ x.cells) : ∃ e ∈ es, x.fill p = .ok e := by
  obtain ⟨fs,cs,_,hc,rfl⟩ := effects_split ok
  obtain ⟨e,he,h⟩ := mapM_into hc p mem
  exact ⟨e,List.mem_append_right _ he,h⟩

theorem shaped (ok : x.effects = .ok es) : ∀ e ∈ es, e.Shaped := by
  obtain ⟨fs,cs,hf,hc,rfl⟩ := effects_split ok
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨_,_,h⟩ := Tables.mapM_from hf e he; exact field_shaped h
  · obtain ⟨_,_,h⟩ := Tables.mapM_from hc e he; exact fill_shaped h

/-- One field is either a number or a pointer. -/
theorem effect_alone (ok : x.effects = .ok es) : ∀ e ∈ es, e.pointers = [] ∨ e.stored = [] := by
  obtain ⟨fs,cs,hf,hc,rfl⟩ := effects_split ok
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨_,_,h⟩ := Tables.mapM_from hf e he
    obtain ⟨out,_,h⟩ := bind_ok.mp (label_ok h)
    split at h
    · cases h; exact .inl rfl
    · split at h
      · cases h; exact .inr rfl
      · obtain ⟨_,_,h⟩ := bind_ok.mp h; cases h; exact .inr rfl
  · obtain ⟨_,_,h⟩ := Tables.mapM_from hc e he
    unfold fill at h
    split at h
    · cases h; exact .inl rfl
    · obtain ⟨_,_,h⟩ := bind_ok.mp h; cases h; exact .inr rfl

theorem Effect.Shaped.span {e : Effect} (h : e.Shaped) {p : Pointer} (hp : p ∈ e.pointers) : (p.address,8) ∈ e.spans := by
  rcases h with none | ⟨q,shape,_⟩
  · simp [none] at hp
  · rcases shape with one | ⟨r,two,same,_⟩
    · simp only [one,List.mem_singleton] at hp; simp [Effect.spans,one,hp]
    · simp only [two,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl | rfl <;> simp [Effect.spans,two,same]

section
variable (H : x.Facts b v c es rows) (ok : x.effects = .ok es)
include H

/-- What two effects fill in has no byte in common. -/
theorem effects_off : (∀ e ∈ es, e.spans.Pairwise Off) ∧ ∀ e ∈ es, ∀ f ∈ es, e = f ∨ ∀ s ∈ e.spans, ∀ t ∈ f.spans, Off s t := by
  have sorted := (Layout.separate_apart H.separate).2.imp (S := Off) fun h => .inl h
  have all : (es.flatMap Effect.spans).Pairwise Off :=
    (List.Perm.pairwise_iff (fun h => Or.symm h) (List.mergeSort_perm _ _)).mp sorted
  obtain ⟨each,between⟩ := List.pairwise_flatMap.mp all
  exact ⟨each,pairwise_mem (fun _ _ h s hs t ht => Or.symm (h t ht s hs)) between⟩

theorem pointer_effect {p : Pointer} : p ∈ v.pointers.toList ↔ ∃ e ∈ es, p ∈ e.pointers := by
  rw [← (List.mergeSort_perm v.pointers.toList _).mem_iff,← List.mem_flatMap,← (List.mergeSort_perm (es.flatMap _) _).mem_iff]
  exact iff_of_eq (congrArg (p ∈ ·) H.pointers)

include ok

/-- Only one effect puts pointers at a place. -/
theorem pointer_owner {e : Effect} (he : e ∈ es) {p q : Pointer} (hp : p ∈ e.pointers) (hq : q ∈ v.pointers.toList)
    (same : q.address = p.address) : q ∈ e.pointers := by
  obtain ⟨f,hf,mem⟩ := (pointer_effect H).mp hq
  rcases (effects_off H).2 e he f hf with rfl | off
  · exact mem
  · have := off _ ((shaped ok e he).span hp) _ ((shaped ok f hf).span mem)
    unfold Off at this
    omega

/-- A number that the linker computes is in memory, and dyld leaves it alone. -/
theorem stored_exact (h : MachoLink.Facts b v) (l : Loader) {e : Effect} (he : e ∈ es) {s : Nat × Nat × Nat} (hs : s ∈ e.stored) :
    (l.memory b v []).read s.1 s.2.1 = s.2.2 := by
  have there := H.stored e he s hs
  unfold View.number at there
  obtain ⟨p,at_,eq⟩ := Option.map_eq_some_iff.mp there
  rw [← eq]
  by_cases zero : s.2.1 = 0
  · rw [zero]; rfl
  symm
  apply number_memory
  · obtain ⟨t,ht,found⟩ := List.exists_of_findSome?_eq_some at_
    have := (h.fits t ht).2.1
    unfold Region.position at found
    split at found
    · cases found; omega
    · cases found
  · intro k lt
    rw [← mapped_position h at_ lt]
    apply byte_exact l (by simp [MachoLink.Calls])
    intro q hq
    obtain ⟨f,hf,mem⟩ := (pointer_effect H).mp hq
    have inside : (s.1,s.2.1) ∈ e.spans := List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
    have span := (shaped ok f hf).span mem
    have off : Off (s.1,s.2.1) (q.address,8) := by
      rcases (effects_off H).2 e he f hf with rfl | off
      · rcases effect_alone ok e he with none | none
        · simp [none] at mem
        · simp [none] at hs
      · exact off _ inside _ span
    unfold Off at off
    simp only at off
    omega

end

/-! ### What a running program sees -/

/-- The definition here, or what all images share. -/
def common (x : Output) (l : Loader) (r : Referent) (own : Nat) : Option Nat :=
  match r, x.shared r with
  | .global name, true => if x.plan.chained then l.find .weak name else (l.find .weak name).or (some own)
  | _, _ => some own

/-- The run-time address that every use of a symbol gets, if it has one.
dyld may replace a shared definition by that of another image. -/
def target (x : Output) (l : Loader) (r : Referent) : Option Nat :=
  match r, x.job.resolved.home r with
  | .global name, .outside p =>
    let own := l.find (x.plan.origin p) name
    if !p.weak then own else if x.plan.chained then l.find .weak name else (l.find .weak name).or own
  | _, _ => match (x.resolve r).map Reloc.Resolved.home with
    | some (.image a) => x.common l r (a+l.slide).toNat
    | _ => none

/-- An address plus an addend, as 64 bits. -/
def plus (a : Nat) (n : Int) : Nat := ((a+n)%2^64).toNat

theorem plus_small (a : Nat) (n : Int) : plus a n%2^64 = plus a n := by unfold plus; omega

theorem plus_exact (a : Nat) (n : Int) : (plus a n : Int) = (a+n)%2^64 := by unfold plus; omega

/-- What a pointer to a symbol holds. A missing one is null. -/
def held (x : Output) (l : Loader) (r : Referent) (n : Int) : Nat := ((x.target l r).map (plus · n)).getD 0

theorem held_small (l : Loader) (r : Referent) (n : Int) : x.held l r n%2^64 = x.held l r n := by
  unfold held
  cases x.target l r with
  | none => rfl
  | some t => exact plus_small t n

private theorem bind_value (l : Loader) (a : Nat) (o : Origin) (name : String) (n : Int) (w : Bool) :
    l.value { address := a, word := .bind o name n w } = some (((l.find o name).map (plus · n)).getD 0) := by
  simp only [Loader.value]
  cases l.find o name <;> rfl

private theorem shared_value (l : Loader) (a : Nat) (o : Origin) (name : String) (n : Int) (w : Bool) :
    l.value { address := a, word := .bind o name n w, stage := .shared } = (l.find o name).map (plus · n) := by
  simp only [Loader.value]
  cases l.find o name <;> rfl

private theorem to_value (l : Loader) (a : Nat) (t : Int) :
    ∃ m, l.value (.to a t none) = some m ∧ m%2^64 = ((t+l.slide)%2^64).toNat := by
  refine ⟨_,rfl,?_⟩
  change ((t%2^64).toNat%2^56+l.slide+2^56*((t%2^64).toNat/2^56))%2^64 = _
  omega

private theorem rebase_value (l : Loader) (a : Nat) (t n : Int) :
    ∃ m, l.value (.to a (t+n) none) = some m ∧ (0 ≤ t+l.slide → m%2^64 = plus (t+l.slide).toNat n) := by
  obtain ⟨m,value,eq⟩ := to_value l a (t+n)
  refine ⟨m,value,fun _ => ?_⟩
  simp only [plus]
  omega

/-- Addresses in the image are natural numbers. -/
theorem resolve_natural (r : Referent) (t : Int) (home : (x.resolve r).map Reloc.Resolved.home = some (.image t)) : 0 ≤ t := by
  unfold resolve at home
  dsimp only at home
  split at home
  · cases home
  · cases home
  · cases home
  · cases home; omega
  · obtain ⟨d,eq,home⟩ := Option.map_eq_some_iff.mp home
    obtain ⟨p,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨q,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq; cases home; omega

/-- So are those of stubs. -/
theorem resolve_stub {r : Referent} {d : Reloc.Resolved} (h : x.resolve r = some d) : d.stub = (x.stub r).map Int.ofNat := by
  unfold resolve at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · obtain ⟨p,_,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,_,eq⟩ := Option.bind_eq_some_iff.mp eq
    cases eq; rfl

/-- The thunk of a call jumps to where the call has to arrive. -/
theorem detour_jumps (H : x.Facts b v c es rows) {f : Field} {r : Referent} {t a : Nat} (around : f.detour x r = some t)
    (goes : x.landing r = some a) :
    ∃ at_, v.position t Layout.thunkSize = some at_ ∧ Thunks.target b t at_ = some a := by
  unfold Field.detour at around
  split at around
  · cases around
  split at around
  next all _ known _ =>
    split at around
    · cases around
    have mem : (r,t) ∈ x.thunks := List.mem_flatMap.mpr
      ⟨(r,all),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr known,List.mem_map.mpr ⟨t,List.mem_of_find?_eq_some around,rfl⟩⟩
    obtain ⟨_,a',ha,at_,hp,jumps⟩ := H.thunks _ mem
    simp only [goes,Option.mem_def,Option.some.injEq] at ha
    exact ⟨at_,hp,ha ▸ jumps⟩
  next => cases around

theorem target_image (l : Loader) {r : Referent} {t : Int}
    (other : ∀ name p, r = .global name → x.job.resolved.home r = .outside p → False)
    (home : (x.resolve r).map Reloc.Resolved.home = some (.image t)) :
    x.target l r = x.common l r (t+l.slide).toNat := by
  unfold target
  split
  next name p out => exact (other name p rfl out).elim
  next => simp only [home]

/-- What the pointers for a symbol make dyld store. -/
theorem ask_value (l : Loader) {a : Nat} {r : Referent} {n : Int} {ps : List Pointer} (asked : x.ask a r n = .ok ps)
    (natural : ∀ t, (x.resolve r).map Reloc.Resolved.home = some (.image t) → 0 ≤ t) :
    ∃ p, p.address = a ∧ p.stage = .start ∧
      ((ps = [p] ∧ ∃ m, l.value p = some m ∧ m%2^64 = x.held l r n) ∨
        ∃ q, ps = [p,q] ∧ q.address = p.address ∧ q.stage = .shared ∧
          ∃ m, (l.value q).or (l.value p) = some m ∧ m%2^64 = x.held l r n) := by
  unfold ask at asked
  dsimp only at asked
  split at asked
  next name p home =>
    split at asked
    next plain =>
      cases asked
      refine ⟨_,rfl,rfl,.inl ⟨rfl,_,bind_value ..,?_⟩⟩
      rw [← held_small]; simp only [held,target,home,plain,ite_true]
    next weak =>
      split at asked
      next chained =>
        cases asked
        refine ⟨_,rfl,rfl,.inl ⟨rfl,_,bind_value ..,?_⟩⟩
        rw [← held_small]; simp only [held,target,home,weak,chained,ite_true,ite_false,Bool.false_eq_true]
      next old =>
        cases asked
        refine ⟨_,rfl,rfl,.inr ⟨_,rfl,rfl,rfl,x.held l (.global name) n,?_,held_small ..⟩⟩
        rw [shared_value,bind_value]
        simp only [held,target,home,weak,old,ite_false,Bool.false_eq_true]
        cases l.find .weak name <;> rfl
  next r _ _ other =>
    split at asked
    next t home =>
      obtain ⟨m,value,fits⟩ := rebase_value l a t n
      have fits := fits (by have := natural t home; omega)
      have goal := target_image l other home
      split at asked
      next _ name shared =>
        cases asked
        split
        next chained =>
          refine ⟨_,rfl,rfl,.inl ⟨rfl,_,bind_value ..,?_⟩⟩
          rw [← held_small]; simp only [held,goal,common,shared,chained,ite_true]
        next old =>
          refine ⟨_,rfl,rfl,.inr ⟨_,rfl,rfl,rfl,((l.find .weak name).map (plus · n)).getD m,
            by rw [shared_value,value]; cases l.find .weak name <;> rfl,?_⟩⟩
          simp only [held,goal,common,shared,old,ite_false,Bool.false_eq_true]
          cases l.find .weak name with
          | none => exact fits
          | some => exact plus_small ..
      next =>
        cases asked
        refine ⟨_,rfl,rfl,.inl ⟨rfl,m,value,?_⟩⟩
        rw [fits,held,goal]
        unfold common
        split
        next =>
          rename x.shared _ = true => shared
          rename ∀ name, _ → x.shared _ = true → False => no
          exact (no _ rfl shared).elim
        next => rfl
    next => cases asked

section
variable (H : x.Facts b v c es rows) (ok : x.effects = .ok es) (h : MachoLink.Facts b v) (l : Loader)
include H ok h

private theorem one_exact {e : Effect} (he : e ∈ es) {p : Pointer} (one : e.pointers = [p]) (start : p.stage = .start)
    {n : Nat} (value : l.value p = some n) : (l.memory b v []).read p.address 8 = n%2^64 := by
  have hp : p ∈ e.pointers := by simp [one]
  apply pointer_exact h l (by simp [MachoLink.Calls]) ((pointer_effect H).mpr ⟨e,he,hp⟩) value (by simp [start,Stage.rank])
  intro q hq same lt
  have := pointer_owner H ok he hp hq same
  simp only [one,List.mem_singleton] at this
  subst this
  omega

private theorem two_exact {e : Effect} (he : e ∈ es) {p q : Pointer} (two : e.pointers = [p,q]) (start : p.stage = .start)
    (later : q.stage = .shared) (same : q.address = p.address) {n : Nat} (value : (l.value q).or (l.value p) = some n) :
    (l.memory b v []).read p.address 8 = n%2^64 := by
  have hp : p ∈ e.pointers := by simp [two]
  have hq : q ∈ e.pointers := by simp [two]
  cases eq : l.value q with
  | some m =>
    simp only [eq,Option.some_or,Option.some.injEq] at value
    subst value
    rw [← same]
    apply pointer_exact h l (by simp [MachoLink.Calls]) ((pointer_effect H).mpr ⟨e,he,hq⟩) eq (by simp [later,Stage.rank])
    intro r hr sr lt
    have := pointer_owner H ok he hq hr sr
    simp only [two,List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl | rfl
    · simp [start,later,Stage.rank] at lt
    · omega
  | none =>
    simp only [eq,Option.none_or] at value
    apply pointer_exact h l (by simp [MachoLink.Calls]) ((pointer_effect H).mpr ⟨e,he,hp⟩) value (by simp [start,Stage.rank])
    intro r hr sr lt
    have := pointer_owner H ok he hp hr sr
    simp only [two,List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl | rfl
    · omega
    · exact .inl eq

/-- **A pointer to a symbol holds the address that all images agree on**,
plus the addend, wherever dyld puts the image. -/
theorem ask_exact {e : Effect} (he : e ∈ es) {a : Nat} {r : Referent} {n : Int} (asked : x.ask a r n = .ok e.pointers) :
    (l.memory b v []).read a 8 = x.held l r n := by
  obtain ⟨p,rfl,start,shape⟩ := ask_value l asked (resolve_natural r)
  rcases shape with ⟨one,m,value,eq⟩ | ⟨q,two,same,later,m,value,eq⟩
  · rw [one_exact H ok h l he one start value,eq]
  · rw [two_exact H ok h l he two start later same value,eq]

omit H ok h in
/-- A field is as far into the output as into its piece. -/
theorem field_start {f : Field} (mem : f ∈ x.fields) : f.fixup.offset ≤ f.address := by
  unfold fields at mem
  obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp mem
  dsimp only at mem
  split at mem
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp mem
    dsimp only
    omega
  · simp at mem

/-- **Every field with a relocation means what its formula says.** Its value
follows from `Reloc.aim`, and the memory of the running program holds it: as
the instruction's operand or number, or as a pointer that dyld filled in. -/
theorem field_exact (plain : x.job.arch ≠ .arm64e) {f : Field} (mem : f ∈ x.fields) :
    ∃ stored r aim, field (f.source x).data f.fixup.offset f.fixup.kind.width = .ok stored ∧
      Reloc.aim (f.context x) (f.site x) f.fixup stored = .ok (r,aim) ∧
      ((∃ value, aim.states (f.site x) value ∧
          r.form.read ((l.memory b v []).read f.address r.form.width) f.address = some (r.form.expects value)) ∨
        (∃ t direct, r.form = .number 8 ∧ aim = .address t direct ∧ (l.memory b v []).read f.address 8 = ((t+l.slide)%2^64).toNat) ∨
        ∃ i n, r.form = .number 8 ∧ aim = .bound i n ∧ (l.memory b v []).read f.address 8 = x.held l (x.job.resolved.referent f.file i) n) := by
  obtain ⟨e,he,done⟩ := field_effect ok mem
  obtain ⟨out,result,done⟩ := bind_ok.mp (label_ok done)
  obtain ⟨_,stored,r,aim,read,aimed,_,means⟩ := Reloc.apply_means result
  refine ⟨stored,r,aim,read,aimed,?_⟩
  have start : f.address-f.fixup.offset+f.fixup.offset = f.address := by have := field_start mem; omega
  cases out with
  | store patches =>
    cases done
    obtain ⟨value,states,held⟩ := means
    obtain ⟨word,patch,reads⟩ := held.means
    refine .inl ⟨value,states,?_⟩
    have := stored_exact H ok h l he (List.mem_map.mpr ⟨_,patch,rfl⟩)
    dsimp only at this
    rw [start] at this
    rw [this]
    exact reads
  | pointer p =>
    obtain ⟨_,wide,shape⟩ := means
    have unsigned : p.auth = none := Reloc.apply_plain result plain
    rcases shape with ⟨t,direct,rfl,to⟩ | ⟨i,n,rfl,to⟩
    · refine .inr (.inl ⟨t,direct,wide,rfl,?_⟩)
      simp only [to] at done
      cases done
      obtain ⟨m,value,eq⟩ := to_value l f.address t
      rw [← eq]
      exact one_exact H ok h l he rfl rfl (by rw [unsigned]; exact value)
    · refine .inr (.inr ⟨i,n,wide,rfl,?_⟩)
      simp only [to] at done
      obtain ⟨ps,asked,done⟩ := bind_ok.mp done
      cases done
      exact ask_exact H ok h l he asked

/-- **An x86-64 load without a cell puts the symbol's address in the register.**
Its opcode is now that of `leaq`, and its operand leads to the symbol wherever the
image is. `memory` is what a `movq` would load from. -/
theorem load_exact {f : Field} (mem : f ∈ x.fields) (arch : x.job.arch = .x64) {stored : Nat} {r : Reloc.Rule} {t : Int}
    (read : field (f.source x).data f.fixup.offset f.fixup.kind.width = .ok stored)
    (aimed : Reloc.aim (f.context x) (f.site x) f.fixup stored = .ok (r,.address t true)) (form : r.form = .relative 4)
    (memory : Reloc.Memory) :
    Reloc.moveValue memory ((l.memory b v []).read (f.address-2) 1) ((l.memory b v []).read f.address 4) (f.address+l.slide) =
      some (t+l.slide) := by
  obtain ⟨e,he,done⟩ := field_effect ok mem
  obtain ⟨out,result,done⟩ := bind_ok.mp (label_ok done)
  obtain ⟨room,word,rfl,reads⟩ := Reloc.apply_opcode result arch read aimed form
  have start := field_start mem
  cases done
  have opcode := stored_exact H ok h l he List.mem_cons_self
  have operand := stored_exact H ok h l he (List.mem_cons_of_mem _ List.mem_cons_self)
  dsimp only at opcode operand
  rw [show f.address-f.fixup.offset+(f.fixup.offset-2) = f.address-2 by omega] at opcode
  rw [show f.address-f.fixup.offset+f.fixup.offset = f.address by omega] at operand
  rw [opcode,operand]
  simp only [Reloc.Form.read,Field.site,Option.some.injEq] at reads
  simp [Reloc.moveValue,Reloc.Form.read]
  omega

omit H ok h l in
/-- Without an offset, a symbol leads to itself. -/
theorem context_start (file behind i : Nat) : (x.context file behind).apart i 0 = none := by
  have : x.plan.pieces.other x.job.resolved file i 0 = none := by
    simp only [Pieces.other,Option.bind_eq_bind,Option.bind_eq_none_iff]
    intros
    split <;> simp
  simp [context,Pieces.apart,this]

/-- **A call arrives at its symbol**, or at the symbol's stub. The instruction
names that address, or a thunk whose code jumps there. `text` says that the call is
not in a thread-local variable. -/
theorem call_exact (arch : x.job.arch = .arm64) {f : Field} (mem : f ∈ x.fields) (call : f.fixup.kind.code = 2) {i : Nat}
    (text : (f.source x).flags%256 ≠ 0x13) (to : f.fixup.target = .symbol i) (whole : f.fixup.addend = 0)
    {a : Nat}
    (goes : x.landing (x.job.resolved.referent f.file i) = some a) :
    ∃ t : Nat, Reloc.Form.branch.read ((l.memory b v []).read f.address 4) f.address = some (t : Int) ∧
      (t = a ∨ ∃ at_, v.position t Layout.thunkSize = some at_ ∧ Thunks.target b t at_ = some a) := by
  obtain ⟨stored,r,aim,_,aimed,means⟩ := field_exact H ok h l (by simp [arch]) mem
  suffices ∃ t : Nat, r = ⟨.call,.branch,false⟩ ∧ aim = .address t false ∧
      (t = a ∨ ∃ at_, v.position t Layout.thunkSize = some at_ ∧ Thunks.target b t at_ = some a) by
    obtain ⟨t,rfl,rfl,arrives⟩ := this
    refine ⟨t,?_,arrives⟩
    rcases means with ⟨value,states,reads⟩ | ⟨_,_,wide,_⟩ | ⟨_,_,wide,_⟩
    · have here : (f.site x).template = none := by simp [Field.site,text]
      rcases states with no | ⟨_,same⟩ | ⟨_,_,_,within⟩
      · cases no
      · cases same; exact reads
      · simp [Reloc.Site.within,here] at within
    · cases wide
    · cases wide
  have rule : Reloc.rule (f.context x).arch f.fixup.kind = some ⟨.call,.branch,false⟩ := by
    have : (f.context x).arch = .arm64 := arch
    simp [Reloc.rule,this,call]
  unfold Reloc.aim at aimed
  simp only [rule,to,whole,Reloc.implicit,Int.add_zero] at aimed
  split at aimed
  · obtain ⟨no,_⟩ := Reloc.require_then aimed
    simp [call] at no
  generalize refers : x.job.resolved.referent f.file i = s at *
  unfold landing at goes
  split at goes
  next => cases goes
  next d resolved =>
  have named : (f.context x).symbol i = some (match f.detour x s with
      | some a => { d with stub := some (a : Int) }
      | none => d) := by
    simp only [Field.context,refers,resolved,Option.map_some]
    cases f.detour x s <;> rfl
  simp only [named] at aimed
  obtain ⟨_,aimed⟩ := Reloc.require_then aimed
  cases around : f.detour x s with
  | some t =>
    simp only [around,ite_true] at aimed
    cases aimed
    exact ⟨t,rfl,rfl,.inr (detour_jumps H around (by unfold landing; simp only [resolved]; exact goes))⟩
  | none =>
    simp only [around] at aimed named
    cases stub : d.stub with
    | some s' =>
      simp only [stub,ite_true] at aimed
      cases aimed
      simp only [stub] at goes
      cases goes
      refine ⟨_,rfl,?_,.inl rfl⟩
      rw [resolve_stub resolved] at stub
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp stub
      rfl
    | none =>
      simp only [stub] at aimed
      obtain ⟨to,placed,aimed⟩ := bind_ok.mp aimed
      cases aimed
      simp only [stub] at goes
      cases home : d.home with
      | image t =>
        simp only [home,Option.some.injEq] at goes
        subst goes
        simp only [Reloc.Context.place,named,home] at placed
        obtain ⟨_,placed⟩ := Reloc.require_then placed
        cases placed
        have same : (f.context x).offset i t 0 = t := by
          have : (f.context x).apart i 0 = none := context_start _ _ i
          simp [Reloc.Context.offset,this]
        have := resolve_natural (x := x) s t (by simp [resolved,home])
        exact ⟨t.toNat,rfl,by rw [same]; congr 1; omega,.inl rfl⟩
      | constant => simp [home] at goes
      | outside => simp [home] at goes

/-- **Each cell holds the address of its symbol**, or the number that an
absolute symbol stands for. -/
theorem cell_exact {a : Nat} {r : Referent} (mem : (a,r) ∈ x.cells) :
    (l.memory b v []).read a 8 = match (x.resolve r).map Reloc.Resolved.home with
      | some (.constant n) => (n%2^64).toNat
      | _ => x.held l r 0 := by
  obtain ⟨e,he,done⟩ := cell_effect ok mem
  unfold fill at done
  dsimp only at done
  split at done
  next n home =>
    cases done
    simp only [home]
    exact stored_exact H ok h l he (List.mem_singleton.mpr rfl)
  next other =>
    obtain ⟨ps,asked,done⟩ := bind_ok.mp done
    cases done
    rw [ask_exact H ok h l he asked]
    split
    next n home => exact (other n home).elim
    next => rfl

/-- **A call through a stub reaches the symbol.** The stub's code jumps to
the address in a cell, and the cell holds the symbol's. -/
theorem stub_exact {r : Referent} (mem : r ∈ x.plan.stubs.all.toList) :
    ∃ a at_ s, x.stub r = some a ∧ v.position a (Tables.stubSize x.job.arch) = some at_ ∧ stubSlot b x.job.arch a at_ = some (s,none) ∧
      (l.memory b v []).read s 8 = match (x.resolve r).map Reloc.Resolved.home with
        | some (.constant n) => (n%2^64).toNat
        | _ => x.held l r 0 := by
  obtain ⟨a,ha,s,hs,⟨n,_,used⟩,at_,hp,jumps⟩ := H.stubs r mem
  have used : r ∈ x.plan.slots.all.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? used)
  refine ⟨a,at_,s,ha,hp,jumps,cell_exact H ok h l (List.mem_append_left _ (List.mem_filterMap.mpr ⟨r,used,?_⟩))⟩
  simp only [Option.mem_def] at hs
  simp [hs]

end

section
variable (H : x.Facts b v c es rows) (h : MachoLink.Facts b v) (l : Loader)
include H

/-- **Bytes of the inputs arrive in memory unchanged**, except for the fields and the
opcodes that become `leaq`. -/
theorem byte_exact {i a k : Nat} (lt : i < x.plan.pieces.all.size) (placed : (x.layout.places[i]?).join = some a)
    (inside : k < (x.plan.pieces.all[i]!).data.size)
    (between : ∀ s ∈ x.covered x.plan.pieces.all[i]!, k < s.1 ∨ s.1+s.2 ≤ k)
    (out : ∀ p ∈ v.pointers.toList, a+k < p.address ∨ p.address+8 ≤ a+k) (h : MachoLink.Facts b v) :
    l.memory b v [] (a+k) = (x.plan.pieces.all[i]!).data.get! k := by
  rw [MachoLink.byte_exact l (by simp [MachoLink.Calls]) out]
  have copied := H.copied i (List.mem_range.mpr lt) a placed
  dsimp only at copied
  generalize x.plan.pieces.all[i]! = p at *
  rcases copied with none | ⟨size,at_,here,same⟩ | ⟨none,_⟩
  · omega
  · rw [mapped_position h here (by omega)]
    have same := congrArg (·[k]?) same
    simp only [Patch.wipe_outside _ _ _ between] at same
    have fits : at_+p.size ≤ b.size := by
      obtain ⟨t,ht,found⟩ := List.exists_of_findSome?_eq_some here
      have := (h.fits t ht).2.1
      unfold Region.position at found
      split at found
      · cases found; omega
      · cases found
    have bound : k < (b.extract at_ (at_+p.size)).data.size := by
      have : (b.extract at_ (at_+p.size)).size = p.size := by rw [ByteArray.size_extract]; omega
      exact Nat.lt_of_lt_of_eq (size ▸ inside) this.symm
    have inside' : k < p.data.data.size := inside
    rw [Array.getElem?_eq_getElem bound,Array.getElem?_eq_getElem inside'] at same
    have same := Option.some.inj same
    simp only [ByteArray.data_extract,Array.getElem_extract] at same
    simp only [ByteArray.get!]
    have low : at_+k < b.data.size := by have : b.data.size = b.size := rfl; omega
    rw [getElem!_pos b.data _ low,getElem!_pos p.data.data _ inside',same]
  · omega

/-- No two pieces share memory. -/
theorem pieces_apart : x.spans.Pairwise fun s t => s.1+s.2 ≤ t.1 := (Layout.separate_apart H.apart).2

/-- **The image contains exactly the pieces that something needs**, starting
from the roots and following every reference. -/
theorem live_exact {i : Nat} (lt : i < x.plan.pieces.all.size) :
    ((x.layout.places[i]?).join.isSome = true ↔
      Live.Needed x.plan.pieces.all.size ((x.job.edges x.plan.pieces).getD · []) (x.job.starts x.plan.pieces) i) := by
  rw [H.placed i (List.mem_range.mpr lt),H.live,← Job.live_exact lt]
  simp [lt]

/-- **An alias means the same as its target.** Any file's reference to the
alias reaches the address that the target's name does. -/
theorem alias_exact {g : Global Claim} (mem : g ∈ x.job.resolved.table.globals) {name : String}
    (alias : x.job.resolved.aliased g.name = some name) {file symbol : Nat} {s : Symbol}
    (there : (x.job.resolved.files[file]?).bind (·.symbols[symbol]?) = some s)
    (uses : s.name = g.name ∧ s.external = true ∧ s.location = .undefined) :
    x.target l (x.job.resolved.referent file symbol) = x.target l (x.job.resolved.named name) := by
  have same : x.job.resolved.referent file symbol = x.job.resolved.named g.name := by
    simp [Resolved.referent,there,uses.1,uses.2.1,uses.2.2]
  rw [same,H.follows g (Array.mem_toList_iff.mpr mem) name alias]

/-- **dyld finds the names that the image passes on from a library**, and
goes on to that library with the name there. `lookup_exact` turns this into its search of the trie. -/
theorem reexport_exact {name there : String} {p : Provider} (mem : (name,there,p) ∈ x.job.reexports) {k : Nat}
    (library : x.plan.origin p = .library k) : ⟨name,.reexport k there p.threadLocal,p.weak⟩ ∈ v.exports := by
  have all := H.exports
  cases listed : x.exports with
  | error => simp [listed,Except.toOption] at all
  | ok es =>
    simp only [listed,Except.toOption,Option.some.injEq] at all
    obtain ⟨own,_,done⟩ := bind_ok.mp listed
    cases done
    rw [← Array.mem_toList_iff,← (List.mergeSort_perm v.exports.toList _).mem_iff,← all,(List.mergeSort_perm _ _).mem_iff]
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,mem,by simp [library]⟩)

/-- **From every address in a function, the unwinder finds its record**, or
that it has none. With `seen r = u`, this includes the unwind program of a record in `__eh_frame`. -/
theorem unwind_exact {ps : List Pointer} (valid : c.Valid b ps) {u : Rule} (mem : u ∈ rows.1) :
    ∃ t r, Runtime.Tables.read b c.header = .ok t ∧ r ∈ c.unwind ∧ seen r = u ∧
      ∀ pc, u.row.start ≤ pc → pc < u.stop → t.find pc = some r.found := by
  obtain ⟨t,read,finds⟩ := valid.unwinds
  rw [← H.unwind] at mem
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  exact ⟨t,r,read,hr,rfl,finds r hr⟩

end

/-- What the command line asked for, and what the finished file does. -/
theorem command_sound {plan : Plan} (made : Write.arrange plan = .ok x) (ok : x.link = .ok b) : x.plan = plan ∧ x.Sound b := by
  refine ⟨?_,link_sound ok⟩
  unfold Write.arrange at made
  dsimp only at made
  split at made
  · obtain ⟨_,_,made⟩ := bind_ok.mp made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    cases made; rfl
  · obtain ⟨_,_,made⟩ := bind_ok.mp made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    obtain ⟨_,_,made⟩ := bind_ok.mp made
    cases made; rfl

end Output
end MachoLink
