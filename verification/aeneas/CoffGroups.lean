import CoffTable
import PeLinkChain
import PeLinkGroups

/-! Bald's list of the definitions of COMDAT sections, against the groups that the Lean linker reads. -/
open Aeneas Aeneas.Std Result bald_coff bald_coff_index
open LinkBytes (bytes)
open Relr.Elf (number)
open CoffRecords CoffComdats
namespace CoffGroups

/-- A row that Bald notes as the definition of a COMDAT section. -/
def Notes (flag : Nat → Bool) (r : PeLink.Row) : Prop :=
  0 < r.sect ∧ r.aux ≠ 0 ∧ r.storage = 3 ∧ r.value = 0 ∧ r.type = 0 ∧ flag (r.sect.toNat-1) = true

instance (flag : Nat → Bool) (r : PeLink.Row) : Decidable (Notes flag r) := by unfold Notes; infer_instance

/-- The entry for `r`, if the row `next` follows it. -/
def entry (data : Slice Std.U8) (h : PeLink.Header) (r : PeLink.Row) (next : Option PeLink.Row) : Definition :=
  ⟨r.sect.toNat-1,detailAt data.val (h.row (r.place+1)) h.width,r.place+1+r.aux,number (bytes data.val) (h.row (r.place+1)+14) 1,
    match next with
    | some q => if q.sect = r.sect then leaderOf q.storage q.aux else .Elsewhere
    | none => .Elsewhere⟩

/-- One entry for each definition, in order. -/
def entries (data : Slice Std.U8) (h : PeLink.Header) (flag : Nat → Bool) : List PeLink.Row → List Definition
  | [] => []
  | r :: rows => (if Notes flag r then [entry data h r rows.head?] else []) ++ entries data h flag rows

/-- The last entry so far, after the row that follows it. -/
def follow (done : List Definition) : Option PeLink.Row → List Definition
  | some q => if 0 < q.sect then touch q.place (q.sect.toNat-1) (leaderOf q.storage q.aux) done else done
  | none => done

theorem track_eq (data : Slice Std.U8) (h : PeLink.Header) (flag : Nat → Bool) (done : List Definition) (r : PeLink.Row) :
    track data h flag done r = follow done (some r) ++ if Notes flag r then [entry data h r none] else [] := by
  unfold track follow
  by_cases pos : 0 < r.sect
  · simp only [pos,ite_true]
    congr 1
    refine if_congr ?_ rfl rfl
    simp [Notes,pos]
  · simp [pos,Notes]

theorem touch_early {place i : Nat} {k : comdats.Leader} : ∀ {l : List Definition}, (∀ d, l.getLast? = some d → d.next ≠ place) → touch place i k l = l := by
  intro l early
  rcases List.eq_nil_or_concat l with rfl | ⟨l,d,rfl⟩
  · rfl
  · rw [List.concat_eq_append] at early ⊢
    rw [touch_last,ite_eq_right fun e => early d (by simp) e.1]

theorem all_entries {data : Slice Std.U8} {h : PeLink.Header} {flag : Nat → Bool} : ∀ {rows : List PeLink.Row} {place : Nat} {done : List Definition},
    PeLink.Chain (bytes data.val) h place rows → (∀ d, done.getLast? = some d → d.next ≤ place) →
    rows.foldl (track data h flag) done = follow done rows.head? ++ entries data h flag rows
  | [], _, done, _, _ => by simp [follow,entries]
  | r :: rows, place, done, ⟨_,_,is,_,rest⟩, before => by
    have kept : ∀ d, (follow done (some r)).getLast? = some d → d.next ≤ place := by
      intro d hd
      unfold follow at hd
      dsimp only at hd
      split at hd
      · rcases List.eq_nil_or_concat done with rfl | ⟨l,e,rfl⟩
        · cases hd
        · rw [List.concat_eq_append] at hd before
          rw [touch_last] at hd
          have := before e (by simp)
          simp at hd
          subst hd
          split <;> exact this
      · exact before d hd
    rw [List.foldl_cons,track_eq,List.head?_cons,entries]
    by_cases def_ : Notes flag r
    · rw [ite_eq_left def_,ite_eq_left def_,all_entries rest (by intro d hd; simp at hd; subst hd; simp only [entry]; omega),← List.append_assoc]
      congr 1
      cases hq : rows.head? with
      | none => rfl
      | some q =>
        have at_ : q.place = r.place+1+r.aux := by
          cases rows with
          | nil => cases hq
          | cons x rows => cases hq; have := rest.2.2.1; omega
        have pos := def_.1
        show (if 0 < q.sect then touch q.place (q.sect.toNat-1) (leaderOf q.storage q.aux) (follow done (some r) ++ [entry data h r none]) else
          follow done (some r) ++ [entry data h r none]) = _
        by_cases some_ : 0 < q.sect
        · rw [ite_eq_left some_,touch_last]
          congr 2
          by_cases same : q.sect = r.sect
          · rw [ite_eq_left ⟨by simp only [entry]; omega,by simp only [entry]; rw [same]⟩]; simp [entry,same]
          · rw [ite_eq_right fun e => same (by have := e.2; simp only [entry] at this; omega)]; simp [entry,same]
        · rw [ite_eq_right some_]
          congr 2
          simp [entry,show ¬ q.sect = r.sect by omega]
    · rw [ite_eq_right def_,ite_eq_right def_,List.append_nil,List.nil_append,all_entries rest (fun d hd => by have := kept d hd; omega)]
      congr 1
      cases hq : rows.head? with
      | none => rfl
      | some q =>
        have at_ : q.place = place+1+r.aux := by
          cases rows with
          | nil => cases hq
          | cons x rows => cases hq; exact rest.2.2.1
        rw [follow]
        split
        · exact touch_early fun d hd => by have := kept d hd; omega
        · rfl

/-- Which entry a selection number and the parent's number stand for. -/
theorem entry_at {data : Slice Std.U8} {h : PeLink.Header} {flag : Nat → Bool} : ∀ {rows : List PeLink.Row} {k : Nat} {r : PeLink.Row}, rows[k]? = some r → Notes flag r →
    entry data h r rows[k+1]? ∈ entries data h flag rows
  | x :: rows, 0, r, hr, n => by
    cases hr
    rw [entries,ite_eq_left n]
    refine List.mem_append_left _ (List.mem_singleton.mpr ?_)
    cases rows <;> rfl
  | x :: rows, k+1, r, hr, n => by
    rw [entries]
    exact List.mem_append_right _ (entry_at (rows := rows) hr n)

/-- Each entry is of such a row. -/
theorem entry_of {data : Slice Std.U8} {h : PeLink.Header} {flag : Nat → Bool} : ∀ {rows : List PeLink.Row} {d : Definition}, d ∈ entries data h flag rows →
    ∃ k r, rows[k]? = some r ∧ Notes flag r ∧ d = entry data h r rows[k+1]?
  | x :: rows, d, hd => by
    rw [entries] at hd
    rcases List.mem_append.mp hd with hd | hd
    · split at hd
      · rename_i n
        refine ⟨0,x,rfl,n,?_⟩
        rw [List.mem_singleton.mp hd]
        cases rows <;> rfl
      · cases hd
    · obtain ⟨k,r,hr,n,is⟩ := entry_of hd
      exact ⟨k+1,r,hr,n,is⟩

theorem next_place {b : ByteArray} {h : PeLink.Header} : ∀ {rows : List PeLink.Row} {place k : Nat} {r q : PeLink.Row}, PeLink.Chain b h place rows →
    rows[k]? = some r → rows[k+1]? = some q → q.place = r.place+1+r.aux
  | x :: rows, place, 0, r, q, ⟨_,_,is,_,rest⟩, hr, hq => by
    cases hr
    cases rows with
    | nil => cases hq
    | cons y rows => cases hq; have := rest.2.2.1; omega
  | x :: rows, place, k+1, r, q, ⟨_,_,_,_,rest⟩, hr, hq => next_place (rows := rows) rest hr hq

/-- How Bald's entry `d` for section `i` says what `c` says. The entry has the checksum only if the section doesn't follow another. -/
structure Says (rows : List PeLink.Row) (i : Nat) (d : Definition) (c : PeLink.Comdat) : Prop where
  part : d.part = i
  selection : match c.selection with
    | .noDuplicates => d.selection = 1
    | .any => d.selection = 2
    | .sameSize => d.selection = 3
    | .exactMatch => d.selection = 4
    | .associative p => d.selection = 5 ∧ d.detail = p+1
    | .largest => d.selection = 6
    | .newest => d.selection = 7
  checksum : (∀ p, c.selection ≠ .associative p) → c.checksum = d.detail
  /-- The symbol after the definition leads the group if it is in the section. Otherwise Bald looks for one. -/
  leader : (∀ p, c.selection ≠ .associative p) → d.leader ≠ .Elsewhere →
    ∃ l q, c.leader = some l ∧ rows[l]? = some q ∧ q.place = d.next ∧ d.leader = leaderOf q.storage q.aux
  /-- If none is, there is no other, or it comes later. -/
  elsewhere : (∀ p, c.selection ≠ .associative p) → d.leader = .Elsewhere → ∀ l q, c.leader = some l → rows[l]? = some q →
    d.next < q.place ∨ q.place = d.next ∧ leaderOf q.storage q.aux = .Elsewhere

/-- **Bald notes the group that the Lean linker reads.** Where a definition is at the start of its section and has no type, as compilers write it,
Bald's list has an entry that says the same. -/
theorem group_exact {data : Slice Std.U8} {h : PeLink.Header} {rows : List PeLink.Row} {flag : Nat → Bool} {i : Nat} {c : PeLink.Comdat}
    (chain : PeLink.Chain (bytes data.val) h 0 rows) (yes : flag i = true)
    (of_ : c.Of (bytes data.val) h rows.toArray i rows.length) : ∃ r ∈ rows, r.Defines i ∧
      (∀ q ∈ rows, q.Defines i → r.place ≤ q.place) ∧ (r.value = 0 → r.type = 0 → ∃ d ∈ entries data h flag rows, Says rows i d c) := by
  obtain ⟨k,r,lt,hr,d,first,sel,len,sum,lead⟩ := of_
  rw [List.getElem?_toArray] at hr
  have asc := CoffTable.ascending chain
  have climbs {j l : Nat} {x y : PeLink.Row} (lt : j < l) (hx : rows[j]? = some x) (hy : rows[l]? = some y) : x.place < y.place := by
    obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp hy
    exact List.pairwise_iff_getElem.mp asc j l a b lt
  refine ⟨r,List.mem_of_getElem? hr,d,fun q hq dq => ?_,fun v0 t0 => ?_⟩
  · obtain ⟨j,hj⟩ := List.getElem?_of_mem hq
    rcases Nat.lt_trichotomy j k with a | rfl | a
    · exact absurd dq (first j q a (by rw [List.getElem?_toArray]; exact hj))
    · cases Option.some.inj (hr.symm.trans hj); omega
    · have := climbs a hr hj; omega
  have at_ : r.sect.toNat-1 = i := by have := d.1; omega
  have n : Notes flag r := ⟨by have := d.1; omega,d.2.2,d.2.1,v0,t0,by rw [at_]; exact yes⟩
  refine ⟨_,entry_at hr n,at_,?_,fun no => ?_,fun no some_ => ?_,fun no none_ l q hl hq => ?_⟩
  · have code : (entry data h r rows[k+1]?).selection = number (bytes data.val) (h.row (r.place+1)+14) 1 := rfl
    have detail : (entry data h r rows[k+1]?).detail = detailAt data.val (h.row (r.place+1)) h.width := rfl
    rw [code,detail,detailAt]
    generalize (if h.width = 20 then number (bytes data.val) (h.row (r.place+1)+16) 2 else 0) = high at sel ⊢
    generalize c.selection = s at sel ⊢
    unfold PeLink.selection at sel
    split at sel
    case h_5 five =>
      split at sel
      · cases sel
      · cases sel
        dsimp only
        exact ⟨five,by rw [ite_eq_left five]; omega⟩
    case h_8 => cases sel
    all_goals rename_i is; cases sel; exact is
  · rw [sum]
    show _ = detailAt _ _ _
    rw [detailAt,ite_eq_right]
    intro five
    rw [five] at sel
    generalize (if h.width = 20 then number (bytes data.val) (h.row (r.place+1)+16) 2 else 0) = high at sel
    generalize c.selection = s at sel no
    simp only [PeLink.selection] at sel
    split at sel
    · cases sel
    · cases sel; exact no _ rfl
  · have some_ : (match rows[k+1]? with | some q => if q.sect = r.sect then leaderOf q.storage q.aux else .Elsewhere | none => .Elsewhere) ≠ comdats.Leader.Elsewhere := some_
    cases hq : rows[k+1]? with
    | none => rw [hq] at some_; exact absurd rfl some_
    | some q =>
      rw [hq] at some_
      by_cases same : q.sect = r.sect
      · refine ⟨k+1,q,?_,hq,next_place chain hr hq,by simp [entry,same]⟩
        rcases lead with ⟨⟨p,e⟩,_⟩ | ⟨_,l⟩
        · exact absurd e (no p)
        · have here : q.sect = i+1 := same.trans d.1
          have top := (List.getElem?_eq_some_iff.mp hq).1
          cases e : c.leader with
          | none => rw [e] at l; exact absurd here (l (k+1) q (by omega) (by omega) (by rw [List.getElem?_toArray]; exact hq))
          | some m =>
            rw [e] at l
            obtain ⟨a,_,_,none_⟩ := l
            by_cases m = k+1
            · subst m; rfl
            · exact absurd here (none_ (k+1) q (by omega) (by omega) (by rw [List.getElem?_toArray]; exact hq))
      · exact absurd (ite_eq_right same) some_
  · rcases lead with ⟨⟨p,e⟩,_⟩ | ⟨_,f⟩
    · exact absurd e (no p)
    rw [hl] at f
    obtain ⟨a,_,⟨q',hq',sq⟩,_⟩ := f
    rw [List.getElem?_toArray] at hq'
    cases Option.some.inj (hq.symm.trans hq')
    have some_ : ∃ x, rows[k+1]? = some x := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hq).1; omega)⟩
    obtain ⟨x,hx⟩ := some_
    have px := next_place chain hr hx
    by_cases m : l = k+1
    · subst m
      cases Option.some.inj (hq.symm.trans hx)
      refine .inr ⟨px,?_⟩
      have none_ : (match rows[k+1]? with | some q => if q.sect = r.sect then leaderOf q.storage q.aux else .Elsewhere | none => .Elsewhere) = comdats.Leader.Elsewhere := none_
      rw [hq] at none_
      dsimp only at none_
      rwa [ite_eq_left (sq.trans d.1.symm)] at none_
    · refine .inl ?_
      show r.place+1+r.aux < _
      rw [← px]; exact climbs (by omega) hx hq

#print axioms all_entries
#print axioms group_exact
end CoffGroups
