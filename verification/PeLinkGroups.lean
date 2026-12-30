import PeLinkReadProof

/-! What the Lean linker reads of the COMDAT group of a section: which row defines it and which leads it. -/
namespace PeLink
open CoreLink
open Relr.Elf (number)

/-- A row that describes section `i`. The next one in that section, if any, leads its group. -/
def Row.Defines (r : Row) (i : Nat) : Prop := r.sect = i+1 ∧ r.storage = 3 ∧ r.aux ≠ 0

/-- Which row leads: the first of section `i` between `k` and `n`. -/
def FirstAfter (rows : Array Row) (i k n : Nat) : Option Nat → Prop
  | none => ∀ j q, k < j → j < n → rows[j]? = some q → q.sect ≠ i+1
  | some l => k < l ∧ l < n ∧ (∃ q, rows[l]? = some q ∧ q.sect = i+1) ∧ ∀ j q, k < j → j < l → rows[j]? = some q → q.sect ≠ i+1

/-- `c` is what the first `n` rows say of section `i`: the first row that describes it does so in its auxiliary record. -/
def Comdat.Of (b : ByteArray) (h : Header) (rows : Array Row) (i n : Nat) (c : Comdat) : Prop :=
  ∃ k r, k < n ∧ rows[k]? = some r ∧ r.Defines i ∧ (∀ j q, j < k → rows[j]? = some q → ¬ q.Defines i) ∧
    PeLink.selection (number b (h.row (r.place+1)+14) 1) (number b (h.row (r.place+1)+12) 2+2^16*(if h.width = 20 then number b (h.row (r.place+1)+16) 2 else 0)) = .ok c.selection ∧
    c.length = number b (h.row (r.place+1)) 4 ∧ c.checksum = number b (h.row (r.place+1)+8) 4 ∧
    ((∃ p, c.selection = .associative p) ∧ c.leader = none ∨ (∀ p, c.selection ≠ .associative p) ∧ FirstAfter rows i k n c.leader)

/-- What the first `n` rows leave for section `i`. -/
def Noted (b : ByteArray) (h : Header) (rows : Array Row) (flags i n : Nat) : Option Comdat → Prop
  | none => hasFlag flags 0x1000 = true → ∀ j q, j < n → rows[j]? = some q → ¬ q.Defines i
  | some c => hasFlag flags 0x1000 = true ∧ c.Of b h rows i n

private theorem later {b : ByteArray} {h : Header} {rows : Array Row} {flags i n : Nat} {r : Row} (hr : rows[n]? = some r) (other : r.sect ≠ i+1) :
    ∀ {c}, Noted b h rows flags i n c → Noted b h rows flags i (n+1) c := by
  have here {j q} (lt : j < n+1) (hq : rows[j]? = some q) : j < n ∨ q = r := by
    by_cases e : j = n
    · subst e; exact .inr (Option.some.inj (hq.symm.trans hr))
    · exact .inl (by omega)
  rintro (_ | c) hc
  · intro yes j q lt hq d
    rcases here lt hq with lt | rfl
    · exact hc yes j q lt hq d
    · exact other d.1
  · obtain ⟨yes,k,x,lt,hx,d,first,sel,len,sum,lead⟩ := hc
    refine ⟨yes,k,x,by omega,hx,d,first,sel,len,sum,lead.imp id fun ⟨no,l⟩ => ⟨no,?_⟩⟩
    cases e : c.leader with
    | none =>
      rw [e] at l
      intro j q lo hi hq
      rcases here hi hq with hi | rfl
      · exact l j q lo hi hq
      · exact other
    | some m =>
      rw [e] at l
      exact ⟨l.1,by have := l.2.1; omega,l.2.2⟩

theorem addComdat_ok {b : ByteArray} {h : Header} {found : Array Section} {rows : Array Row} {done all : Array (Option Comdat)} {n : Nat}
    (size : done.size = found.size) (lt : n < rows.size)
    (before : ∀ i s c, found[i]? = some s → done[i]? = some c → Noted b h rows s.flags i n c) (ok : addComdat b h found rows done n = .ok all) :
    all.size = found.size ∧ ∀ i s c, found[i]? = some s → all[i]? = some c → Noted b h rows s.flags i (n+1) c := by
  obtain ⟨r,hr⟩ : ∃ r, rows[n]? = some r := ⟨_,Array.getElem?_eq_getElem lt⟩
  have get : rows[n]! = r := by simp [getElem!_def,hr]
  unfold addComdat at ok
  simp only [get] at ok
  split at ok
  · cases ok
    exact ⟨size,fun i s c hs hc => later hr (by omega) (before i s c hs hc)⟩
  rename_i pos
  obtain ⟨t,at_⟩ : ∃ t : Nat, r.sect = t+1 := ⟨r.sect.toNat-1,by omega⟩
  rw [show r.sect.toNat-1 = t by omega] at ok
  cases hs : found[t]? with
  | none =>
    simp only [hs] at ok
    cases ok
    refine ⟨size,fun i s c hi hc => later hr (fun e => ?_) (before i s c hi hc)⟩
    rw [show i = t by omega,hs] at hi; cases hi
  | some s =>
  simp only [hs] at ok
  have inside : t < done.size := by rw [size]; exact (Array.getElem?_eq_some_iff.mp hs).1
  split at ok
  · rename_i no
    cases ok
    refine ⟨size,fun i s' c hi hc => ?_⟩
    by_cases e : i = t
    · subst e
      cases Option.some.inj (hs.symm.trans hi)
      have no : hasFlag s.flags 0x1000 = false := by simpa using no
      have := before i s c hs hc
      cases c with
      | none => intro yes; rw [no] at yes; cases yes
      | some c => exact absurd this.1 (by rw [no]; decide)
    · exact later hr (by omega) (before i s' c hi hc)
  rename_i yes
  have yes : hasFlag s.flags 0x1000 = true := by simpa using yes
  -- What changes is only at `t`.
  have put {x : Option Comdat} (new : Noted b h rows s.flags t (n+1) x) : (done.set! t x).size = found.size ∧
      ∀ i s c, found[i]? = some s → (done.set! t x)[i]? = some c → Noted b h rows s.flags i (n+1) c := by
    refine ⟨by simpa using size,fun i s' c hi hc => ?_⟩
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds] at hc
    split at hc
    · rename_i e; subst e
      cases hc; cases Option.some.inj (hs.symm.trans hi); exact new
    · exact later hr (by omega) (before i s' c hi hc)
  have same {x : Option Comdat} (old : done[t]? = some x) (new : Noted b h rows s.flags t (n+1) x) : done.size = found.size ∧
      ∀ i s c, found[i]? = some s → done[i]? = some c → Noted b h rows s.flags i (n+1) c := by
    refine ⟨size,fun i s' c hi hc => ?_⟩
    by_cases e : i = t
    · subst e
      cases Option.some.inj (hs.symm.trans hi); cases Option.some.inj (old.symm.trans hc); exact new
    · exact later hr (by omega) (before i s' c hi hc)
  obtain ⟨x,hx⟩ : ∃ x, done[t]? = some x := ⟨_,Array.getElem?_eq_getElem inside⟩
  have was := before t s x hs hx
  have got : done.getInternal t inside = x := by
    have := (Array.getElem?_eq_getElem inside).symm.trans hx
    exact Option.some.inj this
  rw [got] at ok
  cases x with
  | none =>
    dsimp only at ok
    split at ok
    · rename_i none_
      cases ok
      refine same hx fun yes j q lt' hq d => ?_
      by_cases e : j = n
      · subst e; cases Option.some.inj (hq.symm.trans hr)
        simp at none_
        rcases none_ with e | e
        · exact e d.2.1
        · exact d.2.2 e
      · exact was yes j q (by omega) hq d
    · rename_i some_
      have d : r.Defines t := by
        simp at some_
        exact ⟨at_,some_.1,some_.2⟩
      have first : ∀ j q, j < n → rows[j]? = some q → ¬ q.Defines t := fun j q lt hq => was yes j q lt hq
      have done_ {c : Comdat} (sel : PeLink.selection (number b (h.row (r.place+1)+14) 1) (number b (h.row (r.place+1)+12) 2+2^16*(if h.width = 20 then
          number b (h.row (r.place+1)+16) 2 else 0)) = .ok c.selection) (len : c.length = number b (h.row (r.place+1)) 4)
          (sum : c.checksum = number b (h.row (r.place+1)+8) 4) (lead : c.leader = none) : Noted b h rows s.flags t (n+1) (some c) := by
        refine ⟨yes,n,r,by omega,hr,d,first,sel,len,sum,?_⟩
        rw [lead]
        by_cases a : ∃ p, c.selection = .associative p
        · exact .inl ⟨a,rfl⟩
        · exact .inr ⟨fun p e => a ⟨p,e⟩,fun j q lo hi => by omega⟩
      split at ok
      all_goals
        rename_i w
        simp only [bind_ok,pure_ok,label_ok] at ok
      · obtain ⟨high,hh,choice,⟨a,ha,c,hc,sel⟩,l,hl,m,hm,rfl⟩ := ok
        refine put (done_ ?_ (field_ok hl).2 (field_ok hm).2 rfl)
        rw [ite_eq_left (by simpa using w),← (field_ok hh).2,← (field_ok ha).2,← (field_ok hc).2]; exact sel
      · obtain ⟨high,hh,choice,⟨a,ha,c,hc,sel⟩,l,hl,m,hm,rfl⟩ := ok
        refine put (done_ ?_ (field_ok hl).2 (field_ok hm).2 rfl)
        rw [ite_eq_right (by simpa using w),hh,← (field_ok ha).2,← (field_ok hc).2]; exact sel
  | some c =>
    dsimp only at ok
    obtain ⟨_,k,y,lt',hy,d,first,sel,len,sum,lead⟩ := was
    split at ok
    · have follows : ∃ p, c.selection = .associative p := ⟨_,by assumption⟩
      cases ok
      refine same hx ⟨yes,k,y,by omega,hy,d,first,sel,len,sum,.inl ⟨follows,?_⟩⟩
      obtain ⟨p,e⟩ := follows
      rcases lead with ⟨_,l⟩ | ⟨no,_⟩
      · exact l
      · exact absurd e (no p)
    · rename_i other l e' no
      cases ok
      refine same hx ⟨yes,k,y,by omega,hy,d,first,sel,len,sum,?_⟩
      rcases lead with ⟨a,l⟩ | ⟨a,l⟩
      · exact .inl ⟨a,l⟩
      · rw [e'] at l ⊢
        exact .inr ⟨a,l.1,by have := l.2.1; omega,l.2.2⟩
    · rename_i e' no
      cases ok
      rcases lead with ⟨⟨p,e⟩,_⟩ | ⟨a,l⟩
      · exact absurd e (no p)
      rw [e'] at l
      exact put ⟨yes,k,y,by omega,hy,d,first,sel,len,sum,.inr ⟨a,lt',by omega,⟨r,hr,at_⟩,l⟩⟩

private theorem fold_range {α : Type} {f : α → Nat → Result α} {P : Nat → α → Prop} : ∀ (n : Nat) {x y : α}, P 0 x →
    (∀ k x y, k < n → P k x → f x k = .ok y → P (k+1) y) → (List.range n).foldlM f x = .ok y → P n y
  | 0, x, y, zero, _, ok => by cases ok; exact zero
  | n+1, x, y, zero, step, ok => by
    rw [List.range_succ,List.foldlM_append] at ok
    obtain ⟨z,before,ok⟩ := bind_ok.mp ok
    simp only [List.foldlM_cons,List.foldlM_nil,bind_pure] at ok
    exact step n z y (by omega) (fold_range n zero (fun k x y lt => step k x y (by omega)) before) ok

/-- **The group of each section is what the rows say of it.** -/
theorem readObject_groups {path : String} {b : ByteArray} {o : ObjectFile} (ok : readObject path b = .ok o) : ∃ h rows, o.Reads b h rows ∧
    ∀ i t, i < h.sections → o.sections[i]? = some t → Noted b h rows t.flags i rows.size t.comdat := by
  have whole := ok
  simp only [readObject,bind_ok,pure_ok,require_ok] at ok
  obtain ⟨h,head,found,hfound,rows,table,comdats,noted,symbols,hsymbols,sections,hsections,_,listed,_,check,rfl⟩ := ok
  obtain ⟨_,_,h',rows',reads⟩ := readObject_ok whole
  have e : h' = h := Except.ok.inj (reads.header.symm.trans head)
  subst e
  have e : rows' = rows := Except.ok.inj (reads.table.symm.trans table)
  subst e
  refine ⟨_,_,reads,fun i t lt ht => ?_⟩
  obtain ⟨count,found_⟩ := mapM_range hfound
  obtain ⟨size,finished⟩ := mapM_range hsections
  obtain ⟨s,hs,_⟩ := found_ i lt
  obtain ⟨t',ht',finish⟩ := finished i lt
  have : t' = t := by
    dsimp only at ht
    rw [Array.getElem?_append,size,ite_eq_left lt,ht'] at ht
    exact Option.some.inj ht
  subst this
  rw [← Array.foldlM_toList,Array.toList_range] at noted
  have all := fold_range (P := fun n (st : Array (Option Comdat)) => st.size = found.size ∧ ∀ i s c, found[i]? = some s → st[i]? = some c → Noted b h' rows' s.flags i n c) rows'.size
    ⟨by simp [count],fun i s c _ hc => by
      rw [Array.getElem?_replicate] at hc
      split at hc
      · cases hc; intro _ j q lt; omega
      · cases hc⟩
    (fun k x y lt ⟨sz,before⟩ step => addComdat_ok sz lt before step) noted
  have get : found[i]! = s := by simp [getElem!_def,hs]
  simp only [finishSection,get,label_ok,bind_ok,pure_ok] at finish
  obtain ⟨_,_,rfl⟩ := finish
  obtain ⟨c,hc⟩ : ∃ c, comdats[i]? = some c := ⟨_,Array.getElem?_eq_getElem (by rw [all.1,count]; exact lt)⟩
  have := all.2 i s c hs hc
  simpa [Array.getD_eq_getD_getElem?,hc] using this

/-- A weak symbol says in its auxiliary record which row stands for it and where to look before. -/
theorem readObject_weak {path : String} {b : ByteArray} {o : ObjectFile} (ok : readObject path b = .ok o) {h : Header} {rows : Array Row} (reads : o.Reads b h rows)
    {k : Nat} {r : Row} {s : Symbol} (hr : rows[k]? = some r) (hs : o.symbols[k]? = some s) :
    r.storage ≠ 105 ∧ s.weak = none ∨ r.storage = 105 ∧ 0 < r.aux ∧ ∃ w q, s.weak = some w ∧ rows[w.fallback]? = some q ∧
      q.place = number b (h.row (r.place+1)) 4 ∧ w.search = number b (h.row (r.place+1)+4) 4 := by
  simp only [readObject,bind_ok,pure_ok,require_ok] at ok
  obtain ⟨h',head,found,_,rows',table,comdats,_,symbols,hsymbols,sections,_,_,_,_,_,rfl⟩ := ok
  have e : h' = h := Except.ok.inj (head.symm.trans reads.header)
  subst e
  have e : rows' = rows := Except.ok.inj (table.symm.trans reads.table)
  subst e
  obtain ⟨_,each⟩ := mapM_range hsymbols
  obtain ⟨s',hs',step⟩ := each k (Array.getElem?_eq_some_iff.mp hr).1
  cases Option.some.inj (hs.symm.trans hs')
  have get : rows'[k]! = r := by simp [getElem!_def,hr]
  simp only [symbolAt,get,label_ok] at step
  split at step <;> rename_i weak <;> simp only [bind_ok,pure_ok,require_ok] at step
  · obtain ⟨_,aux,a,ha,x,hx,y,hy,_,rfl,_,_,rfl⟩ := step
    obtain ⟨q,hq,place⟩ := lookup_ok hx
    exact .inr ⟨by simpa using weak,by simpa using aux,_,q,rfl,hq,by rw [place,(field_ok ha).2],(field_ok hy).2⟩
  · obtain ⟨_,rfl,_,_,rfl⟩ := step
    exact .inl ⟨by simpa using weak,rfl⟩

/-- Its options are the contents of the sections with headers that have the name. -/
theorem readObject_directives {path : String} {b : ByteArray} {o : ObjectFile} (ok : readObject path b = .ok o) {h : Header} {rows : Array Row} (reads : o.Reads b h rows) :
    o.directives = ((o.sections.toList.take h.sections).filter (·.name == ".drectve")).map (CoreLink.spell ·.data) := by
  simp only [readObject,bind_ok,pure_ok,require_ok] at ok
  obtain ⟨h',head,_,_,rows',_,_,_,_,_,sections,hsections,_,_,_,_,rfl⟩ := ok
  have e : h' = h := Except.ok.inj (head.symm.trans reads.header)
  subst e
  have size := (mapM_range hsections).1
  simp only [Array.toList_filter,Array.toList_append]
  rw [List.take_append_of_le_length (by simp [size]),List.take_of_length_le (by simp [size])]

theorem sectionAt_name {b : ByteArray} {h : Header} {i : Nat} {s : Section} (ok : sectionAt b h i = .ok s) : sectionName b h (h.first+40*i) = .ok s.name := by
  simp only [sectionAt,bind_ok,label_ok,require_ok] at ok
  obtain ⟨name,named,_,_,_,_,_,_,_,_,_,_,ok⟩ := ok
  split at ok <;> simp only [bind_ok,pure_ok,require_ok] at ok <;> obtain ⟨_,_,_,_,⟨_,_⟩,_,_,_,_,_,_,_,rfl⟩ := ok <;> exact named

theorem sectionAt_bytes {b : ByteArray} {h : Header} {i : Nat} {s : Section} (ok : sectionAt b h i = .ok s) :
    (if hasFlag (number b (h.first+40*i+36) 4) 0x80 || number b (h.first+40*i+20) 4 == 0 then pure .empty else
      CoreLink.slice b (number b (h.first+40*i+20) 4) (number b (h.first+40*i+16) 4)) = Except.ok (ε := String) s.data := by
  simp only [sectionAt,bind_ok,label_ok,require_ok] at ok
  obtain ⟨_,_,_,flags,_,_,_,_,_,raw,_,start,ok⟩ := ok
  rw [← (field_ok flags).2,← (field_ok raw).2,← (field_ok start).2]
  split at ok <;> rename_i stored <;> simp only [bind_ok,pure_ok,require_ok] at ok <;> obtain ⟨_,read,_,_,⟨_,_⟩,_,_,_,_,_,_,_,rfl⟩ := ok
  · rw [ite_eq_left stored,read]; rfl
  · rw [ite_eq_right stored]; exact read

#print axioms readObject_weak
#print axioms addComdat_ok
#print axioms readObject_groups
end PeLink
