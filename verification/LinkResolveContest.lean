import LinkResolveArchives

/-! What Bald knows when it reports no contested name. It gives each file a
place: its unit, its shelf there and its row. A name goes to the provider
that `Sooner` puts first, as `ScanOrder::key` does. If each loaded file got
such a provider, or found the name defined before it, the loaded members
agree with the visits of GNU ld. This is for names without a tentative
definition, and archives in which no two members have the same name. -/
namespace LinkResolve

structure Place where
  unit : Nat
  shelf : Nat
  row : Nat

/-- The order of the command. -/
def Place.Lt (a b : Place) : Prop :=
  a.unit < b.unit ∨ (a.unit = b.unit ∧ (a.shelf < b.shelf ∨ (a.shelf = b.shelf ∧ a.row < b.row)))

/-- How soon the visits reach `o` from `p`: in this pass, in the next pass
over the group, after the group, or not at all. -/
def Place.group (p o : Place) : Nat :=
  if o.unit = p.unit then (if p.shelf ≤ o.shelf then 0 else 1) else if p.unit < o.unit then 2 else 3

/-- The visits reach `a` before `b`. A file from before the command has no place. -/
def Sooner (p : Option Place) (a b : Place) : Prop :=
  match p with
  | none => a.Lt b
  | some p => p.group a < p.group b ∨ (p.group a = p.group b ∧ a.Lt b)

/-- Member `o` of an archive. -/
def Lazy (us : List (List Shelf)) (o : Object) : Prop := ∃ u ∈ us, ∃ b ∈ u, b.required = false ∧ o ∈ b.rows

/-- Bald's members when no name is contested. -/
structure Uncontested (start : List Object) (us : List (List Shelf)) (reg xs : List Object) (place : Object → Place) : Prop where
  distinct : (us.flatten.flatMap Shelf.rows).Nodup ∧ ∀ o ∈ start, o ∉ us.flatten.flatMap Shelf.rows
  named : ∀ o, o ∈ reg ↔ o ∈ start ∨ ∃ u ∈ us, ∃ b ∈ u, b.required = true ∧ o ∈ b.rows
  source : ∀ x ∈ xs, Lazy us x
  placed : ∀ (k : Nat) u (j : Nat) (b : Shelf) (r : Nat) o, us[k]? = some u → u[j]? = some b → b.rows[r]? = some o → place o = ⟨k,j,r⟩
  plain : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.upgrade = false
  /-- No other member of the same archive has the name. -/
  lone : ∀ u ∈ us, ∀ b ∈ u, b.required = false → ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], ∀ y ∈ b.rows, Offers .gnu d y →
    ∀ o ∈ b.rows, Offers .gnu d o → o = y
  /-- A named file with the name is in front of every archive with it. -/
  early : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → Served reg d → ∃ g ∈ reg, (∃ x ∈ g.defs, Answers d x) ∧
    (g ∈ start ∨ ∀ y, Lazy us y → Offers .gnu d y → (place g).Lt (place y))
  /-- The first provider is loaded, or the name was defined in an earlier unit. -/
  first : ∀ p ∈ reg ++ xs, ∀ d ∈ demands .gnu [p], d.ref.weak = false → ¬Served reg d → ∀ y, Lazy us y → y ∉ xs → Offers .gnu d y →
    (∃ x ∈ xs, Offers .gnu d x ∧ ((p ∈ start ∧ Sooner none (place x) (place y)) ∨ (p ∉ start ∧ Sooner (some (place p)) (place x) (place y)))) ∨
      (p ∉ start ∧ ∃ q ∈ xs, (∃ x ∈ q.defs, Answers d x) ∧ (place q).unit < (place p).unit)
  /-- What each member was loaded for. -/
  asked : ∀ a x b, xs = a ++ x :: b → ∃ p, (p ∈ reg ∨ p ∈ a) ∧ ∃ d ∈ demands .gnu [p], d.ref.weak = false ∧
    ¬Served reg d ∧ Offers .gnu d x ∧ (p ∈ start ∨ (place p).unit ≤ (place x).unit) ∧
      ∀ q ∈ xs, (∃ r ∈ q.defs, Answers d r) → q = x ∨ (place x).unit < (place q).unit

section
variable {start : List Object} {us : List (List Shelf)} {reg xs : List Object} {place : Object → Place}

private theorem at_place (h : Uncontested start us reg xs place) {k j : Nat} {u : List Shelf} {b : Shelf} {o : Object}
    (hu : us[k]? = some u) (hb : u[j]? = some b) (m : o ∈ b.rows) :
    (place o).unit = k ∧ (place o).shelf = j ∧ b.rows[(place o).row]? = some o := by
  obtain ⟨r,hr,er⟩ := List.mem_iff_getElem.mp m
  have at_ := List.getElem?_eq_some_iff.mpr ⟨hr,er⟩
  rw [h.placed k u j b r o hu hb at_]
  exact ⟨rfl,rfl,at_⟩

private theorem sub_of_lt {rows : List Object} {o y : Object} {i j : Nat} (hi : rows[i]? = some o) (hj : rows[j]? = some y)
    (lt : i < j) : [o,y].Sublist rows := by
  induction rows generalizing i j with
  | nil => simp at hi
  | cons a rows ih =>
    obtain _ | j := j
    · omega
    obtain _ | i := i
    · cases hi
      exact .cons_cons _ (List.singleton_sublist.mpr (List.mem_of_getElem? hj))
    · exact .cons _ (ih hi hj (by omega))

private theorem where_ {o : Object} (h : Uncontested start us reg xs place)
    (row : Lazy us o ∨ ∃ v ∈ us, ∃ b ∈ v, o ∈ b.rows) :
    ∃ v b, us[(place o).unit]? = some v ∧ v[(place o).shelf]? = some b ∧ o ∈ b.rows ∧ b.rows[(place o).row]? = some o := by
  obtain ⟨v,mv,b,mb,ro⟩ : ∃ v ∈ us, ∃ b ∈ v, o ∈ b.rows := by
    rcases row with ⟨v,mv,b,mb,_,ro⟩ | h
    · exact ⟨v,mv,b,mb,ro⟩
    · exact h
  obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp mv
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mb
  have hv := List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩
  have hb := List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩
  obtain ⟨p1,p2,p3⟩ := at_place h hv hb ro
  exact ⟨v,b,by rw [p1]; exact hv,by rw [p2]; exact hb,ro,p3⟩

/-- If no name is contested, the members agree with the visits. -/
theorem Uncontested.agrees (h : Uncontested start us reg xs place) : Agrees start us reg xs := by
  have lazyKind {o : Object} {v : List Shelf} {b : Shelf} (z : Lazy us o) (hv : v ∈ us) (hb : b ∈ v) (row : o ∈ b.rows) :
      b.required = false := by
    obtain ⟨v',mv',b',mb',kind,row'⟩ := z
    obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨v,hv,hb⟩)
    obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp (List.mem_flatten.mpr ⟨v',mv',mb'⟩)
    have := same_shelf (start := start) h.distinct (List.getElem?_eq_some_iff.mpr ⟨hi,ei⟩) (List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩) row row'
    subst this
    rw [← ei,ek]; exact kind
  -- A loaded file is in the list before unit `done.length` if its unit is.
  have kept {done : List (List Shelf)} {u todo o} (eq : us = done ++ u :: todo) (row : ∃ v ∈ us, ∃ b ∈ v, o ∈ b.rows ∧ (b.required = true ∨ o ∈ xs)) :
      (Kept xs done o ↔ (place o).unit < done.length) ∧ (Kept xs (done ++ [u]) o ↔ (place o).unit ≤ done.length) := by
    obtain ⟨v,mv,b,mb,ro,w⟩ := row
    obtain ⟨k,hk,ek⟩ := List.mem_iff_getElem.mp mv
    obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mb
    have hv := List.getElem?_eq_some_iff.mpr ⟨hk,ek⟩
    have unit_ : (place o).unit = k := (at_place h hv (List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩) ro).1
    have back {ds : List (List Shelf)} (pre : ∃ t, us = ds ++ t) : Kept xs ds o ↔ k < ds.length := by
      obtain ⟨t,et⟩ := pre
      constructor
      · rintro ⟨v',mv',b',mb',ro',_⟩
        obtain ⟨k',hk',ek'⟩ := List.mem_iff_getElem.mp mv'
        obtain ⟨j',hj',ej'⟩ := List.mem_iff_getElem.mp mb'
        have hv' : us[k']? = some v' := by rw [et,List.getElem?_append_left hk']; exact List.getElem?_eq_some_iff.mpr ⟨hk',ek'⟩
        have := (at_place h hv' (List.getElem?_eq_some_iff.mpr ⟨hj',ej'⟩) ro').1
        omega
      · intro lt
        have : ds[k]? = some v := by rw [et,List.getElem?_append_left lt] at hv; exact hv
        exact ⟨v,List.mem_of_getElem? this,b,mb,ro,w⟩
    rw [unit_]
    refine ⟨back ⟨u :: todo,eq⟩,(back ⟨todo,by rw [eq]; simp⟩).trans ?_⟩
    rw [List.length_append,List.length_singleton]; omega
  have rowOf {o} (m : o ∈ reg ++ xs) (out : o ∉ start) : ∃ v ∈ us, ∃ b ∈ v, o ∈ b.rows ∧ (b.required = true ∨ o ∈ xs) := by
    rcases List.mem_append.mp m with m | m
    · obtain ⟨v,mv,b,mb,k,ro⟩ := ((h.named o).mp m).resolve_left out
      exact ⟨v,mv,b,mb,ro,.inl k⟩
    · obtain ⟨v,mv,b,mb,_,ro⟩ := h.source o m
      exact ⟨v,mv,b,mb,ro,.inr m⟩
  refine ⟨h.distinct,h.named,h.source,?_,?_⟩
  · intro a x b eq
    obtain ⟨p,owner,d,ask,hard,open_,offer,onward,sole⟩ := h.asked a x b eq
    refine ⟨p,owner,d,ask,hard,open_,offer,fun done u todo split ⟨c,mc,rx⟩ => ?_⟩
    have mx : x ∈ xs := by rw [eq]; simp
    have ux : (place x).unit = done.length := by
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mc
      exact (at_place h (k := done.length) (u := u) (by rw [split]; simp) (List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩) rx).1
    constructor
    · by_cases s : p ∈ start
      · exact .inl s
      · have mp : p ∈ reg ++ xs := by
          rcases owner with m | m
          · simp [m]
          · rw [eq]; simp [m]
        exact .inr ((kept split (rowOf mp s)).2.mpr (by have := onward.resolve_left s; omega))
    · intro q mq in_ hit
      refine (sole q mq hit).resolve_right fun far => ?_
      have := (kept split ((h.source q mq).imp fun v ⟨mv,b,mb,_,ro⟩ => ⟨mv,b,mb,ro,.inr mq⟩)).2.mp in_
      omega
  · intro done u todo eq live so
    have hu : us[done.length]? = some u := by rw [eq]; simp
    have um := List.mem_of_getElem? hu
    -- Where a served name comes from, for a file `p` that is loaded in this unit or before it.
    have common (p : Object) (mp : p ∈ reg ++ xs) (upTo : p ∈ start ∨ (place p).unit ≤ done.length) (d : Demand) (ask : d ∈ demands .gnu [p])
        (hard : d.ref.weak = false) (open_ : ¬Served live d) (j : Nat) (b : Shelf) (hb : u[j]? = some b) (kind : b.required = false)
        (y : Object) (my : y ∈ b.rows) (out : y ∉ xs) (offer : Offers .gnu d y) :
        (∃ g c, u[(place g).shelf]? = some c ∧ g ∈ c.rows ∧ c.required = true ∧ (place g).shelf < j ∧ ∃ x ∈ g.defs, Answers d x) ∨
          ∃ x ∈ xs, Offers .gnu d x ∧ (place x).unit = done.length ∧
            ((p ∈ start ∧ Sooner none (place x) (place y)) ∨ (p ∉ start ∧ Sooner (some (place p)) (place x) (place y))) := by
      obtain ⟨y1,y2,_⟩ := at_place h hu hb my
      have lazyY : Lazy us y := ⟨u,um,b,List.mem_of_getElem? hb,kind,my⟩
      by_cases served : Served reg d
      · obtain ⟨g,mg,hit,which⟩ := h.early p mp d ask hard served
        have notStart : g ∉ start := fun s => open_ ⟨g,(so g).mpr (.inl s),hit⟩
        have lt := which.resolve_left notStart y lazyY offer
        obtain ⟨v,mv,c,mc,kc,rg⟩ := ((h.named g).mp mg).resolve_left notStart
        have late : ¬(place g).unit < done.length := fun l =>
          open_ ⟨g,(so g).mpr (.inr ((kept eq ⟨v,mv,c,mc,rg,.inl kc⟩).1.mpr l)),hit⟩
        obtain ⟨v',c',hv',hc',rg',_⟩ := where_ h (.inr ⟨v,mv,c,mc,rg⟩)
        have same : (place g).unit = done.length := by unfold Place.Lt at lt; omega
        rw [same,hu] at hv'
        cases hv'
        have kc' : c'.required = true := by
          cases k : c'.required with
          | true => rfl
          | false => rw [lazyKind ⟨u,um,c',List.mem_of_getElem? hc',k,rg'⟩ mv mc rg] at kc; cases kc
        refine .inl ⟨g,c',hc',rg',kc',?_,hit⟩
        have : (place g).shelf ≠ j := fun e => by rw [e,hb] at hc'; cases hc'; rw [kind] at kc'; cases kc'
        unfold Place.Lt at lt; omega
      · rcases h.first p mp d ask hard served y lazyY out offer with ⟨x,mx,offx,order⟩ | ⟨s,q,mq,hit,back⟩
        · refine .inr ⟨x,mx,offx,?_,order⟩
          have late : ¬(place x).unit < done.length := fun l => by
            obtain ⟨v,mv,c,mc,_,rx⟩ := h.source x mx
            obtain ⟨z,row,hit⟩ := offx.answers
            exact open_ ⟨x,(so x).mpr (.inr ((kept eq ⟨v,mv,c,mc,rx,.inr mx⟩).1.mpr l)),z,row,hit⟩
          rcases order with ⟨_,o⟩ | ⟨s,o⟩
          · simp only [Sooner,Place.Lt] at o; omega
          · have := upTo.resolve_left s
            simp only [Sooner,Place.Lt,Place.group] at o
            split at o <;> split at o <;> (try split at o) <;> (try split at o) <;> omega
        · refine (open_ ?_).elim
          obtain ⟨v,mv,c,mc,_,rq⟩ := h.source q mq
          have := upTo.resolve_left s
          exact ⟨q,(so q).mpr (.inr ((kept eq ⟨v,mv,c,mc,rq,.inr mq⟩).1.mpr (by omega))),hit⟩
    -- The shelf of a provider in this unit.
    have shelfOf (x : Object) (mx : x ∈ xs) (ux : (place x).unit = done.length) : ∃ c, u[(place x).shelf]? = some c ∧ x ∈ c.rows ∧
        c.rows[(place x).row]? = some x := by
      obtain ⟨v,c,hv,hc,rx,at_⟩ := where_ h (.inl (h.source x mx))
      rw [ux,hu] at hv
      cases hv
      exact ⟨c,hc,rx,at_⟩
    have serves {p : Object} (mp : p ∈ reg ++ xs) {d : Demand} (ask : d ∈ demands .gnu [p]) {o : Object}
        (hit : ∃ x ∈ o.defs, Answers d x) : Offers .gnu d o := by
      obtain ⟨x,row,hit⟩ := hit
      exact ⟨.inl (by decide),x,row,hit,.inl (h.plain p mp d ask)⟩
    constructor
    · intro b mb kind p mp row d ask hard open_ y my out offer
      obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp mb
      have hb := List.getElem?_eq_some_iff.mpr ⟨hj,ej⟩
      have mp' : p ∈ reg ++ xs := by simp [mp]
      obtain ⟨p1,p2,_⟩ := at_place h hu hb row
      obtain ⟨y1,y2,_⟩ := at_place h hu hb my
      rcases common p mp' (.inr (by omega)) d ask hard open_ j b hb kind y my out offer with
        ⟨g,c,hc,rg,kc,lt,hit⟩ | ⟨x,mx,offx,ux,order⟩
      · exact .inl ⟨j,b,_,c,hb,row,hc,by omega,kc,g,rg,hit⟩
      · have notStart : p ∉ start := fun s => h.distinct.2 p s
          (List.mem_flatMap.mpr ⟨b,List.mem_flatten.mpr ⟨u,um,mb⟩,row⟩)
        obtain ⟨_,o⟩ := order.resolve_left fun s => notStart s.1
        obtain ⟨c,hc,rx,_⟩ := shelfOf x mx ux
        have same : (place x).shelf = j := by
          simp only [Sooner,Place.Lt,Place.group,ux,p1,p2,y1,y2,ite_true,Nat.le_refl] at o
          split at o <;> omega
        rw [same,hb] at hc
        cases hc
        exact (out (h.lone u um b mb kind p mp' d ask y my offer x rx offx ▸ mx)).elim
    · intro p hp d ask hard open_ j b hb kind notMine y my out offer
      obtain ⟨y1,y2,y3⟩ := at_place h hu hb my
      -- In front in the same archive.
      have front {x} (mx : x ∈ xs) (offx : Offers .gnu d x) (ux : (place x).unit = done.length) (sx : (place x).shelf = j)
          (lt : (place x).row < (place y).row) : ∃ o ∈ xs, Offers .gnu d o ∧ [o,y].Sublist b.rows := by
        obtain ⟨c,hc,_,at_⟩ := shelfOf x mx ux
        rw [sx,hb] at hc
        cases hc
        exact ⟨x,mx,offx,sub_of_lt at_ y3 lt⟩
      rcases hp with hp | ⟨i,e,he,row,w⟩
      · have mp : p ∈ reg ++ xs := by
          rcases (so p).mp hp with m | ⟨v,mv,c,mc,rp,k | k⟩
          · exact List.mem_append_left _ ((h.named p).mpr (.inl m))
          · exact List.mem_append_left _ ((h.named p).mpr (.inr ⟨v,by rw [eq]; simp [mv],c,mc,k,rp⟩))
          · simp [k]
        have before : p ∈ start ∨ (place p).unit < done.length := by
          by_cases s : p ∈ start
          · exact .inl s
          · exact .inr ((kept eq (rowOf mp s)).1.mp (((so p).mp hp).resolve_left s))
        rcases common p mp (before.imp id (by omega)) d ask hard open_ j b hb kind y my out offer with
          ⟨g,c,hc,rg,kc,lt,hit⟩ | ⟨x,mx,offx,ux,order⟩
        · exact .inr (.inl ⟨_,c,hc,.inl ⟨hp,lt⟩,g,rg,serves mp ask hit,.inl kc⟩)
        · obtain ⟨c,hc,rx,_⟩ := shelfOf x mx ux
          have lt : (place x).shelf < j ∨ ((place x).shelf = j ∧ (place x).row < (place y).row) := by
            rcases order with ⟨_,o⟩ | ⟨s,o⟩
            · simp only [Sooner,Place.Lt] at o; omega
            · have := before.resolve_left s
              simp only [Sooner,Place.Lt,Place.group] at o
              split at o <;> split at o <;> (try split at o) <;> (try split at o) <;> omega
          rcases lt with lt | ⟨sx,lt⟩
          · exact .inr (.inl ⟨_,c,hc,.inl ⟨hp,lt⟩,x,rx,offx,.inr mx⟩)
          · exact .inr (.inr (front mx offx ux sx lt))
      · have me := List.mem_of_getElem? he
        have mp : p ∈ reg ++ xs := by
          rcases w with k | k
          · exact List.mem_append_left _ ((h.named p).mpr (.inr ⟨u,um,e,me,k,row⟩))
          · simp [k]
        have notStart : p ∉ start := fun s => h.distinct.2 p s
          (List.mem_flatMap.mpr ⟨e,List.mem_flatten.mpr ⟨u,um,me⟩,row⟩)
        obtain ⟨p1,p2,_⟩ := at_place h hu he row
        have other : i ≠ j := fun s => by subst s; rw [hb] at he; cases he; exact notMine row
        rcases common p mp (.inr (by omega)) d ask hard open_ j b hb kind y my out offer with
          ⟨g,c,hc,rg,kc,lt,hit⟩ | ⟨x,mx,offx,ux,order⟩
        · by_cases le : (place g).shelf ≤ i
          · exact .inl ⟨i,e,_,c,he,row,hc,le,kc,g,rg,hit⟩
          · exact .inr (.inl ⟨_,c,hc,.inr ⟨i,e,he,row,by split <;> omega⟩,g,rg,serves mp ask hit,.inl kc⟩)
        · obtain ⟨_,o⟩ := order.resolve_left fun s => notStart s.1
          obtain ⟨c,hc,rx,_⟩ := shelfOf x mx ux
          have cases_ : (if i < j then i ≤ (place x).shelf ∧ (place x).shelf < j else i ≤ (place x).shelf ∨ (place x).shelf < j) ∨
              ((place x).shelf = j ∧ (place x).row < (place y).row) := by
            simp only [Sooner,Place.Lt,Place.group,ux,p1,p2,y1,y2,ite_true] at o
            split at o <;> split at o <;> split <;> omega
          rcases cases_ with bet | ⟨sx,lt⟩
          · exact .inr (.inl ⟨_,c,hc,.inr ⟨i,e,he,row,bet⟩,x,rx,offx,.inr mx⟩)
          · exact .inr (.inr (front mx offx ux sx lt))

#print axioms Uncontested.agrees
end
end LinkResolve
