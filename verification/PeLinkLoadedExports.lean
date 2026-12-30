import PeLinkLoaded
import PeLinkTablesExports

/-! The export directory, read by the proofs about table writers and by the claim. See PeLinkLoaded. -/
namespace PeLink
open CoreLink Relr

section
variable {b : ByteArray} {v : View}

private theorem mapM_all {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, xs.length = ys.length → (∀ (k : Nat) x y, xs[k]? = some x → ys[k]? = some y → f x = .ok y) →
    xs.mapM f = .ok ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, len, each => by
    rw [List.mapM_cons,each 0 x y rfl rfl,mapM_all (by simpa using len) fun k x y hx hy => each (k+1) x y (by simpa using hx) (by simpa using hy)]
    rfl

private theorem rows_all {β : Type} {read : Nat → Result β} {stride a : Nat} {ys : List β} (each : ∀ (k : Nat) y, ys[k]? = some y → read (a+stride*k) = .ok y) :
    Tables.Memory.rows read stride a ys.length = .ok ys := by
  refine mapM_all (by simp) fun k x y hx hy => ?_
  have lt := (List.getElem?_eq_some_iff.mp hy).1
  rw [List.getElem?_range' lt] at hx
  cases hx
  exact each k y hy

private theorem ordered_of {α : Type} {test : α → α → Bool} {before : α → α → Prop} (same : ∀ x y, before x y → test x y = true) : ∀ {l : List α}, Ascending before l → Tables.ordered test l = true
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, ⟨h,more⟩ => by simp only [Tables.ordered,same x y h,ordered_of same more,Bool.and_self]

/-- What the table's reader makes of an entry of the address table. -/
private theorem target_loads (h : Sound b v) {d : Nat × Nat} {a : Nat} {t : ExportTarget} (l : Leads (v.mapped b) d a (some t)) :
    (v.mapped b).number a 4 ≠ 0 ∧ (v.loads b).exportTarget d.1 d.2 ((v.mapped b).number a 4) = .ok t := by
  obtain ⟨_,says⟩ := l
  unfold Tables.Memory.exportTarget
  cases t with
  | address r =>
    obtain ⟨rfl,some_,out,_⟩ := says
    exact ⟨some_,by rw [ite_eq_right out]⟩
  | forward s =>
    obtain ⟨inside,some_,text,_⟩ := says
    exact ⟨some_,by rw [ite_eq_left inside,loads_text h text]; rfl⟩

private theorem used_places (h : Sound b v) {d : Nat × Nat} {base : Nat} {groups : Array (List String)} {names : List (String × Nat)} :
    ∀ {targets : List (Option ExportTarget)} {a n : Nat}, (∀ (k : Nat) t, targets[k]? = some t → Leads (v.mapped b) d (a+4*k) t) →
      (∀ i, n ≤ i → i < n+targets.length → groups.getD i [] = (names.filter (·.2 == i)).map (·.1)) →
      (((targets.zipIdx.map fun p => (v.mapped b).number (a+4*p.2) 4).zipIdx n).filter (·.1 ≠ 0)).mapM (fun (rva,i) => do
        return (⟨base+i,groups.getD i [],← (v.loads b).exportTarget d.1 d.2 rva⟩ : Export)) =
      .ok ((targets.zipIdx n).filterMap fun (t,i) => t.map fun t => { ordinal := base+i, names := (names.filter (·.2 == i)).map (·.1), target := t })
  | [], _, _, _, _ => rfl
  | t :: ts, a, n, leads_, named => by
    have first := leads_ 0 t rfl
    rw [Nat.mul_zero,Nat.add_zero] at first
    have rest := used_places h (base := base) (groups := groups) (names := names) (targets := ts) (a := a+4) (n := n+1)
      (fun k t at_ => by have := leads_ (k+1) t (by simpa using at_); rwa [show a+4+4*k = a+4*(k+1) by omega])
      (fun i low high => named i (by omega) (by simp; omega))
    have shift : (ts.zipIdx 1).map (fun p => (v.mapped b).number (a+4*p.2) 4) = ts.zipIdx.map fun p => (v.mapped b).number (a+4+4*p.2) 4 := by
      rw [List.zipIdx_succ,List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp]
      congr 1; omega
    simp only [List.zipIdx_cons,List.map_cons,Nat.mul_zero,Nat.add_zero,Nat.zero_add,shift]
    cases t with
    | none =>
      have zero : (v.mapped b).number a 4 = 0 := first.2
      rw [List.filter_cons_of_neg (by simp [zero]),rest]
      rfl
    | some t =>
      obtain ⟨some_,target⟩ := target_loads h first
      rw [List.filter_cons_of_pos (by simp [some_]),List.mapM_cons,rest]
      simp only [target,named n (Nat.le_refl n) (by simp),bind,Except.bind,pure,Except.pure,List.filterMap_cons,Option.map_some]

/-- **Both readers find the same exports.** -/
theorem loads_exports (h : Sound b v) {name : String} (some_ : v.exportName = some name) :
    (v.loads b).exports (v.directory 0).1 (v.directory 0).2 = .ok ⟨name,v.exports.toList⟩ := by
  have all := h.exports
  unfold Exports at all
  rw [some_] at all
  obtain ⟨_,targets,names,row,title,addresses,titles,sorted,used,_,joined⟩ := all
  generalize v.directory 0 = d at *
  have field (off : Nat) (le : off+4 ≤ 40) := loads_number h (covers_part row.1 (c := d.1+off) (k := 4) (by omega) (by omega))
  obtain ⟨last,_,leads_⟩ := addresses.at
  obtain ⟨last',_,titled_⟩ := titles.at
  have count : targets.length = (v.mapped b).number (d.1+20) 4 := by omega
  have count' : names.length = (v.mapped b).number (d.1+24) 4 := by omega
  have functions : Tables.Memory.rows ((v.loads b).number · 4) 4 ((v.mapped b).number (d.1+28) 4) targets.length =
      .ok (targets.zipIdx.map fun p => (v.mapped b).number ((v.mapped b).number (d.1+28) 4+4*p.2) 4) := by
    have := rows_all (read := ((v.loads b).number · 4)) (stride := 4) (a := (v.mapped b).number (d.1+28) 4)
      (ys := targets.zipIdx.map fun p => (v.mapped b).number ((v.mapped b).number (d.1+28) 4+4*p.2) 4) fun k y at_ => by
        rw [List.getElem?_map] at at_
        obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp at_
        rw [List.getElem?_zipIdx] at hp
        obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp hp
        rw [loads_number h (leads_ k t ht).1]
        simp
    simpa using this
  have called : Tables.Memory.rows (fun p => do (v.loads b).text (← (v.loads b).number p 4)) 4 ((v.mapped b).number (d.1+32) 4) names.length = .ok (names.map (·.1)) := by
    have := rows_all (read := fun p => do (v.loads b).text (← (v.loads b).number p 4)) (stride := 4) (a := (v.mapped b).number (d.1+32) 4) (ys := names.map (·.1)) fun k y at_ => by
      rw [List.getElem?_map] at at_
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp at_
      obtain ⟨covers,text,_⟩ := titled_ k p hp
      rw [loads_number h covers]
      exact loads_text h text
    simpa using this
  have places : Tables.Memory.rows ((v.loads b).number · 2) 2 ((v.mapped b).number (d.1+36) 4) names.length = .ok (names.map (·.2)) := by
    have := rows_all (read := ((v.loads b).number · 2)) (stride := 2) (a := (v.mapped b).number (d.1+36) 4) (ys := names.map (·.2)) fun k y at_ => by
      rw [List.getElem?_map] at at_
      obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp at_
      obtain ⟨_,_,covers,is⟩ := titled_ k p hp
      rw [show (v.mapped b).number (d.1+36) 4+((v.mapped b).number (d.1+32) 4+4*k-(v.mapped b).number (d.1+32) 4)/2 = (v.mapped b).number (d.1+36) 4+2*k by omega] at covers is
      rw [loads_number h covers,is]
    simpa using this
  have rising : Tables.ordered (fun x y => decide (x < y)) (names.map (·.1)) = true := by
    have : ∀ {l : List (String × Nat)}, Ascending (fun p q => p.1 < q.1) l → Ascending (fun x y : String => x < y) (l.map (·.1)) := by
      intro l
      induction l with
      | nil => exact id
      | cons x l ih =>
        cases l with
        | nil => exact id
        | cons y l => exact fun a => ⟨a.1,ih a.2⟩
    exact ordered_of (fun x y lt => by simpa using lt) (this sorted)
  have low : (names.map (·.2)).all (· < targets.length) = true := by
    refine List.all_eq_true.mpr fun i mem => ?_
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    have := used p hp
    rcases Nat.lt_or_ge p.2 targets.length with lt | ge
    · exact decide_eq_true lt
    · have none_ : targets.toArray[p.2]? = none := by simpa using ge
      rw [none_] at this
      cases this
  have zipped : (names.map (·.1)).zip (names.map (·.2)) = names := by rw [List.zip_map']; simp
  have joined_ := used_places h (d := d) (base := (v.mapped b).number (d.1+16) 4) (groups := Tables.grouped targets.length names) (names := names) (targets := targets)
    (a := (v.mapped b).number (d.1+28) 4) (n := 0) leads_ fun i _ lt => by
      rw [Tables.grouped_get _ _ _ (by omega)]
      congr 1
  simp only [bind,Except.bind] at called
  unfold Tables.Memory.exports
  simp only [field 12 (by omega),field 16 (by omega),field 20 (by omega),field 24 (by omega),field 28 (by omega),field 32 (by omega),field 36 (by omega),
    loads_text h title,← count,← count',functions,called,places,rising,low,require,ite_true,zipped,bind,Except.bind,pure,Except.pure] at joined_ ⊢
  rw [joined_,joined]
  rfl

end
#print axioms loads_exports
end PeLink
