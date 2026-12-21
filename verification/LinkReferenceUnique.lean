import LinkReferencePublished

/-! The runtime index treats a second hit as ambiguous. A selected
global in the reference image must occur at exactly one position.
This does not impose any uniqueness condition on local names. -/
namespace LinkReference
open LinkObjects LinkLayout LinkPlan LinkResolve Relr.Elf
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {r : Request} {j : Job} {out : ByteArray}

private theorem distinct (xs : List Symbol) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem SectionOf.unique {id i k : Nat} (file : Executable j out)
    (left : SectionOf j id i) (right : SectionOf j id k) : i = k := by
  have h := of_decide_eq_true ((Bool.and_eq_true _ _).mp file.2.placed).1
  change ((layout j).map Base.id).Nodup at h
  rw [layout,List.map_append,List.map_map,Job.absoluteBases,List.map_map] at h
  change (((slots j).map fun s => s.part.block.id) ++ j.absoluteIds.map (fun n => n)).Nodup at h
  rw [show (fun n : Nat => n) = _root_.id from rfl,List.map_id] at h
  obtain ⟨slots,_,separate⟩ := List.nodup_append.mp h
  rcases left with ⟨m,rfl⟩ | ⟨a,x,rfl⟩ <;> rcases right with ⟨n,rfl⟩ | ⟨b,y,rfl⟩
  · rfl
  · exact False.elim (separate _ (List.mem_of_getElem? y) _ m rfl)
  · exact False.elim (separate _ (List.mem_of_getElem? x) _ n rfl)
  · exact congrArg Nat.succ ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp x).choose
      slots).mp (x.trans y.symm))

private theorem info {a b : Objects.Symbol} {d : Defn}
    (left : Details j d a) (right : Details j d b) : a.info = b.info := by
  obtain ⟨_,_,weak,_,_,ty,binding,_⟩ := left
  obtain ⟨_,_,weak',_,_,ty',binding',_⟩ := right
  have same : a.binding = 2 ↔ b.binding = 2 := by rw [← beq_iff_eq,weak,← weak',beq_iff_eq]
  unfold Objects.Symbol.binding at binding binding' same
  unfold Objects.Symbol.kind at ty ty'
  omega

theorem labels_unique (ok : prepare r = .ok j) (file : Executable j out)
    {x y : Symbol} (left : x ∈ globalRows j) (right : y ∈ globalRows j) (name : x.name = y.name) :
    x = y := by
  have facts (s : Symbol) (m : s ∈ globalRows j) : Published j s.decoded := by
    obtain ⟨label,global⟩ := List.mem_filter.mp (List.mem_eraseDups.mp m)
    apply published_label ok file label
    change s.info / 16 ≠ 0
    simp at global
    omega
  obtain ⟨d,win,one⟩ := facts _ left
  obtain ⟨e,win',two⟩ := facts _ right
  change lookup _ (key x.name) = some d at win
  change lookup _ (key y.name) = some e at win'
  rw [name,win'] at win
  cases win
  have same : x.info = y.info := info one two
  have sect : x.shndx = y.shndx := SectionOf.unique file one.2.2.2.2.2.2.2 two.2.2.2.2.2.2.2
  have addr : x.value = y.value := one.1.trans two.1.symm
  have size : x.size = y.size := one.2.1.trans two.2.1.symm
  have other : x.other = y.other := by
    rw [label_other (List.mem_filter.mp (List.mem_eraseDups.mp left)).1,
      label_other (List.mem_filter.mp (List.mem_eraseDups.mp right)).1,name,same]
  cases x; cases y
  congr 1 <;> assumption

private theorem in_globals {i : Nat} {sym : Objects.Symbol}
    (row : (outputTables j).decoded.symbols[i]? = some sym) (first : (outputTables j).firstGlobal ≤ i) :
    ∃ s, (globalRows j)[i-(outputTables j).firstGlobal]? = some s ∧ s.decoded = sym := by
  simp only [OutputTables.decoded,List.getElem?_toArray,List.getElem?_map,
    Option.map_eq_some_iff] at row
  obtain ⟨s,atRow,rfl⟩ := row
  cases i with
  | zero => simp [outputTables] at first
  | succ i =>
    have ge : (localRows j).length ≤ i := Nat.le_of_succ_le_succ first
    refine ⟨s,?_,rfl⟩
    change (localRows j ++ globalRows j)[i]? = _ at atRow
    rw [List.getElem?_append_right ge] at atRow
    simpa only [outputTables,Nat.succ_sub_succ_eq_sub] using atRow

theorem global_unique (ok : prepare r = .ok j) (file : Executable j out)
    {i k : Nat} {a b : Objects.Symbol}
    (one : (outputTables j).decoded.symbols[i]? = some a) (fi : (outputTables j).firstGlobal ≤ i)
    (two : (outputTables j).decoded.symbols[k]? = some b) (fk : (outputTables j).firstGlobal ≤ k)
    (eq : a.name = b.name) : i = k ∧ a = b := by
  obtain ⟨x,p,rfl⟩ := in_globals one fi
  obtain ⟨y,q,rfl⟩ := in_globals two fk
  have same := labels_unique ok file (List.mem_of_getElem? p) (List.mem_of_getElem? q) eq
  subst y
  have indices := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp p).choose
    (distinct _)).mp (p.trans q.symm)
  exact ⟨by omega,rfl⟩

end LinkReference
