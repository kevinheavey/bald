import LinkReferencePacking
import Std.Data.HashMap.Lemmas

/-! Index packable inputs by their complete class. The map is only
used for lookup. Traversing the input list again determines the order
of output sections independently of the map's iteration order. -/
namespace LinkReference.Packing.Buckets
open LinkObjects Std

abbrev Key := List Nat × Nat × Bool × Bool × Bool
abbrev Table := HashMap Key (List Part)

def key (p : Part) : Key :=
  (LinkArrays.canonical p.name,p.flags &&& outputMask,p.zeroFill,p.note,abovePage p)

private theorem matches_key (p q : Part) :
    joins p q = (packable p && packable q && key p == key q) := by
  apply Bool.eq_iff_iff.mpr
  simp [joins,alike,key,and_assoc,and_comm,and_left_comm]

/-- Prepending on the way back preserves the order within each class. -/
def index : List Part → Table
  | [] => ∅
  | p :: ps =>
    let t := index ps
    if packable p then t.insert (key p) (p :: t[key p]?.getD []) else t

private theorem indexed (ps : List Part) {p : Part} (ok : packable p) :
    (index ps)[key p]?.getD [] = ps.filter (joins p) := by
  induction ps with
  | nil => simp [index]
  | cons q qs ih =>
    cases h : packable q with
    | false => simp [index,h,matches_key,ih]
    | true =>
      by_cases same : key p = key q
      · rw [same] at ih
        simp [index,h,matches_key,same,ok,ih]
      · simp [index,h,matches_key,HashMap.getElem?_insert,same,Ne.symm same,ih]

def live (t : Table) (p : Part) := !packable p || t[key p]?.isSome

/-- Each remaining bucket holds exactly its still unconsumed inputs. -/
def Valid (ps : List Part) (t : Table) : Prop :=
  ∀ p, packable p → ∀ xs, t[key p]? = some xs → xs = ps.filter (joins p)

private theorem initial (ps : List Part) : Valid ps (index ps) := by
  intro p ok xs e
  simpa [e] using indexed ps ok

private theorem all_live (ps : List Part) : ps.filter (live (index ps)) = ps := by
  refine List.filter_eq_self.mpr ?_
  intro p m
  cases ok : packable p with
  | false => simp [live,ok]
  | true =>
    have taken : p ∈ (index ps)[key p]?.getD [] := by
      rw [indexed ps ok]
      exact List.mem_filter.mpr ⟨m,by simp [matches_key,ok]⟩
    cases h : (index ps)[key p]? <;> simp [h,live,ok] at taken ⊢

def advance (p : Part) (t : Table) :=
  if packable p then t.erase (key p) else t

private theorem rest {ps : List Part} {t : Table} {p : Part} (h : Valid (p::ps) t) :
    Valid ps (advance p t) := by
  intro q ok xs found
  cases a : packable p with
  | false =>
    simpa [List.filter_cons,matches_key,a] using h q ok xs (by simpa [advance,a] using found)
  | true =>
    by_cases b : key q = key p
    · simp [advance,a,b] at found
    · have e : t[key q]? = some xs := by
        simpa [advance,a,HashMap.getElem?_erase,Ne.symm b] using found
      simpa [List.filter_cons,matches_key,b] using h q ok xs e

private theorem remaining (p : Part) (ps : List Part) (t : Table) :
    ps.filter (live (advance p t)) =
      (ps.filter (live t)).filter fun q => !joins p q := by
  rw [List.filter_filter]
  apply List.filter_congr
  intro q _
  cases a : packable p with
  | false => simp [advance,a,matches_key]
  | true =>
    by_cases b : key p = key q
    · cases c : packable q <;> simp [advance,a,b,live,matches_key,c]
    · apply Bool.eq_iff_iff.mpr
      simp [advance,a,b,live,matches_key,HashMap.getElem?_erase]

private theorem bucket {p : Part} {ps : List Part} {t : Table} {xs : List Part}
    (h : Valid (p :: ps) t) (ok : packable p) (found : t[key p]? = some xs) :
    xs.tail = (ps.filter (live t)).filter (joins p) := by
  rw [h p ok xs found,List.filter_cons_of_pos (by simp [matches_key,ok]),List.tail_cons,
    List.filter_filter]
  apply List.filter_congr
  intro q _
  by_cases b : key p = key q
  · simp [matches_key,ok,live,← b,found]
  · simp [matches_key,b]

private theorem takes {p q : Part} (h : joins p q) : alike p q := by
  simp only [joins,Bool.and_eq_true] at h
  exact h.1.1.1

/-- The first encounter consumes the entire bucket. Subsequent encounters
skip it. Frame records and over-aligned file data stand alone. -/
def drain : (ps : List Part) → (t : Table) → Valid ps t →
    { gs : List Group // gs = gather (ps.filter (live t)) }
  | [], _, _ => ⟨[],by simp [gather]⟩
  | p :: ps, t, h =>
    if ok : packable p then
      match found : t[key p]? with
      | none =>
        let more := drain ps (advance p t) (rest h)
        ⟨more.val,by
          have erased : live (advance p t) = live t := by
            funext q
            unfold live
            by_cases b : key p = key q
            · simp [advance,ok,← b,found]
            · simp only [advance,ok,↓reduceIte,HashMap.getElem?_erase,beq_iff_eq,b]
          rw [more.property,erased,List.filter_cons_of_neg (by simp [live,ok,found])]⟩
      | some xs =>
        let more := drain ps (advance p t) (rest h)
        have same := bucket h ok found
        let g : Group :=
          { first := p, rest := xs.tail, rename := LinkArrays.rename p.name,
            clean := LinkArrays.clean p.name, compatible := by
              intro q m
              rw [same] at m
              exact takes (List.mem_filter.mp m).2 }
        ⟨g :: more.val,by
          rw [List.filter_cons_of_pos (by simp [live,ok,found]),gather,more.property,remaining]
          simp [g,same]⟩
    else
      let more := drain ps (advance p t) (rest h)
      ⟨{first := p,rest := [],compatible := by simp,
         rename := LinkArrays.rename p.name, clean := LinkArrays.clean p.name} :: more.val,by
        have none : joins p = fun _ => false := by
          funext q
          simp [matches_key,ok]
        rw [List.filter_cons_of_pos (by simp [live,ok]),gather,more.property,remaining]
        simp [none]⟩

def sections (ps : List Part) := (drain ps (index ps) (initial ps)).val

theorem equivalent (ps : List Part) : sections ps = gather ps := by
  rw [sections,(drain ps (index ps) (initial ps)).property,all_live]

def sorted (ps : List Part) := (sections (arrangedInputs ps)).mergeSort (fun a b => rank a ≤ rank b)

/-- Keep the simple filter specification for proofs. Compile calls to
the ordinary planner with the extensionally equal indexed version. -/
@[csimp] theorem compiled : ordinary = sorted := by
  funext ps
  rw [sorted,equivalent,ordinary]

end LinkReference.Packing.Buckets
