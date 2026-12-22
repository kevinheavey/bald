import PeLinkImage

/-! The export directory, and how the loader searches it. -/
namespace PeLink
open CoreLink Relr

/-- An entry of the address table. An address inside the export directory
is that of a string naming another DLL's export. -/
def Leads (m : Mapped) (d : Nat × Nat) (a : Nat) (t : Option ExportTarget) : Prop :=
  m.Covers a 4 ∧ match t with
  | none => m.number a 4 = 0
  | some (.address r) => r = m.number a 4 ∧ r ≠ 0 ∧ ¬(d.1 ≤ r ∧ r < d.1+d.2) ∧ m.Covers r 1
  | some (.forward s) => (d.1 ≤ m.number a 4 ∧ m.number a 4 < d.1+d.2) ∧ m.number a 4 ≠ 0 ∧
      m.Text (m.number a 4) s ∧ '.' ∈ s.toList

def leads (m : Mapped) (d : Nat × Nat) (a : Nat) : Result {t // Leads m d a t} := do
  let covered ← rule (m.Covers a 4) "the export address table leaves its section"
  let r := m.number a 4
  if zero : r = 0 then return ⟨none,covered.down,zero⟩
  else if inside : d.1 ≤ r ∧ r < d.1+d.2 then
    let ⟨s,hs⟩ ← m.text r "a forwarded export"
    let dot ← rule ('.' ∈ s.toList) "a forwarded export names no DLL"
    return ⟨some (.forward s),covered.down,inside,zero,hs,dot.down⟩
  else
    let ok ← rule (m.Covers r 1) "an exported address is outside every section"
    return ⟨some (.address r),covered.down,rfl,zero,inside,ok.down⟩

/-- Row `a` of the name table, and the same row of the table that gives
each name's place in the address table. -/
def Titled (m : Mapped) (names places : Nat) (a : Nat) (p : String × Nat) : Prop :=
  m.Covers a 4 ∧ m.Text (m.number a 4) p.1 ∧
    m.Covers (places+(a-names)/2) 2 ∧ p.2 = m.number (places+(a-names)/2) 2

def titled (m : Mapped) (names places : Nat) (a : Nat) : Result {p // Titled m names places a p} := do
  let row ← rule (m.Covers a 4) "the export name table leaves its section"
  let ⟨s,hs⟩ ← m.text (m.number a 4) "an export name"
  let place ← rule (m.Covers (places+(a-names)/2) 2) "the export ordinal table leaves its section"
  return ⟨(s,_),row.down,hs,place.down,rfl⟩

/-- Join the tables: one export for each place in use. -/
def exportsOf (base : Nat) (targets : List (Option ExportTarget)) (names : List (String × Nat)) : List Export :=
  targets.zipIdx.filterMap fun (t,i) => t.map fun t =>
    { ordinal := base+i, names := (names.filter (·.2 == i)).map (·.1), target := t }

/-- The names of each place, collected in one pass. -/
private def buckets (n : Nat) (names : List (String × Nat)) : Array (List String) :=
  names.foldr (fun p a => a.modify p.2 (p.1 :: ·)) (Array.replicate n [])

private theorem buckets_get (n : Nat) (names : List (String × Nat)) (i : Nat) :
    (buckets n names)[i]? = if i < n then some ((names.filter (·.2 == i)).map (·.1)) else none := by
  induction names with
  | nil => simp [buckets,Array.getElem?_replicate]
  | cons p rest ih =>
    have step : buckets n (p :: rest) = (buckets n rest).modify p.2 (p.1 :: ·) := rfl
    rw [step,Array.getElem?_modify,ih]
    by_cases h : p.2 = i <;> by_cases k : i < n <;> simp [h,k]

private def exportsQuick (base : Nat) (targets : List (Option ExportTarget)) (names : List (String × Nat)) :
    List Export :=
  let table := buckets targets.length names
  targets.zipIdx.filterMap fun (t,i) => t.map fun t =>
    { ordinal := base+i, names := table[i]?.getD [], target := t }

private theorem filterMap_same {f g : α → Option β} :
    {l : List α} → (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons,List.filterMap_cons,h x List.mem_cons_self,
      filterMap_same fun y hy => h y (List.mem_cons_of_mem _ hy)]

@[csimp] private theorem exports_quick : exportsOf = exportsQuick := by
  funext base targets names
  unfold exportsOf exportsQuick
  apply filterMap_same
  intro ⟨t,i⟩ h
  have low : i < targets.length := by simpa using (List.mem_zipIdx h).2.1
  simp [buckets_get,low]

/-- The export directory at `d`. Names are in byte order without
repetition, because the loader uses a binary search. -/
structure Exported (m : Mapped) (d : Nat × Nat) (name : String) (xs : List Export)
    (targets : List (Option ExportTarget)) (names : List (String × Nat)) : Prop where
  row : m.Covers d.1 40 ∧ 40 ≤ d.2
  title : m.Text (m.number (d.1+12) 4) name
  addresses : Rows (Leads m d) (· = m.number (d.1+28) 4+4*m.number (d.1+20) 4) 4 (m.number (d.1+28) 4) targets
  titles : Rows (Titled m (m.number (d.1+32) 4) (m.number (d.1+36) 4))
    (· = m.number (d.1+32) 4+4*m.number (d.1+24) 4) 4 (m.number (d.1+32) 4) names
  sorted : Ascending (fun p q : String × Nat => p.1 < q.1) names
  /-- No name leads to an unused place. -/
  used : ∀ p ∈ names, (targets.toArray[p.2]?.join).isSome
  ordinals : m.number (d.1+16) 4+m.number (d.1+20) 4 ≤ 65536
  joined : xs = exportsOf (m.number (d.1+16) 4) targets names

def Exports (m : Mapped) (v : View) : Prop :=
  match v.exportName with
  | none => v.directory 0 = (0,0) ∧ v.exports.toList = []
  | some name => v.directory 0 ≠ (0,0) ∧ ∃ targets names, Exported m (v.directory 0) name v.exports.toList targets names

/-- What the directory at `d` gives a view. -/
def exported (m : Mapped) (d : Nat × Nat) :
    Result {x : String × List Export // ∃ targets names, Exported m d x.1 x.2 targets names} := do
  let row ← rule (m.Covers d.1 40 ∧ 40 ≤ d.2) "the export directory leaves its section"
  let ⟨name,title⟩ ← m.text (m.number (d.1+12) 4) "the name of the DLL"
  let ordinals ← rule (m.number (d.1+16) 4+m.number (d.1+20) 4 ≤ 65536) "too many exports"
  let ⟨targets,ht⟩ ← rows (last := (· = m.number (d.1+28) 4+4*m.number (d.1+20) 4)) 4
    "export address table" (leads m d) 65537 (m.number (d.1+28) 4)
  let ⟨names,hn⟩ ← rows (last := (· = m.number (d.1+32) 4+4*m.number (d.1+24) 4)) 4
    "export name table" (titled m (m.number (d.1+32) 4) (m.number (d.1+36) 4)) (m.file.size+1) (m.number (d.1+32) 4)
  let sorted ← rule (Ascending (fun p q : String × Nat => p.1 < q.1) names) "export names are not sorted"
  let array := targets.toArray
  let used ← rule (∀ p ∈ names, (array[p.2]?.join).isSome) "an export name has no address"
  return ⟨(name,_),targets,names,row.down,title,ht,hn,sorted.down,used.down,ordinals.down,rfl⟩

end PeLink
