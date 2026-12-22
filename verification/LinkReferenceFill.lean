import LinkReferenceStartup

/-! Turn script padding intervals into directory writes. Use the output's
own file translation, so automatic and declared headers, runtime images
and repaired images all use the same bytes. -/
namespace LinkReference.ScriptFill
open LinkObjects Packing Relr.Dynamic.Script

def Inside (o : OutputSection) (x : Fill.Span) :=
  o.placed.group.zero = false ∧ o.placed.addr ≤ x.addr ∧ x.addr + x.size ≤ o.placed.stop

instance (o x) : Decidable (Inside o x) := by unfold Inside; infer_instance

def cells (o : OutputSection) (x : Fill.Span) : List Cell :=
  if Inside o x then
    (List.range x.size).map fun i => ⟨o.file+(x.addr-o.placed.addr)+i,1,Fill.byte x.pattern i⟩
  else []

def data (os : List OutputSection) :=
  os.flatMap fun o => o.placed.group.fills.flatMap (cells o)

def padding (os : List OutputSection) (xs : List Slot) (machine : Nat := 62) :=
  let code := if machine == 62 then Startup.padding xs else []
  let extra := data os
  if extra.isEmpty then code else (code ++ extra).mergeSort (fun a b => a.pos ≤ b.pos)

theorem member {os : List OutputSection} {xs : List Slot} {machine : Nat} {c : Cell} :
    c ∈ padding os xs machine ↔
      (machine = 62 ∧ c ∈ Startup.padding xs) ∨ c ∈ data os := by
  unfold padding
  dsimp only
  split
  · rename_i h
    rw [List.isEmpty_iff.mp h]
    split <;> simp_all
  rw [(List.mergeSort_perm ..).mem_iff,List.mem_append]
  split <;> simp_all

theorem written {os : List OutputSection} {o : OutputSection} {x : Fill.Span}
    (row : o ∈ os) (gap : x ∈ o.placed.group.fills) (inside : Inside o x) {i : Nat} (lt : i < x.size) :
    (⟨o.file+(x.addr-o.placed.addr)+i,1,Fill.byte x.pattern i⟩ : Cell) ∈ data os := by
  refine List.mem_flatMap.mpr ⟨o,row,List.mem_flatMap.mpr ⟨x,gap,?_⟩⟩
  rw [cells,ite_eq_left inside]
  exact List.mem_map_of_mem (List.mem_range.mpr lt)

theorem source {os : List OutputSection} {c : Cell} (m : c ∈ data os) :
    ∃ o ∈ os, ∃ x ∈ o.placed.group.fills, Inside o x ∧ ∃ i < x.size,
      c = ⟨o.file+(x.addr-o.placed.addr)+i,1,Fill.byte x.pattern i⟩ := by
  obtain ⟨o,row,h⟩ := List.mem_flatMap.mp m
  obtain ⟨x,gap,h⟩ := List.mem_flatMap.mp h
  rw [cells] at h
  split at h
  · obtain ⟨i,lt,rfl⟩ := List.mem_map.mp h
    exact ⟨o,row,x,gap,by assumption,i,List.mem_range.mp lt,rfl⟩
  contradiction

/-- Validate the new writes against the input layout before constructing
a file. With no script fills the startup proof already gives separation. -/
def Ready (j : Job) :=
  (∀ o ∈ outputs j, ∀ x ∈ o.placed.group.fills, Inside o x) ∧
  ((data (outputs j)).isEmpty = false →
    let cs := padding (outputs j) (slots j)
    Cell.ready (fileEnd j) (beginAt j) cs = true ∧
    ∀ c ∈ cs, ∀ s ∈ slots j, s.fileStop ≤ c.pos ∨ c.stop ≤ s.file)

instance (j) : Decidable (Ready j) := by unfold Ready; infer_instance

end LinkReference.ScriptFill
