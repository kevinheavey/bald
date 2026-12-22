import LinkObjects

/-! Selection from archive declarations agrees with selection after
loading sections. Each chosen file is decoded by the full reader. -/
namespace LinkObjects
open LinkResolve Relr.Elf Relr.Elf.Objects
set_option maxRecDepth 4096

theorem bind_read {α β : Type} {x : ResultOf α} {f : α → ResultOf β} {y : β}
    (ok : (x >>= f) = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => contradiction
  | ok a => exact ⟨a,rfl,ok⟩

/-- Both readers recover the same declarations and absolute symbols.
An unextracted member contributes no parts. -/
theorem input_facts {live mode idx b u} (ok : inputUnit live mode (idx,b) = .ok u) :
    ∃ f md, readInfoAs 8 1 b = .ok f ∧ catalogue idx b mode f = .ok md ∧
      u.object = md.object ∧ u.absolute = constants idx f ∧
      (live idx → unitFile idx b mode = .ok u) ∧ (live idx = false → u.parts = []) := by
  unfold inputUnit at ok
  dsimp only at ok
  split at ok
  · rename_i active
    have original := ok
    obtain ⟨⟨unit,sizes⟩,read,rest⟩ := bind_read ok
    obtain ⟨_,_,eq⟩ := bind_read rest
    change Except.ok (ε := String) unit = _ at eq
    cases eq
    obtain ⟨f,parsed,rest⟩ := bind_read read
    obtain ⟨md,table,rest⟩ := bind_read rest
    obtain ⟨_,_,h⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨_,_,table⟩ := bind_read table
    obtain ⟨m,info,more⟩ := bind_read table
    obtain ⟨_,_,more⟩ := bind_read more
    obtain ⟨_,_,done⟩ := bind_read more
    cases done
    exact ⟨f,md,parsed,info,rfl,rfl,fun _ => original,by simp [active]⟩
  · rename_i inactive
    obtain ⟨f,parsed,rest⟩ := bind_read ok
    obtain ⟨md,table,eq⟩ := bind_read rest
    cases eq
    exact ⟨f,md,parsed,table,rfl,rfl,by simp [inactive],fun _ => rfl⟩

private theorem same_objects {live mode} {xs : List (Nat × ByteArray)} {rows units}
    (first : (xs.mapM fun (i,b) => indexUnit i b mode) = .ok rows)
    (second : xs.mapM (inputUnit live mode) = .ok units) :
    rows.map UnitFile.object = units.map UnitFile.object := by
  induction xs generalizing rows units with
  | nil => simp [pure,Except.pure] at first second; simp [first,second]
  | cons x xs ih =>
    obtain ⟨idx,b⟩ := x
    rw [List.mapM_cons] at first second
    obtain ⟨row,header,more⟩ := bind_read first
    obtain ⟨rs,tail,eq⟩ := bind_read more
    cases eq
    obtain ⟨u,read,rest⟩ := bind_read second
    obtain ⟨us,remaining,eq⟩ := bind_read rest
    cases eq
    obtain ⟨f,md,file,info,obj,_⟩ := input_facts read
    change indexUnit idx b mode = .ok row at header
    simp only [indexUnit,file,info,Bind.bind,Except.bind,pure,Except.pure,Except.ok.injEq] at header
    subst row
    simp only [List.map_cons,obj,ih tail remaining]

/-- The second pass loads every selected physical slot. Synthetic
assignments have no slot and never demand a payload. -/
theorem loaded_units {reg arc opt mode units} (ok : loadUnits reg arc opt mode = .ok units) :
    ∃ live, (reg ++ arc).indexed.mapM (inputUnit live mode) = .ok units ∧
      ∀ idx, some idx ∈ (select (unitInput reg.length opt mode units)).map Object.fileSlot → live idx = true := by
  unfold loadUnits at ok
  dsimp only at ok
  split at ok
  · exact ⟨fun _ => true,ok,by simp⟩
  obtain ⟨rows,first,second⟩ := bind_read ok
  have same := same_objects first second
  refine ⟨_,second,?_⟩
  intro idx h
  simp only [unitInput,same,List.contains_iff_mem,List.mem_filterMap]
  exact List.mem_map.mp h

/-- The declaration pass used to recognize TLS or compact unwind inputs
chooses the same members as a successful link with those options. -/
theorem indexed_selection {reg arc opt mode rows i parts absolute}
    (index : (reg ++ arc).indexed.mapM (fun (n,b) => indexUnit n b mode) = .ok rows)
    (decoded : decodeWith reg arc opt mode = .ok (i,parts,absolute)) :
    select (unitInput reg.length opt mode rows) = select i := by
  obtain ⟨units,loaded,more⟩ := bind_read decoded
  obtain ⟨_,mapped,_⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  rw [← assembled.1]
  simp only [unitInput,same_objects index mapped]

end LinkObjects
