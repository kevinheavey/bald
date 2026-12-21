import LinkReferenceDynamicSelection

/-! Each retained DSO has a witness in its regular input scope.
Only preceding retained providers can suppress that witness. -/
namespace LinkReference.Dynamic.Selection

theorem append (initial ds : List Library) :
    ∃ tail, ds.foldl keep initial = initial ++ tail ∧ tail.Sublist ds := by
  induction ds generalizing initial with
  | nil => exact ⟨[],by simp,List.Sublist.refl _⟩
  | cons d ds ih =>
    rw [List.foldl_cons]
    obtain ⟨tail,eq,sub⟩ := ih (keep initial d)
    rw [eq]
    unfold keep
    split
    · exact ⟨d::tail,by simp,sub.cons_cons d⟩
    · exact ⟨tail,rfl,sub.cons d⟩

theorem ordered (ds : List Library) : (selected ds).Sublist ds := by
  obtain ⟨tail,eq,sub⟩ := append [] ds
  simpa [selected,eq] using sub

private theorem nodup (initial ds : List Library)
    (uniq : (initial.map Library.soname).Nodup) :
    ((ds.foldl keep initial).map Library.soname).Nodup := by
  induction ds generalizing initial with
  | nil => exact uniq
  | cons d ds ih =>
    rw [List.foldl_cons]
    apply ih
    unfold keep
    split
    · rename_i cause
      simp [List.nodup_append,uniq]
      exact fun a ha eq => cause.1 (List.mem_map.mpr ⟨a,ha,eq⟩)
    · exact uniq

theorem unique (ds : List Library) : ((selected ds).map Library.soname).Nodup :=
  nodup [] ds (by simp)

/-- The next library extends the retained list exactly when it has
a new identity and either a forced edge or an open strong demand. -/
theorem admitted (pre : List Library) (d : Library) :
    selected (pre ++ [d]) = selected pre ++ [d] ↔
      d.soname ∉ (selected pre).map Library.soname ∧ Cause (selected pre) d := by
  simp only [selected,List.foldl_append,List.foldl_cons,List.foldl_nil]
  unfold keep
  split
  · simp_all
  · rename_i skip
    rw [iff_false_intro skip]
    simp

theorem first (pre post : List Library) (d : Library)
    (fresh : d.soname ∉ (selected pre).map Library.soname)
    (last : d.soname ∉ post.map Library.soname) :
    d.soname ∈ (selected (pre ++ d::post)).map Library.soname ↔ Cause (selected pre) d := by
  have next : selected (pre ++ d::post) = post.foldl keep (keep (selected pre) d) := by
    simp [selected]
  rw [next]
  obtain ⟨tail,eq,sub⟩ := append (keep (selected pre) d) post
  have miss : d.soname ∉ tail.map Library.soname := fun h =>
    last ((sub.map Library.soname).subset h)
  rw [eq,List.map_append,List.mem_append]
  by_cases h : Cause (selected pre) d <;> simp [keep,h,fresh,miss]

theorem published {j : Job} {b : ByteArray} {x : Inputs} {ds : List Library}
    (c : Certificate j b) (run : x.selection = some ds) (accepted : check x j.needed = .ok ()) :
    c.obj.dir.needed = (selected ds).map Library.soname ∧
    c.obj.dir.needed.Nodup ∧ c.obj.dir.needed.Sublist (ds.map Library.soname) := by
  have eq : j.needed = (selected ds).map Library.soname := by
    simpa [check,Relr.Elf.need,Matches,run] using accepted
  have names : c.obj.dir.needed = j.needed := c.published.2.1
  rw [names,eq]
  exact ⟨rfl,unique ds,(ordered ds).map Library.soname⟩

end LinkReference.Dynamic.Selection
