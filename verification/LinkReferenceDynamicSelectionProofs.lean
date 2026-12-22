import LinkReferenceDynamicSelection
import LinkReferenceDynamicTlsConsumer

/-! Each retained DSO has a witness in the scope at its position.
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

theorem strongKeys_iff (o : Relr.Dynamic.Mixed.Image) (k : Key) :
    k ∈ strongKeys o ↔ ∃ s ∈ Relr.Dynamic.symbolsOf o.src o.dir o.ver o.raw,
      s.defined = false ∧ s.weak = false ∧ s.bindLocal = false ∧ (s.name,s.versionName) = k := by
  simp [strongKeys,and_assoc]

/-- With no outstanding regular import, retaining an as-needed DSO
requires a strong demand from an earlier survivor and no pre-existing
dependency edge. A discarded file cannot supply that witness. -/
theorem indirect (pre : List Library) (d : Library)
    (needed : d.asNeeded = true) (fresh : d.soname ∉ (selected pre).map Library.soname)
    (unused : ∀ k ∈ d.provides, k ∉ d.prior.definitions →
      (∀ p ∈ selected pre, k ∉ p.provides) → k ∉ d.prior.requests) :
    selected (pre ++ [d]) = selected pre ++ [d] ↔
      d.order = .gnu ∧ (∀ p ∈ selected pre, d.soname ∉ p.needed) ∧
      ∃ p ∈ selected pre, ∃ k ∈ p.demands, k ∈ d.provides ∧
        k ∉ d.prior.definitions ∧ ∀ q ∈ selected pre, k ∉ q.provides := by
  rw [admitted,and_iff_right fresh]
  constructor
  · rintro (h|⟨k,hk,h,localMiss,miss⟩)
    · simp [needed] at h
    obtain ⟨order,edges,p,hp,dem⟩ := h.resolve_left (unused k hk localMiss miss)
    exact ⟨order,edges,p,hp,k,dem,hk,localMiss,miss⟩
  · rintro ⟨order,edges,p,hp,k,dem,hk,localMiss,miss⟩
    exact .inr ⟨k,hk,.inr ⟨order,edges,p,hp,dem⟩,localMiss,miss⟩

theorem published {j : Job} {b : ByteArray} {x : Inputs} {ds : List Library}
    (c : Certificate j b) (run : x.selection = some ds) (accepted : check x j.needed = .ok ()) :
    c.obj.dir.needed = (selected ds).map Library.soname ∧
    c.obj.dir.needed.Nodup ∧ c.obj.dir.needed.Sublist (ds.map Library.soname) := by
  have eq : j.needed = (selected ds).map Library.soname := by
    simpa [check,Relr.Elf.need,Matches,run] using accepted
  have names : c.obj.dir.needed = j.needed := c.published.2.1
  rw [names,eq]
  exact ⟨rfl,unique ds,(ordered ds).map Library.soname⟩

/-- Unversioned TLS keys come exactly from decoded definitions. -/
theorem offeredTLS (m : Relr.Dynamic.Tls.Module) (k : Key) :
    k ∈ tlsKeys m ↔ k.2 = none ∧ ∃ s ∈ m.defs, s.name = k.1 := by
  simp only [tlsKeys,List.mem_map]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ⟨rfl,s,hs,rfl⟩
  rintro ⟨v,s,hs,name⟩
  exact ⟨s,hs,Prod.ext name v.symm⟩

/-- A PIE adds its system ABI dependencies and a GD use adds the
loader. Between them the consumer emits exactly the retained providers. -/
theorem publishedTLS {y : TlsUse.Image} {b : ByteArray} {x : Inputs} {ds : List Library}
    (c : TlsUse.Certificate y b) (run : x.selection = some ds)
    (accepted : check x (y.direct) = .ok ()) :
    let retained := (selected ds).map Library.soname
    let abi := y.job.imports.filter fun i =>
      i.kind != 6 && i != TlsUse.service && !i.provider.isEmpty && !retained.contains i.provider
    c.obj.dir.needed = (abi.map Import.provider).eraseDups ++ retained ++
      (if y.job.imports.contains TlsUse.service then [TlsUse.loader] else []) ∧
    retained.Nodup ∧ retained.Sublist (ds.map Library.soname) := by
  have eq : y.direct = (selected ds).map Library.soname := by
    simpa [check,Relr.Elf.need,Matches,run] using accepted
  obtain ⟨_,names,_,_,_,actual,_⟩ := c.published
  refine ⟨?_,unique ds,(ordered ds).map Library.soname⟩
  rw [names,actual,TlsUse.needed,eq]

end LinkReference.Dynamic.Selection
