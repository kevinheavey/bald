import DriverOpenStatic
import DriverImageFeaturedStores
import DriverScopeDisk
import DriverScopeJoinWriter

/-! Contents.featured on the stripped GNU caller. The front end and the
last header job belong to one Execution. No placement or output bytes
are taken from the reference linker. -/
namespace DriverImageFeatured
open LinkReference.Equivalence LinkRoutes SystemLink.Meaning
open DriverScopeJoin DriverProductionObserve
open DriverProductionRoot (Raw)
open DriverFreshExits (argv)
open DriverPositiveExample
open DriverRouteEvidence.Witness (j1 o1)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Types} {ε G P R D L : Type} {r : Native T ε G P R D L}
  {u : Caller r} {f : DriverProductionRoot.Front T} {t : Calls T} {fs : CoreLink.Files}
  (e : Execution u f t fs)

/-- Observe the feature and other property rows after the GNU reader
and command edits on the bytes supplied to each eager worker. -/
noncomputable def propertiesOf {α : Type} (row : Raw α) :=
  (SystemLink.Finish.edit j1.finish o1 row.path false row.bytes).map
    fun obj => (obj.bytes,obj.features,obj.markers)

theorem inputs (disk : DriverScopeDisk.Reads fs .caller) :
    e.batch.map propertiesOf =
      [.ok (PC.first,0,[]),.ok (LinkShared.second,0,[])] := by
  obtain ⟨len,rows⟩ := DriverProductionRoot.expand_iff.mp e.opened
  obtain ⟨a,x,sa,_,ha⟩ := rows 0 (by decide)
  obtain ⟨b,y,sb,_,hb⟩ := rows 1 (by decide)
  have ea : a = PC.first := Option.some.inj (sa.symm.trans disk.readA)
  have eb : b = LinkShared.second := Option.some.inj (sb.symm.trans disk.readB)
  subst a b
  have batch : e.batch = [⟨"a.o",PC.first,x⟩,⟨"b.o",LinkShared.second,y⟩] := by
    apply List.ext_getElem?
    intro i
    match i with
    | 0 => exact ha
    | 1 => exact hb
    | i+2 => rw [List.getElem?_eq_none (by rw [len]; simp [paths])]; rfl
  rw [batch]
  simp only [List.map_cons,List.map_nil,propertiesOf,PC.edit_a,PC.edit_b]
  rw [← PC.one_is,← LinkShared.Run.two_is]
  kernel_rfl

/-- In particular an explicit zero stack-size row would not suffice:
stack-size and NO_COPY are retained by presence, independently of value. -/
theorem unmarked {p : SystemLink.Plan} (bits : SystemLink.features p = 0)
    (plain : ∀ o ∈ SystemLink.marked p, o.properties = []) :
    SystemLink.properties p = [] := by
  unfold SystemLink.properties
  apply List.filterMap_eq_nil_iff.mpr
  intro k _
  by_cases feature : k ∈ LinkProperty.featureKinds
  · simp [feature,bits]
  generalize SystemLink.marked p = os at plain ⊢
  have absent : os.any (fun o => (o.properties.lookup k).isSome) = false := by
    exact List.any_eq_false.mpr fun o m => by simp [plain o m]
  have value : LinkProperty.value k os = 0 := by
    have fold (f : Nat → Nat → Nat) (init : f 0 0 = 0) :
        os.foldl (fun n o => f n (LinkProperty.word k o)) 0 = 0 := by
      clear absent
      induction os with
      | nil => rfl
      | cons a os ih =>
        rw [List.foldl_cons,LinkProperty.word,plain a List.mem_cons_self]
        change os.foldl _ (f 0 0) = 0
        rw [init]
        exact ih (fun o m => plain o (List.mem_cons_of_mem _ m))
    unfold LinkProperty.value
    simp only [List.contains_iff_mem,feature,ite_false]
    split
    · exact fold max rfl
    · split
      · rfl
      · exact fold (· ||| ·) rfl
  simp [feature,LinkProperty.retain,value,absent]

/-- Link the ordered observations to the selected files, before the
intersection with initial mask 3. Growing the atom list preserves both. -/
theorem mask (disk : DriverScopeDisk.Reads fs .caller) (extra : List SystemLink.Meaning.Section) :
    e.batch.map propertiesOf = PC.program.link.source.files.toList.map
      (fun obj => .ok (obj.bytes,obj.features,obj.markers)) ∧
    SystemLink.features (PC.program.grown extra).plan = 0 ∧
    SystemLink.properties (PC.program.grown extra).plan = [] := by
  have linked : e.batch.map propertiesOf =
      PC.program.link.source.files.toList.map (fun obj => .ok (obj.bytes,obj.features,obj.markers)) := by
    rw [inputs e disk,← PC.one_is,← LinkShared.Run.two_is]
    kernel_rfl
  refine ⟨linked,?_⟩
  have zero := (linked.symm.trans (inputs e disk))
  have words := congrArg (List.map fun x => (x.toOption.map (fun v => v.2.1)).getD 3) zero
  simp only [List.map_map,List.map_cons,List.map_nil,Function.comp_def] at words
  change PC.program.link.source.files.toList.map (·.features) = [0,0] at words
  have bits : SystemLink.features (PC.program.grown extra).plan = 0 := by
    change (PC.program.link.source.files.foldl (fun n obj => n &&& obj.features) 3 |||
      PC.program.options.forced) = 0
    rw [← Array.foldl_toList]
    have forced : PC.program.options.forced = 0 := by kernel_rfl
    have fold := congrArg (List.foldl (· &&& ·) 3) words
    rw [List.foldl_map] at fold
    rw [forced,Nat.or_zero]
    exact fold
  refine ⟨bits,?_⟩
  have markers := congrArg (List.map fun x => (x.toOption.map (fun v => v.2.2)).getD []) zero
  simp only [List.map_map,List.map_cons,List.map_nil,Function.comp_def] at markers
  change PC.program.link.source.files.toList.map (·.markers) = [[],[]] at markers
  have plain : ∀ o ∈ SystemLink.marked (PC.program.grown extra).plan, o.properties = [] := by
    intro o mem
    obtain ⟨obj,keep,rfl⟩ := List.mem_map.mp mem
    have h : obj.markers ∈ PC.program.link.source.files.toList.map (·.markers) :=
      List.mem_map.mpr ⟨obj,(List.mem_filter.mp keep).1,rfl⟩
    rw [markers] at h
    simpa using h
  exact unmarked bits plain

variable {a : R} {d : D} (o : Output r e.prep a d)

/-- This is the fifth job of Output, after all input and directory
writes. Its room follows from the scheduler's existing store bounds. -/
theorem absent (loadsOf : T.Addresses → List LinkReference.Program)
    (headers : DriverOpenStatic.Headers o.jobs.image)
    (loaded : (LinkReference.loads o.jobs.image).filter (·.segment.kind == 1) =
      loadsOf (r.addresses o.native))
    (front : Front (loadsOf (r.addresses o.native)).length o.jobs.five) :
    DriverFeaturePair.NoProperty o.jobs.image := by
  let w := o.jobs
  let old := write (write (write (write (zeros w.size)
    (w.one.inputs ++ w.one.notes)) w.two) w.three) w.four
  have size : old.size = o.jobs.size := by
    simp only [old,DriverOpenStatic.write_size]
    exact Array.size_replicate ..
  have safe : ∀ x ∈ o.jobs.five, x.1 < old.size := by
    rw [size]
    exact o.bounded _ (by simp)
  have tags := front.read safe
  exact noProperty headers (congrArg List.length loaded) tags.1 tags.2

/-- Only a native LOAD projection and the stack and locator stores
are needed beyond the existing image header and open obligations. -/
theorem featured (disk : DriverScopeDisk.Reads fs .caller)
    (bound : r.bind e.pop = .ok a) (diag : r.diagnose e.pop a = .ok d)
    (loadsOf : T.Addresses → List LinkReference.Program)
    (headers : DriverOpenStatic.Headers o.jobs.image)
    (loaded : (LinkReference.loads o.jobs.image).filter (·.segment.kind == 1) =
      loadsOf (r.addresses o.native))
    (front : Front (loadsOf (r.addresses o.native)).length o.jobs.five)
    (places : L → SystemLink.Meaning.Places) (extra : List SystemLink.Meaning.Section) :
    u.run fs argv = .ok o.jobs.image ∧
    LinkRoutes.Stage.link (DriverProductionRoot.calls f t) fs argv = some o.jobs.image ∧
    ∀ file, File.open o.jobs.image (places o.native).startup = .ok file →
      let c : Case := ⟨PC.program.grown extra,places o.native,file⟩
      SystemLink.properties c.plan = [] ∧ c.promised = some 0 ∧ c.featured = true := by
  obtain ⟨actual,link⟩ := e.image bound diag o
  refine ⟨actual,link,?_⟩
  intro file read c
  have none := absent e o loadsOf headers loaded front
  have promise : c.promised = some 0 := by
    simp only [Case.promised,show c.view.access.filter (·.1.kind == 0x6474e553) = []
      from DriverFeaturePair.missing read none]
  obtain ⟨_,bits,empty⟩ := mask e disk extra
  exact ⟨empty,promise,by rw [Case.featured,promise,show SystemLink.features c.plan = 0 from bits]; rfl⟩

#print axioms inputs
#print axioms unmarked
#print axioms mask
#print axioms absent
#print axioms featured
end DriverImageFeatured
