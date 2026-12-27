import DriverBudgetPairInput

/-! Two direct regular objects on the GNU driver route, with no inserted
files or frame reconstruction. Derive atom provenance and uniqueness from
the actual collection order, including when both paths are the same. -/
namespace LinkReference.Equivalence.DriverBudgetPair
open DriverGnuDomain DriverDomainTotals SystemLink SystemLink.Meaning SystemLink.Stages

variable {disk : CoreLink.Files} {args : List String} {p : Selection}

structure Pair (disk : CoreLink.Files) (r : Resolved) : Prop where
  two : r.files.size = 2
  inputs : ∀ f ∈ r.files, Input disk f

private def key (a : Atom) := (a.file,a.data.index)

private def Original (r : Resolved) (a : Atom) : Prop :=
  Live.Place r a.file a.data.index ∧
  a.data.size = (Live.at' r a.file a.data.index).size ∧
  a.data.align = (Live.at' r a.file a.data.index).align

private theorem fitted {r : Resolved} {xs ys : List Atom}
    (pairs : Choosing.Pairs Fitted xs ys) (orig : ∀ a ∈ xs, Original r a) :
    ys.map key = xs.map key ∧ ∀ a ∈ ys, Original r a := by
  induction pairs with
  | nil => simp
  | cons fit _ ih =>
    obtain ⟨keys,rest⟩ := ih (fun a ha => orig a (List.mem_cons_of_mem _ ha))
    refine ⟨by simp only [List.map_cons,keys,key,fit.file,fit.index],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | later
    · unfold Original
      rw [fit.file,fit.index,fit.size,fit.align]
      exact orig _ List.mem_cons_self
    · exact rest a later

private theorem unique (r : Resolved) (two : r.files.size = 2) : (Live.places r).Nodup := by
  have once (i n : Nat) : ((List.range n).map (i,·)).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun ne eq => ne (Prod.mk.inj eq).2)
  unfold Live.places
  rw [two,show List.range 2 = [0,1] by decide]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  refine List.nodup_append.mpr ⟨once _ _,once _ _,?_⟩
  intro x hx y hy eq
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  cases eq

private theorem collected (ask : AsksSystemFor inv disk args p) (h : Pair disk p.link.source) :
    (p.atoms.toList.map key).Nodup ∧ ∀ a ∈ p.atoms.toList, Original p.link.source a := by
  obtain ⟨_,_,run,_⟩ := ask
  unfold System.program at run
  obtain ⟨_,_,run⟩ := System.snap_ok.mp run
  obtain ⟨_,_,run⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨_,_⟩,_,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,ok,run⟩ := CoreLink.bind_ok.mp run
  cases run
  obtain ⟨out,pairs,sel⟩ := gather_sections (trim_exact ok).1
  have rows : ∀ q ∈ out, key q.2 = q.1 ∧ Original last.link.source q.2 := by
    rintro ⟨⟨f,n⟩,a⟩ mem
    obtain ⟨file,cand⟩ := sel.files _ mem
    have place := Live.candidate_place cand
    have present : last.link.source.files[f]! ∈ last.link.source.files := by
      rw [getElem!_pos last.link.source.files f place.1]
      exact Array.getElem_mem _
    have idx := ((h.inputs _ present).bounds (Nat.le_refl _) (Nat.le_refl _)).2 n place.2
    have copy : a.data = Live.at' last.link.source f n := by
      apply sel.copied _ mem
      apply (h.inputs _ present).plain n place.2
      simp only [Live.candidate,Bool.and_eq_true] at cand
      exact cand.1.1
    change a.file = f at file
    change (Live.at' last.link.source f n).index = n at idx
    change key a = (f,n) ∧ Original last.link.source a
    unfold key Original
    rw [file,copy,idx]
    exact ⟨rfl,place,rfl,rfl⟩
  obtain ⟨keys,orig⟩ := fitted (r := last.link.source) pairs (by
    intro a ha
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp ha
    exact (rows q mem).2)
  have same : atoms.map key = out.map (·.1) := by
    rw [keys,List.map_map]
    exact List.map_congr_left fun q mem => (rows q mem).1
  change (atoms.toArray.toList.map key).Nodup ∧ ∀ a ∈ atoms.toArray.toList, _
  rw [List.toList_toArray,same]
  exact ⟨(unique _ h.two).sublist sel.order,orig⟩

theorem regularInputs (ask : AsksSystemFor inv disk args p) (h : Pair disk p.link.source)
    {limit alignment : Nat} (large : 1048576 ≤ limit) (aligned : 4096 ≤ alignment) :
    DriverInputBounds.Regular p limit alignment := by
  obtain ⟨once,orig⟩ := collected ask h
  constructor
  · exact Array.all_eq_true_iff_forall_mem.mpr fun f m => ((h.inputs f m).bounds large aligned).1
  · apply List.all_eq_true.mpr
    intro i hi
    have lt := List.mem_range.mp hi
    have mem : p.atoms[i]! ∈ p.atoms.toList := by
      rw [getElem!_pos p.atoms i lt]
      exact Array.mem_toList_iff.mpr (Array.getElem_mem lt)
    obtain ⟨⟨fi,si⟩,size,align⟩ := orig _ mem
    unfold Live.at' at size align
    rw [getElem!_pos p.link.source.files _ fi] at si size align
    rw [getElem!_pos p.link.source.files[p.atoms[i]!.file].sections _ si] at size align
    simp only [DriverInputBounds.within,Array.getElem?_eq_getElem fi,
      Array.getElem?_eq_getElem si,size,align,Nat.le_refl,decide_true,Bool.and_self]
  · have eq : (List.range p.atoms.size).map (DriverInputBounds.key p) = p.atoms.toList.map key := by
      apply List.ext_getElem
      · simp
      · intro i _ hi
        have lt : i < p.atoms.size := by simpa using hi
        simp only [List.getElem_map,List.getElem_range,Array.getElem_toList,
          DriverInputBounds.key,key,getElem!_pos p.atoms i lt]
    rwa [eq]

/-- The tighter two-file bounds count headers even for discarded sections. -/
theorem counts (ask : AsksSystemFor inv disk args p) (h : Pair disk p.link.source) :
    Budget p.link.source ∧ DriverInputBounds.bytes p ≤ 2 * 1048576 ∧
    p.atoms.size ≤ 128 ∧ (Live.places p.link.source).length ≤ 128 ∧
    symbols p.link.source.files.toList ≤ 512 := by
  have paid : ∀ f ∈ p.link.source.files.toList, Charged disk f :=
    fun f m => (h.inputs f (Array.mem_toList_iff.mp m)).charged
  have direct : ∀ path ∈ p.link.source.files.toList.map (·.path), Direct disk path := by
    intro path hp
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp hp
    exact (h.inputs f (Array.mem_toList_iff.mp mem)).direct
  obtain ⟨a,b,c⟩ := aggregate direct paid
  rw [Array.length_toList,h.two,← places] at a
  rw [Array.length_toList,h.two] at b c
  exact ⟨budget (by simp [h.two]) direct paid (added := []) (by simp)
    (by simp [Fits,sections,symbols]),by rw [bytes]; exact c,Nat.le_trans (atomCount ask) a,a,b⟩

/-- Before adding linker tables, charge at most one MiB and one
4096-byte alignment allowance per retained section. -/
theorem parts (ask : AsksSystemFor inv disk args p) (h : Pair disk p.link.source)
    (kept : Section → Bool) (still : Bool) :
    let x := LayoutInput.of p kept still [] []
    x.parts.length ≤ 128 ∧ x.load ≤ 128 * (1048576 + 4096) := by
  have cost := (DriverInputBounds.parts (regularInputs ask h (Nat.le_refl _) (Nat.le_refl _)) kept).2
  have n : (placed p kept).length ≤ (List.range p.atoms.size).length := List.length_filter_le _ _
  rw [List.length_range] at n
  have := (counts ask h).2.2.1
  simp only [LayoutInput.of,LayoutInput.load,List.length_map,List.map_map,Function.comp_def,
    List.map_nil,List.sum_nil,Nat.add_zero]
  omega

theorem bounds (ask : AsksSystemFor inv disk args p) (h : Pair disk p.link.source)
    (kept : Section → Bool) (still : Bool) (extras : List Extra) (names : List String)
    (few : extras.length ≤ 4) (small : ∀ e ∈ extras, e.size ≤ 4096 ∧ e.align ≤ 4096)
    (used : names.length ≤ symbols p.link.source.files.toList + 65536) :
    let x := LayoutInput.of p kept still extras names
    Budget p.link.source ∧
    p.atoms.size + (Live.places p.link.source).length + symbols p.link.source.files.toList < 2^32 ∧
    x.load < 2^40 ∧ x.parts.length + x.extras.length + x.names.length < 2^31 := by
  have b := (counts ask h).1
  exact ⟨b,combined ask b,DriverDomainTotals.layout ask b (regularInputs ask h (by decide) (by decide))
    kept still extras names few small used⟩

#print axioms regularInputs
#print axioms parts
#print axioms counts
#print axioms bounds
end LinkReference.Equivalence.DriverBudgetPair
