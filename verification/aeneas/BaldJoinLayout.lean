import BaldJoinInputs

/-! From output sections and offsets to the placement of each part. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Tls.Audit (Template)
variable {σ : Type} [Foreign σ]

/-- The parts differ only in their fields. -/
structure SameShape (p q : Part) : Prop where
  id : q.block.id = p.block.id
  size : q.size = p.size
  flags : q.flags = p.flags
  zero : q.zeroFill = p.zeroFill
  called : q.name = p.name
  alignment : q.alignment = p.alignment
  noted : q.note = p.note

theorem SameShape.refl (p : Part) : SameShape p p := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The parts of the code, as a change to the fields of the parts before it. -/
theorem code_parts (g : Plan) (t : Target) (block : Template) :
    ∃ f : Part → Part, (g.code t block).parts = (g.cut t).parts.map f ∧ ∀ p, SameShape p (f p) := by
  unfold Plan.code
  split
  · exact ⟨id,by simp,SameShape.refl⟩
  · exact ⟨_,rfl,fun p => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

theorem code_same (g : Plan) (t : Target) (block : Template) :
    (g.code t block).absoluteIds = (g.cut t).absoluteIds ∧ (g.code t block).options = (g.cut t).options ∧
      (g.code t block).start = (g.cut t).start ∧ (g.code t block).source.input = (g.cut t).source.input := by
  unfold Plan.code
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem cut_options (g : Plan) (t : Target) : (g.cut t).options = t.job.options ∧ (g.cut t).start = t.job.start := by
  unfold Plan.cut Frames.Audit.cut Named.store Entities.lower
  split <;> split <;> exact ⟨rfl,rfl⟩

theorem base_id (g : Plan) (a : Addresses) (p : Part) : (g.base a p).id = p.block.id := by
  unfold Plan.base
  split <;> rfl

theorem base_same {g : Plan} {a : Addresses} {p q : Part} (same : SameShape p q) : g.base a q = g.base a p := by
  unfold Plan.base coordinate
  rw [same.id,same.size]

theorem layout_ids (g : Plan) (a : Addresses) (t : Target) :
    (g.layout a t).map Base.id = (g.parts t).map (·.block.id) ++ (g.cut t).absoluteIds := by
  simp only [Plan.layout,List.map_append,List.map_map,Job.absoluteBases]
  congr 1
  · exact List.map_congr_left fun p _ => base_id g a p
  · exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

theorem blank_ids (g : Plan) (t : Target) :
    (blank (g.cut t) (g.parts t)).map Base.id = (g.parts t).map (·.block.id) ++ (g.cut t).absoluteIds := by
  simp only [blank,List.map_append,List.map_map,Job.absoluteBases]
  congr 1
  exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id _)

theorem covers_ids {s : Source} {l k : Layout} {r : Resolve} (same : l.map Base.id = k.map Base.id) :
    covers s l r = covers s k r := by
  unfold covers
  rw [same]

variable {d : Demand} {raw : List ByteArray} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses}
  {t : Target} {g : Plan} {sizes : List Nat}

theorem at_part (merged : Merged s m b t g) {p : Part} (mem : p ∈ g.parts t) :
    atId (g.layout a t) p.block.id = g.base a p := by
  have here : g.base a p ∈ g.layout a t := List.mem_append_left _ (List.mem_map_of_mem mem)
  have := lookup_base (layout_ids g a t ▸ merged.distinct) here
  rwa [base_id] at this

theorem at_absolute (merged : Merged s m b t g) {id : Nat} (mem : id ∈ (g.cut t).absoluteIds) :
    atId (g.layout a t) id = ⟨id,0,0⟩ :=
  lookup_base (b := ⟨id,0,0⟩) (layout_ids g a t ▸ merged.distinct)
    (List.mem_append_right _ (List.mem_map_of_mem mem))

theorem fits (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) {p : Part} (mem : p ∈ g.parts t) :
    Fits s g (g.cut t).parts p := by
  by_cases h : g.divided p.block.id
  · exact merged.fits p mem h
  · exact arranged.fits p mem h

/-- The output section of a part, with its address. -/
structure Room (a : Addresses) (g : Plan) (all : List Part) (p : Part) (o : bald_layout_merge_types.OutputSection) :
    Prop where
  here : a.outputs[(g.place p.block.id).1]? = some o
  inside : (g.place p.block.id).2 + p.size ≤ o.size.val
  offset : (g.place p.block.id).2 % max 1 p.alignment = 0
  align : max 1 p.alignment ∣ max 1 o.align.val
  kind : 0 < p.size → partPermissions (Named.joined all g.joined p) = access o.flags.val ∧
    (p.zeroFill = true ↔ o.sh_type.val = 8)

theorem room (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p : Part} (mem : p ∈ g.parts t) :
    ∃ o, Room a g (g.cut t).parts p o := by
  obtain ⟨⟨o,here,inside,offset,align,kind⟩⟩ := fits arranged merged mem
  obtain ⟨length,same⟩ := placed.same
  obtain ⟨n,_⟩ := List.getElem?_eq_some_iff.mp here
  have found : a.outputs[(g.place p.block.id).1]? = some a.outputs[(g.place p.block.id).1] :=
    List.getElem?_eq_getElem (length ▸ n)
  obtain ⟨flags,type,size,al⟩ := same _ _ _ here found
  exact ⟨_,found,le_trans inside size,offset,Nat.dvd_trans align al,fun h => flags ▸ type ▸ kind h⟩

theorem Room.base {all p o} (r : Room a g all p o) :
    g.base a p = ⟨p.block.id,o.addr.val + (g.place p.block.id).2,coordinate p (o.offset.val + (g.place p.block.id).2)⟩ := by
  unfold Plan.base
  rw [r.here]

private theorem aligned {x y n k : Nat} (big : x % max 1 k = 0) (div : n ∣ max 1 k) (small : y % n = 0) :
    (x + y) % n = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero big)) (Nat.dvd_of_mod_eq_zero small))

/-- A segment that loads an output section loads each of its parts. -/
theorem houses (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p q : Part} (mem : p ∈ (g.cut t).parts)
    (size : q.size = p.size) (alignment : q.alignment = p.alignment) (zero : q.zeroFill = p.zeroFill)
    (flags : partPermissions q = partPermissions (Named.joined (g.cut t).parts g.joined p)) (live : 0 < p.size)
    {o} (here : a.outputs[(g.place p.block.id).1]? = some o) {h shared} (load : h ∈ roles shared a.loads) (carries : Carries o h) :
    Houses q (g.base a p) h := by
  obtain ⟨o',r⟩ := room arranged merged placed (List.mem_append_left _ mem)
  obtain rfl := Option.some.inj (here.symm.trans r.here)
  obtain ⟨start,low⟩ := placed.aligned p mem _ r.here
  have fit := aligned start r.align r.offset
  have inside := r.inside
  rw [r.base]
  obtain ⟨access_,kind⟩ := r.kind live
  have start := carries.start
  refine ⟨(of_roles load).elim fun _ x => x.2.1 ▸ (List.mem_map.mp x.1).elim fun _ y => y.2 ▸ rfl,?_,?_,?_,by rw [alignment]; exact fit⟩
  · rw [flags,access_]
    exact carries.flags
  · dsimp only
    omega
  rw [zero,size]
  split
  · rename_i bss
    obtain ⟨after,room_,clean⟩ := carries.zero (kind.mp bss)
    refine ⟨?_,?_,?_⟩ <;> dsimp only [LinkReference.Program.ZeroAt]
    · omega
    · omega
    · rcases clean with rw_ | none | far
      · exact .inr (.inl rw_)
      · exact .inr (.inr (.inl none))
      · exact .inr (.inr (.inr (by omega)))
  · rename_i data
    obtain ⟨back,file⟩ := carries.stored fun nobits => data (kind.mpr nobits)
    refine ⟨?_,?_⟩
    · dsimp only
      omega
    · simp only [coordinate,size]
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      omega

/-- A part of the code lies in a load with its permissions. -/
theorem housed (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p q : Part} (mem : p ∈ (g.cut t).parts)
    (size : q.size = p.size) (alignment : q.alignment = p.alignment) (zero : q.zeroFill = p.zeroFill)
    (flags : partPermissions q = partPermissions (Named.joined (g.cut t).parts g.joined p))
    {ps : List LinkReference.Program} (loaded : ∀ h ∈ a.loads, h ∈ ps) : Placement (roles t.job.options.sharedCode ps) q (g.base a p) := by
  obtain ⟨o,r⟩ := room arranged merged placed (List.mem_append_left _ mem)
  unfold Placement
  split
  · rename_i empty
    have : p.size = 0 := size ▸ empty
    obtain ⟨start,low⟩ := placed.aligned p mem o r.here
    have fit := aligned start r.align r.offset
    have inside := r.inside
    rw [r.base]
    exact ⟨by simp [coordinate,this],by dsimp only; omega,by rw [alignment]; exact fit⟩
  · have live : 0 < p.size := by omega
    obtain ⟨h,seg,carries⟩ := placed.carried p mem live o r.here
    exact ⟨h,roles_mono loaded h seg,houses arranged merged placed mem size alignment zero flags live r.here seg carries⟩

/-- Parts that are clear of each other have different addresses. -/
theorem apart (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p q : Part} (left : p ∈ (g.cut t).parts) (right : q ∈ (g.cut t).parts)
    (clear : Clear (g.place p.block.id) p.size (g.place q.block.id) q.size) :
    ApartAt (p,g.base a p) (q,g.base a q) := by
  obtain ⟨o,r⟩ := room arranged merged placed (List.mem_append_left _ left)
  obtain ⟨o',r'⟩ := room arranged merged placed (List.mem_append_left _ right)
  have inside := r.inside
  have inside' := r'.inside
  rw [r.base,r'.base]
  unfold ApartAt
  dsimp only
  by_cases same : (g.place p.block.id).1 = (g.place q.block.id).1
  · obtain rfl : o = o' := Option.some.inj (r.here.symm.trans (same ▸ r'.here))
    have := clear same
    omega
  · have := placed.apart p left q right same o o' r.here r'.here
    omega

theorem clear (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) {p q : Part}
    (left : p ∈ (g.cut t).parts) (right : q ∈ (g.cut t).parts) (ne : p.block.id ≠ q.block.id)
    (whole : ¬(g.divided p.block.id ∧ g.divided q.block.id)) :
    Clear (g.place p.block.id) p.size (g.place q.block.id) q.size := by
  by_cases h : g.divided p.block.id
  · have h' : ¬g.divided q.block.id := fun x => whole ⟨h,x⟩
    obtain ⟨r,pool,lo,hi⟩ := merged.pooled p left h
    have := arranged.pools q right h' _ r pool
    intro same
    have := this same.symm
    omega
  · by_cases h' : g.divided q.block.id
    · obtain ⟨r,pool,lo,hi⟩ := merged.pooled q right h'
      have := arranged.pools p left h _ r pool
      intro same
      have := this same
      omega
    · exact arranged.apart p left q right ne h h'

/-- Sharing depends only on differences of addresses. -/
theorem shared (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p q p' q' : Part} (left : p ∈ (g.cut t).parts) (right : q ∈ (g.cut t).parts)
    (sp : SameShape p p') (sq : SameShape q q') (same : (g.place p.block.id).1 = (g.place q.block.id).1)
    (ok : Sharing.sharedAt (p',⟨p.block.id,(g.place p.block.id).2,(g.place p.block.id).2⟩)
      (q',⟨q.block.id,(g.place q.block.id).2,(g.place q.block.id).2⟩) = true) :
    Sharing.sharedAt (p',g.base a p) (q',g.base a q) = true := by
  obtain ⟨o,r⟩ := room arranged merged placed (List.mem_append_left _ left)
  obtain ⟨o',r'⟩ := room arranged merged placed (List.mem_append_left _ right)
  obtain rfl : o = o' := Option.some.inj (r.here.symm.trans (same ▸ r'.here))
  have live {x : Part} (h : Sharing.eligible x = true) : 0 < x.size := by
    simp only [Sharing.eligible,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1.1.1.1.2
  rw [r.base,r'.base]
  simp only [Sharing.sharedAt,Bool.or_eq_true] at ok ⊢
  rcases ok with ok | ok
  · simp only [Sharing.compatible,Sharing.related,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,called⟩,stride⟩,flags⟩,lo⟩,hi⟩,_⟩,step⟩ := ok
    have np : p.size ≠ 0 := sp.size ▸ Nat.ne_of_gt (live left)
    have nq : q.size ≠ 0 := sq.size ▸ Nat.ne_of_gt (live right)
    simp only [coordinate,np,nq,ite_false]
    refine .inl ⟨⟨⟨⟨⟨⟨⟨⟨left,right⟩,called⟩,stride⟩,flags⟩,by omega⟩,by omega⟩,by omega⟩,?_⟩
    rw [← stride] at step ⊢
    rw [Nat.add_mod,step,← Nat.add_mod]
  · obtain ⟨addr,_,size,left,right,bytes⟩ := of_decide_eq_true ok
    have np : p.size ≠ 0 := sp.size ▸ Nat.ne_of_gt (live left)
    have nq : q.size ≠ 0 := sq.size ▸ Nat.ne_of_gt (live right)
    simp only [coordinate,np,nq,ite_false]
    dsimp only at addr
    exact .inr (decide_eq_true ⟨by dsimp only; omega,by dsimp only; omega,size,left,right,bytes⟩)

end BaldStage
