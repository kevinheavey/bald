import BaldJoinLayout

/-! The finished file holds the selected program. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference
open LinkResolve hiding Demand
open Tls.Audit (Template)
open Relr.Elf (number)
variable {σ : Type} [Foreign σ]

/-! ## Joined permissions -/

theorem joined_shape (ps : List Part) (ids : List Nat) (p : Part) :
    (Named.joined ps ids p).block = p.block ∧ (Named.joined ps ids p).size = p.size ∧
      (Named.joined ps ids p).alignment = p.alignment ∧ (Named.joined ps ids p).zeroFill = p.zeroFill := by
  unfold Named.joined
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem join_parts (j : LinkObjects.Job) (ids : List Nat) : (Named.join j ids).parts = j.parts.map (Named.joined j.parts ids) := by
  unfold Named.join
  split
  · rename_i empty
    have : ids = [] := List.isEmpty_iff.mp empty
    subst this
    exact ((List.map_congr_left fun p _ => by simp [Named.joined]).trans (List.map_id _)).symm
  · rfl

theorem joined_flags {ps : List Part} {f : Part → Part} (same : ∀ p, SameShape p (f p)) (ids : List Nat) (p : Part) :
    (Named.joined (ps.map f) ids (f p)).flags = (Named.joined ps ids p).flags := by
  have fold (qs : List Part) (n : Nat) : ((qs.map f).filter (fun q => Named.outputName q.name == Named.outputName (f p).name)).foldl (fun x q => x ||| (q.flags &&& 5)) n =
      (qs.filter (fun q => Named.outputName q.name == Named.outputName p.name)).foldl (fun x q => x ||| (q.flags &&& 5)) n := by
    induction qs generalizing n with
    | nil => rfl
    | cons q qs ih =>
      simp only [List.map_cons,List.filter_cons,(same q).called,(same p).called]
      simp only [(same p).called] at ih
      split
      · simp only [List.foldl_cons,(same q).flags]
        exact ih _
      · exact ih _
  unfold Named.joined
  rw [(same p).id]
  split
  · dsimp only
    rw [fold,(same p).flags,(same p).called]
  · exact (same p).flags

theorem permissions {p q : Part} (same : p.flags = q.flags) : partPermissions p = partPermissions q := by
  unfold partPermissions
  rw [same]

theorem physical_join (j : LinkObjects.Job) (ids : List Nat) (xs : List Sharing.Alias) :
    (Sharing.physical (Named.join j ids) xs).source = (Sharing.physical j xs).source := by
  have blocks : (Named.join j ids).source = j.source := by unfold Named.join; split <;> rfl
  simp only [Sharing.physical,blocks,join_parts,List.filter_map,List.map_map]
  congr 1
  rw [show (Part.block ∘ Named.joined j.parts ids) = Part.block from funext fun p => (joined_shape ..).1]
  congr 2
  funext p
  simp only [Function.comp_apply,(joined_shape ..).1]

/-! ## Buffers -/

theorem Touches.keeps {zone other : Nat → Prop} {old new : ByteArray} (h : Touches zone old new)
    (free : ∀ i, other i → ¬zone i) : Keeps other old new := ⟨h.1,fun i z => h.2 i (free i z)⟩

theorem Keeps.trans {zone : Nat → Prop} {x y z : ByteArray} (h : Keeps zone x y) (k : Keeps zone y z) :
    Keeps zone x z := ⟨k.1.trans h.1,fun i m => (k.2 i m).trans (h.2 i m)⟩

variable {d : Demand} {raw : List ByteArray} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses}
  {t : Target} {g : Plan} {sizes : List Nat}

theorem input_free (placed : Addressed d raw m s a t g) {i} (h : inputZone s a i) :
    ¬(frameZone s a i ∨ tail a i) ∧ ¬(headerZone s a i ∨ tail a i) := by
  obtain ⟨k,frame,note,meta_,here⟩ := h
  obtain ⟨lo,hi,sole⟩ := placed.files k i here
  constructor
  · rintro (⟨n,mem,there⟩ | h)
    · exact sole n (fun eq => frame (eq ▸ mem)) there
    · exact absurd hi (Nat.not_lt.mpr h)
  · rintro ((h | ⟨n,mem,there⟩) | h)
    · omega
    · exact sole n (fun eq => mem.elim (fun e => note (eq ▸ e)) (fun e => meta_ (eq ▸ e))) there
    · exact absurd hi (Nat.not_lt.mpr h)

theorem frame_free (arranged : Arranged d sizes s m b t g) (placed : Addressed d raw m s a t g) {i}
    (h : frameZone s a i) : ¬(headerZone s a i ∨ tail a i) := by
  obtain ⟨k,frame,here⟩ := h
  obtain ⟨lo,hi,sole⟩ := placed.files k i here
  rintro ((h | ⟨n,mem,there⟩) | h)
  · omega
  · exact sole n (fun eq => mem.elim (fun e => (arranged.notes k frame).1 (eq ▸ e))
      (fun e => (arranged.notes k frame).2 (eq ▸ e))) there
  · exact absurd hi (Nat.not_lt.mpr h)

/-- The other writers leave the note for the build ID alone. -/
theorem still_blank (arranged : Arranged d sizes s m b t g) (placed : Addressed d raw m s a t g) {b0 b1 b2 : ByteArray}
    (one : Applied m s a t g b0 b1) (two : Unwound d s a t g b1 b2) (blank : Blank s a b0) : Blank s a b2 := by
  intro k note i here
  have late : ¬tail a i := Nat.not_le.mpr (placed.files k i here).2.1
  have mine : headerZone s a i := .inr ⟨k,.inl note,here⟩
  have free1 : ¬(inputZone s a i ∨ tail a i) := fun h => h.elim (fun h => (input_free placed h).2 (.inl mine)) late
  have free2 : ¬(frameZone s a i ∨ tail a i) := fun h => h.elim (fun h => frame_free arranged placed h (.inl mine)) late
  rw [two.touches.2 i free2,one.touches.2 i free1]
  exact blank k note i here

theorem zeros_size (n : Nat) : (zeros n).size = n := by simp [zeros,ByteArray.size]

theorem zeros_blank (placed : Addressed d raw m s a t g) {n} (room : a.finish ≤ n) : Blank s a (zeros n) := by
  intro k _ i here
  have := (placed.files k i here).2.1
  simp only [zeros]
  rw [Array.getElem?_replicate,ite_eq_left (by omega)]

/-- The finished file and all that the three writers say about it. -/
structure Finished (d : Demand) (m : Match) (s : Sections) (a : Addresses) (t : Target) (g : Plan) (b : ByteArray) : Prop where
  fields : ValidAt (Sharing.physical (g.code t a.block) g.aliases).source (g.layout a t) b ∧
    ∀ x, t.runtime = some x → ValidAt (Tls.Audit.withParts (g.cut t) (g.tls t) a.block).source (g.layout a t) b
  gaps : ∀ p ∈ (g.cut t).parts, ∀ q ∈ (g.cut t).parts,
    0 < p.size → 0 < q.size → startup p.name p.flags = true → q.name = p.name → Next g (g.cut t).parts p q →
      let start := (g.base a p).file + p.size
      (g.base a q).file ≤ b.size ∧ StartupAudit.decode ((g.base a q).file - start) (Relr.Store.read (Relr.Elf.bytes b) start ((g.base a q).file - start)) = true
  index : ∀ x, t.runtime = some x → d.index = true → Nonempty (Frames.Audit.Indexed x (g.layout a t) b)
  headed : ∃ old, Headed m s a t g old b

theorem finished (arranged : Arranged d sizes s m b t g) (placed : Addressed d raw m s a t g)
    {b0 b1 b2 b3 : ByteArray} (one : Applied m s a t g b0 b1) (two : Unwound d s a t g b1 b2)
    (three : Headed m s a t g b2 b3) : Finished d m s a t g b3 := by
  have input : Keeps (inputZone s a) b1 b3 :=
    (two.touches.keeps fun _ h => (input_free placed h).1).trans
      (three.touches.keeps fun _ h => (input_free placed h).2)
  exact ⟨one.fields b3 input (three.noted _),one.gaps b3 input,
    fun x h i => two.index x h i b3 (three.touches.keeps fun _ => frame_free arranged placed) three.table three.bounded,
    ⟨_,three⟩⟩

/-! ## The image -/

theorem segments_in {b : ByteArray} (table : Table a b) : ∀ h ∈ a.loads, h ∈ loads b := by
  intro h mem
  have : h ∈ (loads b).filter (·.segment.kind == 1) := table.loaded ▸ mem
  exact (List.mem_filter.mp this).1

theorem mapping (plain : t.job.options.script = none) (arranged : Arranged d sizes s m b t g)
    (merged : Merged s m b t g) (placed : Addressed d raw m s a t g) {old new : ByteArray}
    (headed : Headed m s a t g old new) :
    Mapping (Sharing.physical (Named.join (g.code t a.block) g.joined) g.aliases) (g.layout a t) new := by
  obtain ⟨f,parts,shape⟩ := code_parts g t a.block
  obtain ⟨absolute,options,start,input⟩ := code_same g t a.block
  obtain ⟨options',start'⟩ := cut_options g t
  generalize code : g.code t a.block = j at *
  have jopt : (Sharing.physical (Named.join j g.joined) g.aliases).options = j.options := by
    unfold Sharing.physical Named.join; split <;> rfl
  have jstart : (Sharing.physical (Named.join j g.joined) g.aliases).start = j.start := by
    unfold Sharing.physical Named.join; split <;> rfl
  have jabs : (Sharing.physical (Named.join j g.joined) g.aliases).absoluteIds = j.absoluteIds := by
    unfold Sharing.physical Named.join; split <;> rfl
  have none : (Sharing.physical (Named.join j g.joined) g.aliases).options.script = none := by
    rw [jopt,options,options',plain]
  have each : ∀ q ∈ (Sharing.physical (Named.join j g.joined) g.aliases).parts, ∃ p ∈ (g.cut t).parts,
      (∀ x ∈ g.aliases, x.part.block.id ≠ p.block.id) ∧ q = Named.joined j.parts g.joined (f p) := by
    intro q mem
    simp only [Sharing.physical,join_parts,List.mem_filter,List.mem_map] at mem
    obtain ⟨⟨p',there,rfl⟩,free⟩ := mem
    rw [parts] at there
    obtain ⟨p,here,rfl⟩ := List.mem_map.mp there
    refine ⟨p,here,?_,rfl⟩
    intro x shares same
    rw [(joined_shape ..).1,(shape p).id] at free
    simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,List.mem_map,not_exists,not_and] at free
    exact free x shares same
  have at_ {p : Part} (mem : p ∈ (g.cut t).parts) :
      atId (g.layout a t) (Named.joined j.parts g.joined (f p)).block.id = g.base a p := by
    rw [(joined_shape ..).1,(shape p).id]
    exact at_part merged (List.mem_append_left _ mem)
  refine ⟨⟨headed.magic,headed.kind.1,headed.kind.2.1,headed.kind.2.2,?_,headed.header,?_⟩,⟨?_,?_,?_,?_⟩,?_,?_,?_⟩
  · rw [headed.entry,placed.entry,jstart,start]
  · have ok := headed.bounded
    simp only [Stripped.bounded,decide_eq_true_eq] at ok
    refine ⟨ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2,headed.size.2,?_,?_⟩
    · intro src mem
      rw [none] at mem
      cases mem
    · intro src mem
      rw [none] at mem
      cases mem
  · intro id mem
    rw [jabs,absolute] at mem
    exact at_absolute merged mem
  · intro q mem
    obtain ⟨p,here,_,rfl⟩ := each q mem
    rw [at_ here]
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_append_left _ here))
  · -- Parts that keep their bytes are clear of each other.
    have ids : ((g.cut t).parts.map (·.block.id)).Nodup := by
      have all := merged.distinct
      unfold Plan.parts at all
      rw [List.map_append,List.append_assoc] at all
      exact (List.nodup_append.mp all).1
    have pair : (g.cut t).parts.Pairwise fun p q => p.block.id ≠ q.block.id := List.pairwise_map.mp ids
    simp only [Sharing.physical,join_parts,parts,List.map_map]
    refine List.pairwise_filter.mpr (List.pairwise_map.mpr (pair.imp_of_mem ?_))
    intro p q left right ne free free'
    have clean {p : Part} (free : (!(g.aliases.map (·.part.block.id)).contains
        ((Named.joined ((g.cut t).parts.map f) g.joined ∘ f) p).block.id) = true) :
        ∀ x ∈ g.aliases, x.part.block.id ≠ p.block.id := by
      intro x shares same
      rw [Function.comp_apply,(joined_shape ..).1,(shape p).id] at free
      simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,List.mem_map,not_exists,not_and] at free
      exact free x shares same
    have clear_ : Clear (g.place p.block.id) p.size (g.place q.block.id) q.size := by
      by_cases h : g.divided p.block.id ∧ g.divided q.block.id
      · exact merged.hosts p left q right ne h.1 h.2 (clean free) (clean free')
      · exact clear arranged merged left right ne h
    have := apart arranged merged placed left right clear_
    unfold Apart ApartAt withBase at *
    dsimp only [Function.comp_apply] at *
    rw [← parts,at_ left,at_ right,(joined_shape ..).2.1,(joined_shape ..).2.1,(shape p).size,(shape q).size]
    exact this
  · intro src mem
    rw [none] at mem
    cases mem
  · intro h mem
    refine ⟨(headed.others h mem).1,(headed.others h mem).2.1,(headed.others h mem).2.2,?_⟩
    intro load
    have here : h ∈ (loads new).filter (·.segment.kind == 1) := List.mem_filter.mpr ⟨mem,by simpa using load⟩
    rw [headed.table.loaded] at here
    have ok := placed.segments h here
    refine ⟨?_,ok.room,ok.low,ok.page,ok.flags,ok.power,ok.align⟩
    refine (placed.extent h here).imp (fun h => Nat.le_trans h headed.size.1) ?_
    rintro ⟨empty,large,least,fits_,p,at_p,free,bss,live,wide,o,out,carries⟩
    have house : Houses (Named.joined j.parts g.joined (f p)) (g.base a p) h := by
      refine houses arranged merged placed at_p ?_ ?_ ?_ ?_ live out here carries
      · rw [(joined_shape ..).2.1,(shape p).size]
      · rw [(joined_shape ..).2.2.1,(shape p).alignment]
      · rw [(joined_shape ..).2.2.2,(shape p).zero]
      · exact permissions (parts ▸ joined_flags shape g.joined p)
    have bss' : (Named.joined j.parts g.joined (f p)).zeroFill = true := by
      rw [(joined_shape ..).2.2.2,(shape p).zero]; exact bss
    have size' : (Named.joined j.parts g.joined (f p)).size = p.size := by
      rw [(joined_shape ..).2.1,(shape p).size]
    have room : 0 < h.segment.memsz := by
      have span := house.2.2.2.1
      rw [ite_eq_left bss',size'] at span
      have low := house.2.2.1
      have top := span.2.1
      omega
    refine ⟨empty,.inr ⟨large,least,room,.inl ⟨_,?_,?_,bss',by rw [size']; exact live,?_⟩⟩,fits_⟩
    · simp only [Sharing.physical,join_parts,List.mem_filter,List.mem_map]
      refine ⟨⟨f p,by rw [parts]; exact List.mem_map_of_mem at_p,rfl⟩,?_⟩
      rw [(joined_shape ..).1,(shape p).id]
      simp only [Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not,List.mem_map,not_exists,not_and]
      exact fun y shares same => free y shares same
    · rw [(joined_shape ..).2.2.1,(shape p).alignment]; exact wide
    · rw [at_ at_p]; exact house
  · have order := placed.order
    rw [← headed.table.loaded] at order
    refine (List.pairwise_filter.mp order).imp fun h => .inl ?_
    intro left right
    exact h (by simpa using left) (by simpa using right) left right
  · intro q mem
    obtain ⟨p,here,_,rfl⟩ := each q mem
    rw [at_ here]
    refine housed arranged merged placed here ?_ ?_ ?_ ?_ (segments_in headed.table)
    · rw [(joined_shape ..).2.1,(shape p).size]
    · rw [(joined_shape ..).2.2.1,(shape p).alignment]
    · rw [(joined_shape ..).2.2.2,(shape p).zero]
    · exact permissions (parts ▸ joined_flags shape g.joined p)

theorem holds (plain : t.job.options.script = none) (arranged : Arranged d sizes s m b t g)
    (merged : Merged s m b t g) (placed : Addressed d raw m s a t g) {new : ByteArray}
    (done : Finished d m s a t g new) : Named.Holds (g.code t a.block) (g.layout a t) new := by
  obtain ⟨old,headed⟩ := done.headed
  obtain ⟨f,parts,shape⟩ := code_parts g t a.block
  refine .inr ⟨g.joined,g.aliases,⟨?_,?_,?_⟩,?_,mapping plain arranged merged placed headed,?_⟩
  · unfold covered
    rw [covers_ids ((layout_ids g a t).trans (blank_ids g t).symm)]
    exact merged.covered a.block _ (by simp)
  · have ids : ((g.cut t).parts.map (·.block.id)).Nodup := by
      have all := merged.distinct
      unfold Plan.parts at all
      rw [List.map_append,List.append_assoc] at all
      exact (List.nodup_append.mp all).1
    have pair : (g.cut t).parts.Pairwise fun p q => p.block.id ≠ q.block.id := List.pairwise_map.mp ids
    rw [parts]
    refine List.pairwise_map.mpr (pair.imp_of_mem ?_)
    intro p q left right ne
    unfold Apart Sharing.shared withBase
    rw [(shape p).id,(shape q).id,at_part merged (List.mem_append_left _ left),
      at_part merged (List.mem_append_left _ right)]
    have wide (h : ApartAt (p,g.base a p) (q,g.base a q)) : ApartAt (f p,g.base a p) (f q,g.base a q) := by
      unfold ApartAt at *
      dsimp only at *
      rwa [(shape p).size,(shape q).size]
    by_cases both : g.divided p.block.id ∧ g.divided q.block.id
    · rcases merged.apart _ (.inr ⟨a.block,rfl⟩) (f p) (parts ▸ List.mem_map_of_mem left) (f q)
        (parts ▸ List.mem_map_of_mem right) (by rwa [(shape p).id,(shape q).id]) (by rw [(shape p).id]; exact both.1)
        (by rw [(shape q).id]; exact both.2) with free | ⟨same,over⟩
      · rw [(shape p).id,(shape q).id,(shape p).size,(shape q).size] at free
        exact .inl (wide (apart arranged merged placed left right free))
      · rw [(shape p).id,(shape q).id] at same over
        exact .inr (shared arranged merged placed left right (shape p) (shape q) same over)
    · exact .inl (wide (apart arranged merged placed left right (clear arranged merged left right ne both)))
  · intro x mem
    obtain ⟨u,site,rfl⟩ := List.mem_map.mp mem
    obtain ⟨c,host,same⟩ := merged.copies a.block u site
    refine List.mem_map.mpr ⟨c,host,?_⟩
    rcases same with rfl | ⟨⟨p,left,live,pid⟩,⟨q,right,live',qid⟩,ku,kc,nu,nc,addend,sec,off⟩
    · rfl
    obtain ⟨o,r⟩ := room arranged merged placed (List.mem_append_left _ left)
    obtain ⟨o',r'⟩ := room arranged merged placed (List.mem_append_left _ right)
    rw [← pid,← qid] at sec off
    obtain rfl : o = o' := Option.some.inj (r.here.symm.trans (sec ▸ r'.here))
    unfold place
    rw [← pid,← qid,at_part merged (List.mem_append_left _ left),at_part merged (List.mem_append_left _ right),
      r.base,r'.base,ku,kc,nu,nc,addend]
    simp only [coordinate,Nat.ne_of_gt live,Nat.ne_of_gt live',ite_false,Option.bind_none,Option.map_none,Option.getD_none]
    congr 1 <;> omega
  · intro q mem
    rw [join_parts] at mem
    obtain ⟨p',there,rfl⟩ := List.mem_map.mp mem
    rw [parts] at there
    obtain ⟨p,here,rfl⟩ := List.mem_map.mp there
    rw [(joined_shape ..).1,(shape p).id,at_part merged (List.mem_append_left _ here)]
    refine housed arranged merged placed here ?_ ?_ ?_ ?_ (segments_in headed.table)
    · rw [(joined_shape ..).2.1,(shape p).size]
    · rw [(joined_shape ..).2.2.1,(shape p).alignment]
    · rw [(joined_shape ..).2.2.2,(shape p).zero]
    · exact permissions (parts ▸ joined_flags shape g.joined p)
  · rw [physical_join]
    exact done.fields.1

theorem ahead (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {p q : Part} (left : p ∈ (g.cut t).parts) (right : q ∈ (g.cut t).parts)
    (h : Ahead g p q) : (g.base a p).address + p.size ≤ (g.base a q).address ∧
      (0 < p.size → 0 < q.size → (g.base a p).file + p.size ≤ (g.base a q).file ∧
        (g.base a q).address + (g.base a p).file = (g.base a p).address + (g.base a q).file) := by
  obtain ⟨o,r⟩ := room arranged merged placed (List.mem_append_left _ left)
  obtain ⟨o',r'⟩ := room arranged merged placed (List.mem_append_left _ right)
  obtain ⟨same,le⟩ := h
  obtain rfl : o = o' := Option.some.inj (r.here.symm.trans (same ▸ r'.here))
  rw [r.base,r'.base]
  refine ⟨by dsimp only; omega,fun live live' => ?_⟩
  simp only [coordinate,Nat.ne_of_gt live,Nat.ne_of_gt live',ite_false]
  omega

theorem kept (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g)
    (placed : Addressed d raw m s a t g) {new : ByteArray} (done : Finished d m s a t g new) :
    Order.Kept d.named (g.cut t) (g.layout a t) new := by
  obtain ⟨old,headed⟩ := done.headed
  have at_ {p : Part} (mem : p ∈ (g.cut t).parts) : atId (g.layout a t) p.block.id = g.base a p :=
    at_part merged (List.mem_append_left _ mem)
  refine ⟨?_,placed.linked,?_⟩
  · intro numbered p left family q right same before
    unfold Order.precedes
    rcases arranged.arrays numbered p left family q right same before with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · rw [at_ left,at_ right]
      exact .inr (.inr (ahead arranged merged placed left right h).1)
  · intro n name_
    obtain ⟨qs,perm,sorted,chain⟩ := arranged.routines n name_
    refine ⟨qs,perm,sorted,?_⟩
    intro x mem
    have from_ {p : Part} (h : p ∈ qs) : p ∈ (g.cut t).parts ∧ startup p.name p.flags = true ∧ p.name = n ∧ 0 < p.size := by
      have := perm.mem_iff.mp h
      simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at this
      exact ⟨this.1.1,this.1.2.1,this.1.2.2,this.2⟩
    obtain ⟨left,begin_,called,live⟩ := from_ (List.of_mem_zip mem).1
    obtain ⟨right,_,called',live'⟩ := from_ (List.mem_of_mem_tail (List.of_mem_zip mem).2)
    have next := chain x mem
    obtain ⟨addr,file⟩ := ahead arranged merged placed left right next.1
    obtain ⟨file,delta⟩ := file live live'
    have gap := done.gaps x.1 left x.2 right live live' begin_ (called'.trans called.symm) next
    unfold Order.Falls Order.precedes
    dsimp only
    rw [at_ left,at_ right]
    exact ⟨.inr (.inr addr),file,gap.1,delta,gap.2⟩

end BaldStage
