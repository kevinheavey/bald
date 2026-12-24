import LayoutStage
import ImagePlacesProofs

/-! The places of Bald's output sections in the words of the claim about the layout (`SystemLink.Stages.LayoutImage`), for every kind of output. What
stage 85 proves about an ordinary layout (`LayoutStage.Sited`) gives the conditions about memory and about the file. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace LayoutPlaces
open LoadStage LayoutStage
open SystemLink.Stages (LayoutImage LayoutRoom Place Change Setting)

/-- What the claim says about a room besides its header: who writes there, and when. -/
structure Use where
  «name» : String := ""
  change : Change := .never
  pool : Bool := false
  head : Nat := 0

def room (u : Use) (o : Out.Section) : LayoutRoom :=
  if o.flags.val.testBit 1 then
    {«name» := u.«name»,size := o.size.val,align := max 1 o.align.val,code := o.flags.val.testBit 2,zero := o.sh_type.val == 8,thread := o.flags.val.testBit 10
     note := o.sh_type.val == 7,change := u.change,pool := u.pool,head := u.head}
  else {«name» := "",size := 0,align := 1}

/-- A section without memory takes no place. -/
def place (o : Out.Section) : Place := if o.flags.val.testBit 1 then ⟨o.addr.val,o.offset.val,o.size.val⟩ else ⟨0,0,0⟩

def rooms (uses : Nat → Use) (before : List Out.Section) : Array LayoutRoom := (before.mapIdx fun k o => room (uses k) o).toArray

variable {uses : Nat → Use} {before : List Out.Section} {a : BaldStage.Addresses} {i : LayoutImage}

/-- The image has the places and the LOADs of the layout. -/
structure Drawn (a : BaldStage.Addresses) (i : LayoutImage) : Prop where
  places : i.places = (a.outputs.map place).toArray
  loads : i.loads = a.loads.map fun h => (h.segment,h.flags,h.align)
  finish : i.finish = a.finish

/-- The use of a section fits its flags. -/
structure Suits (uses : Nat → Use) (before : List Out.Section) : Prop where
  writes : ∀ (k : Nat) o, before[k]? = some o → o.flags.val.testBit 1 → (uses k).change ≠ .never → o.flags.val.testBit 0
  still : ∀ (k : Nat) o, before[k]? = some o → o.flags.val.testBit 1 → (uses k).change = .never → o.sh_type.val ≠ 8 → ¬o.flags.val.testBit 0

/-- A room and its place belong to one section. -/
theorem found_at (D : Drawn a i) {r : LayoutRoom} {p : Place} {k : Nat} (at_ : (i.all (rooms uses before))[k]? = some (r,p)) :
    ∃ o o', before[k]? = some o ∧ a.outputs[k]? = some o' ∧ r = room (uses k) o ∧ p = place o' := by
  unfold LayoutImage.all rooms at at_
  rw [List.getElem?_zip_eq_some,D.places] at at_
  simp only [List.getElem?_mapIdx,List.getElem?_map,Option.map_eq_some_iff] at at_
  obtain ⟨⟨o,f,rfl⟩,⟨o',f',rfl⟩⟩ := at_
  exact ⟨o,o',f,f',rfl,rfl⟩

theorem found (D : Drawn a i) {r : LayoutRoom} {p : Place} (mem : (r,p) ∈ i.all (rooms uses before)) :
    ∃ k o o', before[k]? = some o ∧ a.outputs[k]? = some o' ∧ r = room (uses k) o ∧ p = place o' := by
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
  exact ⟨k,found_at D at_⟩

/-- One with memory in the image. -/
theorem solid_at (S : Sited before a) (D : Drawn a i) {r : LayoutRoom} {p : Place} {k : Nat} (at_ : (i.all (rooms uses before))[k]? = some (r,p))
    (b : (p.size != 0 && !r.ghost) = true) :
    ∃ o o', before[k]? = some o ∧ a.outputs[k]? = some o' ∧ r = room (uses k) o ∧ p = place o' ∧ o'.flags.val.testBit 1 ∧ Takes o' ∧ 0 < o'.size.val ∧
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type := by
  obtain ⟨o,o',f,f',rfl,rfl⟩ := found_at D at_
  obtain ⟨flags,kind,-,-⟩ := S.same.2 k o o' f f'
  simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at b
  have alloc : o'.flags.val.testBit 1 := by
    by_contra no
    exact b.1 (by simp [place,no])
  have size : 0 < o'.size.val := by have := b.1; simp only [place,alloc,ite_true] at this; omega
  refine ⟨o,o',f,f',rfl,rfl,alloc,⟨alloc,fun t => ?_⟩,size,flags,kind⟩
  have := b.2
  rw [flags] at alloc t
  rw [kind] at t
  simp [LayoutRoom.ghost,room,alloc,t.1,t.2] at this

theorem solid (S : Sited before a) (D : Drawn a i) {r : LayoutRoom} {p : Place} (mem : (r,p) ∈ i.solid (rooms uses before)) :
    ∃ k o o', before[k]? = some o ∧ a.outputs[k]? = some o' ∧ r = room (uses k) o ∧ p = place o' ∧ o'.flags.val.testBit 1 ∧ Takes o' ∧ 0 < o'.size.val ∧
      o'.flags = o.flags ∧ o'.sh_type = o.sh_type := by
  obtain ⟨m,b⟩ := List.mem_filter.mp mem
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
  exact ⟨k,solid_at S D at_ b⟩

theorem kept (S : Sited before a) (D : Drawn a i)
    (same : ∀ (k : Nat) o o', before[k]? = some o → a.outputs[k]? = some o' → o.sh_type.val ≠ 8 → o'.size = o.size) : i.kept (rooms uses before) = true := by
  unfold LayoutImage.kept
  rw [Bool.and_eq_true,List.all_eq_true]
  refine ⟨by simp [D.places,rooms,S.same.1],fun (r,p) mem => ?_⟩
  obtain ⟨k,o,o',f,f',rfl,rfl⟩ := found D mem
  obtain ⟨flags,-,size,-⟩ := S.same.2 k o o' f f'
  unfold room place
  rw [flags]
  by_cases alloc : o.flags.val.testBit 1 = true
  · by_cases z : o.sh_type.val = 8
    · simp [alloc,z,size]
    · simp [alloc,z,same k o o' f f' z]
  · simp [alloc]

theorem aligned (S : Sited before a) (D : Drawn a i)
    (block : ∀ o ∈ a.outputs, o.flags.val.testBit 1 → o.flags.val.testBit 10 ∧ o.sh_type.val = 8 → o.addr.val % max 1 o.align.val = 0) :
    i.aligned (rooms uses before) = true := by
  refine List.all_eq_true.mpr fun (r,p) mem => ?_
  obtain ⟨k,o,o',f,f',rfl,rfl⟩ := found D mem
  obtain ⟨flags,-,-,div⟩ := S.same.2 k o o' f f'
  unfold room place
  rw [flags]
  by_cases alloc : o.flags.val.testBit 1 = true
  swap
  · simp [alloc]
  have alloc' : o'.flags.val.testBit 1 := by rw [flags]; exact alloc
  have m := List.mem_of_getElem? f'
  have : o'.addr.val % max 1 o'.align.val = 0 := by
    by_cases t : o'.flags.val.testBit 10 ∧ o'.sh_type.val = 8
    · exact block o' m alloc' t
    · exact (S.aligned o' m ⟨alloc',t⟩).1
  simp only [alloc,ite_true,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
  exact ⟨by omega,Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero this))⟩

theorem load_mem (D : Drawn a i) {h : LinkReference.Program} (m : h ∈ a.loads) : (h.segment,h.flags,h.align) ∈ i.loads := by
  rw [D.loads]; exact List.mem_map_of_mem m

theorem mem_load (D : Drawn a i) {s : Relr.Mapping.Segment} {f n : Nat} (m : (s,f,n) ∈ i.loads) : ∃ h ∈ a.loads, h.segment = s ∧ h.flags = f ∧ h.align = n := by
  rw [D.loads] at m
  obtain ⟨h,mh,e⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at e
  exact ⟨h,mh,e⟩

theorem mapped (S : Sited before a) (D : Drawn a i) : i.mapped (rooms uses before) = true := by
  refine List.all_eq_true.mpr fun (r,p) mem => ?_
  obtain ⟨k,o,o',f,f',rfl,rfl,alloc,takes,size,flags,kind⟩ := solid S D mem
  obtain ⟨h,mh,c⟩ := S.carried o' (List.mem_of_getElem? f') takes size
  by_cases z : o'.sh_type.val = 8
  · refine Bool.or_eq_true _ _ |>.mpr (.inl ?_)
    rw [flags] at alloc; rw [kind] at z
    simp [room,alloc,z]
  refine Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_,load_mem D mh,?_⟩))
  obtain ⟨x,y⟩ := c.stored z
  simp only [LayoutImage.stored,place,alloc,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨c.start,x⟩,y.symm⟩

theorem cleared (S : Sited before a) (D : Drawn a i) : i.cleared (rooms uses before) = true := by
  refine List.all_eq_true.mpr fun (r,p) mem => ?_
  obtain ⟨k,o,o',f,f',rfl,rfl,alloc,takes,size,flags,kind⟩ := solid S D mem
  obtain ⟨h,mh,c⟩ := S.carried o' (List.mem_of_getElem? f') takes size
  have alloc₀ : o.flags.val.testBit 1 := by rw [← flags]; exact alloc
  by_cases z : o'.sh_type.val = 8
  swap
  · refine Bool.or_eq_true _ _ |>.mpr (.inl ?_)
    rw [kind] at z
    simp [room,alloc₀,z]
  refine Bool.or_eq_true _ _ |>.mpr (.inr (List.any_eq_true.mpr ⟨_,load_mem D mh,?_⟩))
  obtain ⟨x,y,-⟩ := c.zero z
  simp only [place,alloc,ite_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact .inl ⟨x,y⟩

/-- The permissions of a LOAD are those of its sections. -/
theorem access_bits (f : Nat) : BaldStage.access f = 4 + (if f.testBit 2 then 1 else 0) + (if f.testBit 0 then 2 else 0) := by
  have two := Nat.and_two_pow f 2
  have zero := Nat.and_two_pow f 0
  simp only [Nat.reducePow] at two zero
  unfold BaldStage.access
  rw [two,zero]
  cases f.testBit 2 <;> cases f.testBit 0 <;> rfl

/-- LOADs don't overlap in memory. -/
theorem loads_apart (S : Sited before a) {h h' : LinkReference.Program} (m : h ∈ a.loads) (m' : h' ∈ a.loads) :
    h = h' ∨ h.segment.vaddr + h.segment.memsz ≤ h'.segment.vaddr ∨ h'.segment.vaddr + h'.segment.memsz ≤ h.segment.vaddr := by
  have kinds : ∀ h ∈ a.loads, h.segment.kind = 1 := by
    intro h mem
    obtain ⟨s,-,rfl⟩ := List.mem_map.mp mem
    rfl
  have next {g g' : LinkReference.Program} (n : LinkReference.NextLoad g g') (k : g.segment.kind = 1) (k' : g'.segment.kind = 1) :
      g.segment.vaddr + g.segment.memsz ≤ g'.segment.vaddr := by
    rcases (n k k').1 with u|u
    · unfold LinkReference.up at u; omega
    · exact u.2.1
  obtain ⟨x,hx,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨y,hy,rfl⟩ := List.mem_iff_getElem.mp m'
  rcases Nat.lt_trichotomy x y with o|rfl|o
  · exact .inr (.inl (next (List.pairwise_iff_getElem.mp S.order x y hx hy o) (kinds _ m) (kinds _ m')))
  · exact .inl rfl
  · exact .inr (.inr (next (List.pairwise_iff_getElem.mp S.order y x hy hx o) (kinds _ m') (kinds _ m)))

theorem reachable (S : Sited before a) (D : Drawn a i) (U : Suits uses before) : i.reachable (rooms uses before) = true := by
  refine List.all_eq_true.mpr fun (r,p) mem => ?_
  obtain ⟨k,o,o',f,f',rfl,rfl,alloc,takes,size,flags,kind⟩ := solid S D mem
  obtain ⟨h,mh,c⟩ := S.carried o' (List.mem_of_getElem? f') takes size
  have alloc₀ : o.flags.val.testBit 1 := by rw [← flags]; exact alloc
  have ends : o'.addr.val + o'.size.val ≤ h.segment.vaddr + h.segment.memsz := by
    by_cases z : o'.sh_type.val = 8
    · exact (c.zero z).2.1
    · have := (c.stored z).1; have := (S.segments h mh).room; omega
  have own := c.flags
  rw [flags,access_bits] at own
  dsimp only
  rw [Bool.and_eq_true]
  constructor
  · refine List.any_eq_true.mpr ⟨_,load_mem D mh,?_⟩
    simp only [LayoutImage.holds,place,alloc,room,alloc₀,ite_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,own]
    refine ⟨?_,c.start,ends⟩
    by_cases n : (uses k).change = .never
    · simp only [n]; cases o.flags.val.testBit 2 <;> cases o.flags.val.testBit 0 <;> decide
    · have w := U.writes k o f alloc₀ n
      simp only [w,n]; cases o.flags.val.testBit 2 <;> decide
  · simp only [room,alloc₀,ite_true]
    by_cases n : (uses k).change = .never
    swap
    · simp [n]
    by_cases z : o.sh_type.val = 8
    · simp [z]
    have w := U.still k o f alloc₀ n z
    refine Bool.or_eq_true _ _ |>.mpr (.inr (List.all_eq_true.mpr fun (s,g,n') ms => ?_))
    obtain ⟨h',mh',rfl,rfl,rfl⟩ := mem_load D ms
    simp only [place,alloc,ite_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
    rcases loads_apart S mh mh' with rfl|e|e
    · refine .inl (.inl ?_)
      rw [own]; simp only [w]; cases o.flags.val.testBit 2 <;> decide
    · exact .inr (by omega)
    · have := c.start; exact .inl (.inr (by omega))

theorem modest (S : Sited before a) (D : Drawn a i) : i.modest = true := by
  refine List.all_eq_true.mpr fun (s,g,n) ms => ?_
  obtain ⟨h,mh,rfl,rfl,rfl⟩ := mem_load D ms
  rcases (S.segments h mh).flags with e|e|e <;> simp [e]

/-- Two rooms with memory don't overlap. -/
theorem room_apart (S : Sited before a) (D : Drawn a i) : ((i.solid (rooms uses before)).map fun (_,p) => (p.addr,p.size)).Pairwise
    fun s t => s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1 ∨ s.2 = 0 ∨ t.2 = 0 := by
  rw [List.pairwise_map]
  unfold LayoutImage.solid LayoutImage.all rooms
  rw [List.pairwise_filter,List.pairwise_iff_getElem]
  intro x y hx hy lt bx by_
  rw [List.length_zip] at hx hy
  simp only [List.getElem_zip,D.places,List.getElem_mapIdx,List.getElem_map] at bx by_ ⊢
  simp only [D.places,List.length_mapIdx,List.length_map] at hx hy
  have hx' : x < a.outputs.length := by omega
  have hy' : y < a.outputs.length := by omega
  have fx := List.getElem?_eq_getElem hx'
  have fy := List.getElem?_eq_getElem hy'
  have ex := List.getElem?_eq_getElem (l := before) (i := x) (by omega)
  have ey := List.getElem?_eq_getElem (l := before) (i := y) (by omega)
  have lives {n : Nat} {o o' : Out.Section} (f : before[n]? = some o) (f' : a.outputs[n]? = some o')
      (b : ((place o').size != 0 && !(room (uses n) o).ghost) = true) : Takes o' := by
    obtain ⟨flags,kind,-,-⟩ := S.same.2 n o o' f f'
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at b
    have alloc : o'.flags.val.testBit 1 := by
      by_contra no
      exact b.1 (by simp [place,no])
    refine ⟨alloc,fun t => ?_⟩
    have := b.2
    rw [flags] at alloc t
    rw [kind] at t
    simp [LayoutRoom.ghost,room,alloc,t.1,t.2] at this
  have lx := lives ex fx bx
  have ly := lives ey fy by_
  have := S.apart x y _ _ (by omega) fx fy lx ly
  simp only [place,lx.1,ly.1,ite_true]
  omega

theorem separate (S : Sited before a) (D : Drawn a i)
    (block : LayoutImage.apart ((i.threads (rooms uses before)).map fun (_,p) => (p.addr,p.size)) = true) : i.separate (rooms uses before) = true := by
  unfold LayoutImage.separate
  rw [Bool.and_eq_true]
  exact ⟨LayoutImage.pairs_apart (room_apart S D),block⟩

/-- LOADs come in order, fit into the file and have pages of their own. -/
theorem paged (S : Sited before a) (D : Drawn a i) (page : 4096 ∣ a.page) (pos : 0 < a.page)
    (pages : a.loads.Pairwise fun h k => Mir.up (h.segment.vaddr + h.segment.memsz) a.page ≤ k.segment.vaddr)
    (extent : ∀ h ∈ a.loads, h.segment.filesz ≠ 0 → h.segment.offset + h.segment.filesz ≤ a.finish) : i.paged = true := by
  unfold LayoutImage.paged
  rw [Bool.and_eq_true]
  constructor
  · refine List.all_eq_true.mpr fun (s,g,n) ms => ?_
    obtain ⟨h,mh,rfl,rfl,rfl⟩ := mem_load D ms
    have c := S.segments h mh
    have p := c.page
    have low := c.low
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,D.finish]
    refine ⟨⟨⟨by simpa [LinkReference.page] using p,c.room⟩,by omega⟩,?_⟩
    by_cases z : h.segment.filesz = 0
    · exact .inl z
    · exact .inr (extent h mh z)
  · refine List.all_eq_true.mpr fun z mz => ?_
    obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mz
    rw [List.getElem?_zip_eq_some,D.loads,List.getElem?_drop,List.getElem?_map,List.getElem?_map,Option.map_eq_some_iff,Option.map_eq_some_iff] at at_
    obtain ⟨⟨h,f,e⟩,⟨k,f',e'⟩⟩ := at_
    obtain ⟨⟨s,_,_⟩,⟨t,_,_⟩⟩ := z
    simp only [Prod.mk.injEq] at e e'
    obtain ⟨rfl,-,-⟩ := e
    obtain ⟨rfl,-,-⟩ := e'
    obtain ⟨x,rfl⟩ := List.getElem?_eq_some_iff.mp f
    obtain ⟨y,rfl⟩ := List.getElem?_eq_some_iff.mp f'
    have far := List.pairwise_iff_getElem.mp pages j (1+j) x y (by omega)
    have up_ := Relr.Dynamic.Place.aligned (a.loads[j].segment.vaddr + a.loads[j].segment.memsz) a.page pos
    have on : 4096 ∣ Mir.up (a.loads[j].segment.vaddr + a.loads[j].segment.memsz) a.page := Nat.dvd_trans page (Nat.dvd_of_mod_eq_zero up_.2.1)
    simp only [decide_eq_true_eq]
    omega

/-- Zeros at the end of a LOAD take no bytes of the file. The others take theirs. -/
theorem filed (S : Sited before a) (D : Drawn a i) {r : LayoutRoom} {p : Place} {k : Nat} (at_ : (i.all (rooms uses before))[k]? = some (r,p))
    (b : (p.size != 0 && !r.ghost) = true) {n m : Nat} (is : i.filed r p = some (n,m)) : ∃ o : Out.Section, a.outputs[k]? = some o ∧ p = place o ∧ (n,m) = (o.offset.val,o.size.val) ∧ 0 < o.size.val ∧
      ∀ j, o.offset.val ≤ j → j < o.offset.val + o.size.val → BaldStage.Zone a k j := by
  obtain ⟨o,o',f,f',rfl,rfl,alloc,takes,size,flags,kind⟩ := solid_at S D at_ b
  have alloc₀ : o.flags.val.testBit 1 := by rw [← flags]; exact alloc
  have bits : o'.flags.val &&& 2 ≠ 0 := by have := Nat.and_two_pow o'.flags.val 1; simp only [Nat.reducePow] at this; rw [this,alloc]; decide
  unfold LayoutImage.filed at is
  by_cases z : o'.sh_type.val = 8
  swap
  · rw [kind] at z
    simp only [room,alloc₀,place,alloc,ite_true,beq_eq_false_iff_ne.mpr z,Bool.not_false,Option.some.injEq,Prod.mk.injEq] at is
    exact ⟨o',f',rfl,by simp [is],size,fun j lo hi => ⟨o',f',by rw [kind]; exact z,bits,lo,hi⟩⟩
  exfalso
  obtain ⟨h,mh,c⟩ := S.carried o' (List.mem_of_getElem? f') takes size
  obtain ⟨past,stop,-⟩ := c.zero z
  rw [kind] at z
  simp only [room,alloc₀,place,alloc,ite_true,z,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,ite_false] at is
  obtain ⟨⟨s,g,q⟩,ms,own⟩ := List.exists_of_findSome?_eq_some is
  obtain ⟨h',mh',rfl,rfl,rfl⟩ := mem_load D ms
  split at own
  swap
  · cases own
  rename_i inside
  simp only [Bool.and_eq_true,decide_eq_true_eq] at inside
  have start := c.start
  have room' := (S.segments h' mh').room
  rcases loads_apart S mh mh' with rfl|e|e <;> omega

/-- No two parts of the file share a byte: neither rooms, nor the headers in front of them, nor what two LOADs show. -/
theorem files (S : Sited before a) (D : Drawn a i) (heads : 64 + 56 * i.headers.length ≤ a.headers) : i.files (rooms uses before) = true := by
  unfold LayoutImage.files
  rw [Bool.and_eq_true]
  constructor
  · refine LayoutImage.pairs_apart ?_
    rw [D.loads,List.map_map,List.pairwise_map]
    refine S.order.imp_of_mem fun {h k} mh mk n => ?_
    have kinds : ∀ h ∈ a.loads, h.segment.kind = 1 := by
      intro h mem
      obtain ⟨s,-,rfl⟩ := List.mem_map.mp mem
      rfl
    have := (n (kinds _ mh) (kinds _ mk)).2
    unfold Relr.Mapping.SeparateFiles at this
    simp only [Function.comp]
    omega
  have each : ∀ z ∈ (i.solid (rooms uses before)).filterMap fun (r,p) => i.filed r p, a.headers ≤ z.1 := by
    intro ⟨n,m⟩ mz
    obtain ⟨⟨r,p⟩,mem,is⟩ := List.mem_filterMap.mp mz
    obtain ⟨mem,b⟩ := List.mem_filter.mp mem
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨o,-,-,e,size,zone⟩ := filed S D at_ b is
    simp only [Prod.mk.injEq] at e
    have := (S.files k _ (zone o.offset.val (Nat.le_refl _) (by omega))).1
    show a.headers ≤ n
    omega
  refine LayoutImage.pairs_apart (List.pairwise_cons.mpr ⟨fun z mz => ?_,List.pairwise_cons.mpr ⟨fun z mz => ?_,?_⟩⟩)
  · rcases List.mem_cons.mp mz with rfl|mz
    · exact .inl (by simp [LayoutImage.table])
    · have := each z mz; exact .inl (by simp only; omega)
  · have := each z mz; exact .inl (by simp only [LayoutImage.table]; omega)
  · rw [List.pairwise_filterMap]
    -- Rooms at different numbers have bytes of their own.
    unfold LayoutImage.solid
    refine List.pairwise_filter.mpr ?_
    rw [List.pairwise_iff_getElem]
    intro x y hx hy lt bx by_ ⟨n,m⟩ e ⟨n',m'⟩ e'
    obtain ⟨o,-,-,p,size,zone⟩ := filed S D (List.getElem?_eq_getElem hx) bx e
    obtain ⟨o',-,-,p',size',zone'⟩ := filed S D (List.getElem?_eq_getElem hy) by_ e'
    simp only [Prod.mk.injEq] at p p'
    have free := fun j lo hi => (S.files x j (zone j lo hi)).2.2 y (by omega)
    simp only [p.1,p.2,p'.1,p'.2]
    by_contra no
    have := free (max o.offset.val o'.offset.val) (by omega) (by omega)
    exact this (zone' _ (by omega) (by omega))

#print axioms files
#print axioms separate
#print axioms paged
#print axioms kept
#print axioms aligned
#print axioms mapped
#print axioms cleared
#print axioms reachable
#print axioms modest
end LayoutPlaces
