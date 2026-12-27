import DriverRoutePages

/-! GNU LOAD grouping for code and writable data. An empty NOBITS
host can still be in the order when the address pass runs. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverPcWritable
open LoadStage
open DriverRoutePages (Groups policy inside)

structure Row (s : Step.Section) : Prop where
  flags : s.flags = 6#u64 ∨ s.flags = 3#u64
  kind : s.sh_type = 1#u32 ∨ (s.sh_type = 8#u32 ∧ s.flags = 3#u64 ∧ s.size.val = 0)
  aligned : valid s.align.val

variable {ss : List Step.Section} {xs : Slice Step.Section} {order : Slice LoadBody.Id}
  {v : alloc.vec.Vec Seg.Segment}

theorem Row.loaded {s : Step.Section} (d : Row s) : LoadStage.loaded s := by
  rw [allocated_bit]
  rcases d.flags with f|f <;> rw [f] <;> decide

theorem usual (d : ∀ s ∈ ss, Row s) : Usual ss := by
  refine ⟨fun s m => (d s m).aligned,fun _ _ s _ _ f _ _ => (d s (List.mem_of_getElem? f)).loaded,?_,?_,?_⟩
  · intro s m _ w
    change (s.flags &&& 1#u64 != 0#u64) = true at w
    rcases (d s m).flags with f|f
    · rw [f] at w; exact absurd w (by decide)
    · rw [f]; decide
  · intro s m _ z
    rcases (d s m).kind with f|⟨_,w,_⟩
    · rw [LoadPlace.zero,f] at z; exact absurd z (by decide)
    · change (s.flags &&& 1#u64 != 0#u64) = true
      rw [w]; decide
  · intro _ _ _ t _ _ h _ _ _
    apply (overlay_bits t).mpr
    rintro ⟨bit,_⟩
    rcases (d t (List.mem_of_getElem? h)).flags with f|f <;> rw [f] at bit <;> exact absurd bit (by decide)

theorem build (row : LoadBody.Ordered xs order ss) (d : ∀ s ∈ ss, Row s)
    (base : Std.U64) (starts : Slice (String × Std.U64)) (empty : starts.val = []) :
    ∃ v, bald_layout_segments.default_segments (over grouped xs) order policy = ok v ∧ Groups ss v ∧
      bald_layout_segments.build_load_segments () (over grouped xs) order (.Normal,.X86_64,false)
        true 4096#u64 starts (false,false,false) (false,none,true,base) = ok (v,false) := by
  have u := usual d
  exact LoadBuild.built (ss := ss.map grouped) {
    front := fun i j s t lt f g al => by
      obtain ⟨x,h,rfl⟩ : ∃ x, ss[i]? = some x ∧ grouped x = s := by simpa using f
      exact (d x (List.mem_of_getElem? h)).loaded
    split := List.forall_mem_map.mpr u.split
    zeros := List.forall_mem_map.mpr u.zeros } (ordered row) () .X86_64 false false true 4096#u64 base starts empty

theorem permission (d : ∀ s ∈ ss, Row s) (l : Groups ss v)
    (g) (m : g ∈ v.val) (i : Nat) (x) (lo : g.first.val ≤ i) (hi : i ≤ g.last.val)
    (f : ss[i]? = some x) : SectionLoads.perm (grouped x) = g.flags :=
  flags_exact (r := policy) (usual d) rfl (l.each g m).1 (j := i)
    ⟨lo,hi,by simp [f],(d x (List.mem_of_getElem? f)).loaded⟩

/-- A payload witness may be anywhere in the interval, including before
an empty last section. The header LOAD is counted separately. -/
theorem count (row : LoadBody.Ordered xs order ss) (l : Groups ss v)
    (payload : ∀ g ∈ v.val, ∃ (i : Nat) (x : Step.Section), g.first.val ≤ i ∧ i ≤ g.last.val ∧ ss[i]? = some x ∧
      x.sh_type = 1#u32 ∧ 0 < x.size.val) (apart : Bool) :
    ∃ n, bald_layout_segments.mapped_load_count v.slice (over grouped xs) order (!apart) = ok n ∧
      n.val = v.val.length ∧ n.val ≤ order.val.length := by
  obtain ⟨n,run,eq⟩ := LoadCounts.counted v.slice _ _ _ (!apart) (ordered row) fun s ms => (l.each s ms).2
  have all_ : ∀ p ∈ v.val.zipIdx, (p.2 == 0 && !apart || LoadCounts.maps (ss.map grouped) p.1) = true := by
    rintro ⟨s,i⟩ mp
    have ms := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp mp)
    obtain ⟨j,x,lo,hi,f,file,pos⟩ := payload s ms
    have nz : x.size ≠ 0#u64 := fun e => by rw [e] at pos; exact Nat.lt_irrefl _ pos
    exact Bool.or_eq_true_iff.mpr (.inr ((LoadCounts.maps_iff _ _).mpr
      ⟨j,grouped x,lo,hi,by simp [f],by simp [SectionLoads.owns,SectionLoads.zeroFill,grouped,nz,file]⟩))
  have size : n.val = v.val.length := eq.trans ((List.countP_eq_length.mpr all_).trans List.length_zipIdx)
  refine ⟨n,run,size,?_⟩
  rw [size,row.length]
  exact HeadStage.count (inside l) l.order

/-- The segment containing the least remaining section must be first. -/
private theorem head {gs : List Seg.Segment} {i : Nat} {g : Seg.Segment}
    (order_ : gs.Pairwise fun a b => a.last.val < b.first.val)
    (lower : ∀ a ∈ gs, i ≤ a.last.val) (m : g ∈ gs) (le : g.first.val ≤ i) :
    ∃ rest, gs = g :: rest := by
  obtain ⟨a,rest,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem m)
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨_,rfl⟩
  have := (List.pairwise_cons.mp order_).1 g m
  have := lower a (by simp)
  omega

/-- The two writable hosts share a LOAD. The first has file type
PROGBITS, so there is no zero-fill boundary between them. -/
theorem pair {x y z : Step.Section} (d : ∀ s ∈ [x,y,z], Row s) (l : Groups [x,y,z] v)
    (rx : x.flags = 6#u64) (rw : y.flags = 3#u64) (tail : z.flags = 3#u64) (file : y.sh_type = 1#u32) :
    ∃ a b, v.val = [a,b] ∧ a.first.val = 0 ∧ a.last.val = 0 ∧ a.flags = 5#u32 ∧
      b.first.val = 1 ∧ b.last.val = 2 ∧ b.flags = 6#u32 := by
  have px : SectionLoads.perm (grouped x) = 5#u32 := by
    apply UScalar.eq_of_val_eq
    rw [perm_access,show (grouped x).flags = 6#u64 from rx]; decide
  have py : SectionLoads.perm (grouped y) = 6#u32 := by
    apply UScalar.eq_of_val_eq
    rw [perm_access,show (grouped y).flags = 3#u64 from rw]; decide
  have pz : SectionLoads.perm (grouped z) = 6#u32 := by
    apply UScalar.eq_of_val_eq
    rw [perm_access,show (grouped z).flags = 3#u64 from tail]; decide
  have lx := (d x (by simp)).loaded
  have ly := (d y (by simp)).loaded
  have lz := (d z (by simp)).loaded
  obtain ⟨a,ma,fa,ha⟩ := l.every 0 (grouped x) (by simp) rfl lx
  obtain ⟨b,mb,fb,hb⟩ := l.every 1 (grouped y) (by simp) rfl ly
  have pa := (permission d l a ma 0 x fa ha rfl).symm.trans px
  have pb := (permission d l b mb 1 y fb hb rfl).symm.trans py
  have la : a.last.val = 0 := by
    by_contra! h
    have bad := (permission d l a ma 1 y (by omega) (by omega) rfl).trans pa
    exact absurd (py.symm.trans bad) (by decide)
  have lb : b.last.val = 2 := by
    have hi : b.last.val < 3 := (inside l b mb).2
    have lo := l.together 1 (grouped y) (grouped z) (by simp) rfl rfl ly lz (py.trans pz.symm)
      (by simp [SectionLoads.zeroTail,SectionLoads.zeroFill,grouped,file]) b mb fb hb
    omega
  obtain ⟨gs,hgs⟩ := head l.order (fun _ _ => Nat.zero_le _) ma fa
  have ord := l.order
  rw [hgs] at ord
  obtain ⟨after,ordered_⟩ := List.pairwise_cons.mp ord
  have mem : b ∈ gs := by
    rw [hgs,List.mem_cons] at mb
    rcases mb with rfl|m
    · omega
    · exact m
  have lower : ∀ g ∈ gs, 1 ≤ g.last.val := by
    intro g m
    have := after g m
    have := (inside l g (by rw [hgs]; exact .tail _ m)).1
    omega
  have := after b mem
  obtain ⟨rest,hrest⟩ := head ordered_ lower mem fb
  have empty : rest = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro g m
    rw [hrest] at ordered_
    have := (List.pairwise_cons.mp ordered_).1 g m
    obtain ⟨le,lt⟩ := inside l g (by rw [hgs,hrest]; exact .tail _ (.tail _ m))
    change g.last.val < 3 at lt
    omega
  exact ⟨a,b,by rw [hgs,hrest,empty],by omega,la,pa,by omega,lb,pb⟩

#print axioms Row.loaded
#print axioms usual
#print axioms build
#print axioms permission
#print axioms count
#print axioms pair
end DriverPcWritable
