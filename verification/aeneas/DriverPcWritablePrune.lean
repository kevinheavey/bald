import DriverPcWritableLayout
import DriverRoutePagesLayout
import RelroPlace
import DefaultStage
import DriverPcWritableFile

/-! A file-backed witness anywhere in a LOAD keeps it through pruning.
An empty trailing .bss therefore needs no fictitious file byte. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place
namespace DriverPcWritable
open LoadStage
open DriverRoutePages (Groups Filed)
open bald_layout_builtin_step.plain (Cursor Traits Rules)

def Payload (ss : List Step.Section) (g : Seg.Segment) : Prop :=
  ∃ (i : Nat) (x : Step.Section), g.first.val ≤ i ∧ i ≤ g.last.val ∧ ss[i]? = some x ∧ x.sh_type = 1#u32 ∧ 0 < x.size.val

def span (g : Seg.Segment) := (g.first.val,g.last.val,g.flags.val)

variable {ss ts : List Step.Section} {xs ys : Slice Step.Section} {order : Slice LoadBody.Id}
    {r : Rules} {T : Step.Section → Traits} {v w : alloc.vec.Vec Seg.Segment}
    {gs : List Step.Segment} {c d : bald_layout_builtin_step.plain.Cursor}

abbrev Placed (r : Rules) (T : Step.Section → Traits) (order : Slice LoadBody.Id)
    (v : alloc.vec.Vec Seg.Segment) (gs : List Step.Segment) (c d : bald_layout_builtin_step.plain.Cursor) (ss ts : List Step.Section) :=
  LoadLayout.Laid r T order (v.val.map opened).length (v.val.map opened) gs c d ss ts

theorem retained (l : Groups ss v) (pay : ∀ g ∈ v.val, Payload ss g)
    (lay : Placed r T order v gs c d ss ts) (headers : Std.U64) :
    (gs.map closed).map span = v.val.map span ∧
    ∀ g ∈ gs.map closed, DriverRoutePages.Keep ts headers g := by
  have length : gs.length = v.val.length := lay.length.trans (List.length_map _)
  have atIndex (k : Nat) (lt : k < gs.length) :
      span (closed gs[k]) = span (v.val[k]'(length ▸ lt)) ∧ DriverRoutePages.Keep ts headers (closed gs[k]) := by
    have vk := lt
    rw [length] at vk
    let g := v.val[k]
    have at_ : (v.val.map opened)[k]? = some (opened g) := by simp [g,vk]
    have hk : k < (v.val.map opened).length := by simpa using vk
    obtain ⟨map,_,room⟩ := lay.mapped k _ _ hk at_ (List.getElem?_eq_getElem lt)
    obtain ⟨i,x,lo,hi,atx,file,nz⟩ := pay g (List.getElem_mem vk)
    obtain ⟨y,aty,moved,_⟩ := lay.spread.each i x ⟨k,_,hk,at_,lo,Nat.lt_succ_of_le hi⟩ atx
    have type_ : y.sh_type = 1#u32 := by rw [moved.same]; exact file
    have zero : LoadPlace.zero y = false := by rw [LoadPlace.zero,type_]; decide
    have pos := lt_of_lt_of_le nz moved.size.1
    have stored := (map.stored _ _ lo hi aty zero).1
    have addr := (map.memory _ _ lo hi aty (by simp [LoadPlace.overlay,zero])).1
    have positive : 0 < gs[k].filesz.val := by unfold LoadBody.fin at stored; omega
    have yn : y.size ≠ 0#u64 := fun e => by rw [e] at pos; exact Nat.lt_irrefl _ pos
    refine ⟨by rw [map.same]; rfl,?_,le_trans room (by scalar_tac),?_,positive,.inr map.align.1⟩
    · rw [List.length_map,lay.spread.length,map.same]
      exact (DriverRoutePages.inside l g (List.getElem_mem vk)).2
    · apply Bool.or_eq_true_iff.mpr
      right
      rw [map.same]
      exact (LoadCounts.maps_iff _ _).mpr ⟨i,grouped y,lo,hi,by simp [aty],
        by simp [SectionLoads.owns,SectionLoads.zeroFill,grouped,yn,type_]⟩
  constructor
  · apply List.ext_getElem (by simp [length])
    intro k hk _
    simp only [List.length_map] at hk
    simpa using (atIndex k hk).1
  · intro g m
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mt
    exact (atIndex k hk).2

theorem prune (l : Groups ss v) (pay : ∀ g ∈ v.val, Payload ss g)
    (lay : Placed r T order v gs c d ss ts) (o : LoadBody.Ordered ys order ts) (nonempty : ss ≠ [])
    (base : Std.U64) (pos : 0 < c.offset.val)
    (list : w.val = closed (leading base c.offset) :: gs.map closed) :
    ∃ z finish, bald_layout_segments.omit_empty_loads w (over grouped ys) order d.offset c.offset = ok (z,finish) ∧
      finish.val ≤ d.offset.val ∧ z.val.map span = (1,0,4) :: v.val.map span ∧ ∀ g ∈ z.val, Filed g := by
  obtain ⟨eq,each⟩ := retained l pay lay c.offset
  have all_ : ∀ g ∈ w.val, DriverRoutePages.Keep ts c.offset g := by
    rw [list]
    refine List.forall_mem_cons.mpr ⟨?_,each⟩
    refine ⟨?_,?_,?_,pos,.inl rfl⟩
    · rw [List.length_map,lay.spread.length]; exact List.length_pos_iff.mpr nonempty
    · change 0 + c.offset.val ≤ _; scalar_tac
    · simp [LoadCounts.kept,closed,leading]
  obtain ⟨z,e,run,same,end_⟩ := LoadCounts.pruned w _ _ _ d.offset c.offset (ordered o)
    (fun g m => (all_ g m).last) (fun g m => (all_ g m).room)
  rw [List.filter_eq_self.mpr (fun g m => (all_ g m).keep)] at same
  refine ⟨z,e,run,by rw [end_]; exact min_le_left ..,?_,by rw [same]; exact fun g m => (all_ g m).filed⟩
  rw [same,list,List.map_cons,eq]; rfl

theorem tailCalls (l : Groups ss v) (rows : ∀ s ∈ ss, Row s)
    (lay : Placed r T order v gs c d ss ts) (o : LoadBody.Ordered ys order ts)
    (whole : ∀ (k : Nat) s, xs.val[k]? = some s → k ∈ order.val.map LoadBody.number)
    (others : LoadBody.Others order xs ys) (base file : Std.U64) :
    ∃ spot final_, bald_layout_builtin_step.relro.file_offset ys 0#u64 base = ok spot ∧
      bald_layout_unloaded.place (over DefaultCalls.filed ys) order file = ok (.Ok (),final_,file) := by
  have facts (s) (m : s ∈ ys.val) :
      s.flags.val.testBit 1 = true ∧ valid s.align.val ∧ s.addr.val + s.size.val ≤ Std.U64.max ∧
      (s.sh_type.val ≠ 8 → UScalar.val (ty := .U64) s.offset + s.size.val ≤ Std.U64.max) := by
    obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
    have lt := (List.getElem?_eq_some_iff.mp e).1
    rw [others.1] at lt
    obtain ⟨i,_,f⟩ := LayoutStage.position o (whole k _ (List.getElem?_eq_getElem lt))
    have at_ := f.trans e
    have hi := (List.getElem?_eq_some_iff.mp at_).1
    rw [lay.spread.length] at hi
    have x := List.getElem?_eq_getElem hi
    have live := (rows _ (List.getElem_mem hi)).loaded
    obtain ⟨g,mg,lo,high⟩ := l.every i (grouped ss[i]) (by simpa using hi) (by simp [hi]) live
    obtain ⟨j,jg⟩ := List.mem_iff_getElem?.mp mg
    have cov : LoadLayout.Covered (v.val.map opened) (v.val.map opened).length i :=
      ⟨j,opened g,by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp jg).1,
        by simp [jg],lo,Nat.lt_succ_of_le high⟩
    obtain ⟨t,et,moved,_,stored⟩ := lay.spread.back cov at_
    obtain rfl := Option.some.inj (et.symm.trans x)
    refine ⟨by rw [moved.same]; exact (allocated_bit _).mp live,
      by rw [moved.kinds.2.2]; exact (rows _ (List.getElem_mem hi)).aligned,?_,?_⟩
    · have := moved.at.2
      unfold LoadBody.fin bound at this
      rw [Std.U64.max_eq]; omega
    · intro a
      have z : LoadPlace.zero s = false := by simp [LoadPlace.zero,UScalar.eq_equiv]; exact a
      exact le_trans (stored z).2 (by scalar_tac)
  obtain ⟨spot,run,_⟩ := RelroPlace.search ys 0#u64 base (fun s m _ _ => (facts s m).2.2.1)
    (fun s m hit => (facts s m).2.2.2 hit.2.1)
  have valOut : (over DefaultCalls.filed ys).val = ys.val.map DefaultCalls.filed := by simp [over]
  have ord : FilePlaces.Order (over DefaultCalls.filed ys) order := by
    refine ⟨o.once,fun id mem => ?_⟩
    have m : (ys.val[LoadBody.number id]?) ∈ order.val.map fun id => ys.val[LoadBody.number id]? := List.mem_map_of_mem mem
    rw [o.row] at m
    obtain ⟨x,-,e⟩ := List.mem_map.mp m
    rw [valOut,List.length_map]
    exact (List.getElem?_eq_some_iff.mp e.symm).1
  obtain ⟨final_,go⟩ := fileUnchanged ord file (by
    rintro k s ⟨id,_,e⟩
    rw [valOut,List.getElem?_map,Option.map_eq_some_iff] at e
    obtain ⟨t,m,rfl⟩ := e
    have fact := facts t (List.mem_of_getElem? m)
    exact ⟨fact.1,two fact.2.1⟩)
  exact ⟨spot,final_,run,go⟩

#print axioms retained
#print axioms prune
#print axioms tailCalls
end DriverPcWritable
