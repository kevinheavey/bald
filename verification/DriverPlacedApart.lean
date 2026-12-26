import ImageStageJoin
import DriverOwesJoinStatic

/-! The overlap field of DriverOwesJoin.Layout for ordinary memory.
Use only the solid rooms. A nonempty piece in a ghost room (TLS BSS)
needs the separate TLS argument in ImageStageJoin. -/
namespace SystemLink.Stages.DriverPlacedApart
open Meaning

variable {l : LayoutResult} {c : Case} {kept : Section → Bool}

/-- Check the final memory extent, including any padding, at the actual room index. -/
def inside (l : LayoutResult) : Bool :=
  l.pieces.all fun s => s.size == 0 || ((l.image.all l.rooms)[s.room]?).any fun (r,p) =>
    !r.ghost && s.offset + s.size ≤ p.size

structure Geometry (l : LayoutResult) : Prop where
  bounded : inside l = true
  offsets : LayoutRooms.separate l.rooms l.pieces [] = true
  rooms : LayoutImage.apart ((l.image.solid l.rooms).map fun (_,p) => (p.addr,p.size)) = true

/-- Reuse the layout checks when available. Slots and tables may occupy
the same rooms, but their offsets need not appear in the section proof. -/
theorem Geometry.ofChecks {extras : List (Extra × Nat × Nat)}
    (ordinary : l.rooms.all (fun r => !r.ghost) = true)
    (fits : LayoutRooms.fits l.rooms l.pieces = true)
    (kept : l.image.kept l.rooms = true)
    (localCheck : LayoutRooms.separate l.rooms l.pieces extras = true)
    (globalCheck : l.image.separate l.rooms = true) : Geometry l := by
  refine ⟨?_,?_,(Bool.and_eq_true_iff.mp globalCheck).1⟩
  · unfold inside
    rw [List.all_eq_true]
    intro s mem
    obtain ⟨r,hr,fit⟩ := of_any (List.all_eq_true.mp fits s mem)
    simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
    have bound := fit.2
    unfold LayoutImage.kept at kept
    simp only [Bool.and_eq_true,beq_iff_eq] at kept
    have lt := (Array.getElem?_eq_some_iff.mp hr).1
    have lt' : s.room < l.image.places.size := by omega
    let p := l.image.places[s.room]
    have seat : (l.image.all l.rooms)[s.room]? = some (r,p) := by
      unfold LayoutImage.all
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simpa using hr,by simp [p]⟩
    have size := List.all_eq_true.mp kept.2 (r,p) (List.mem_of_getElem? seat)
    have solid := Array.all_eq_true_iff_forall_mem.mp ordinary r (Array.mem_of_getElem? hr)
    rw [seat]
    refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨solid,decide_eq_true ?_⟩))
    simp only at size
    split at size
    · exact Nat.le_trans bound (of_decide_eq_true size)
    · rw [beq_iff_eq.mp size]; exact bound
  · unfold LayoutRooms.separate at localCheck ⊢
    rw [List.all_eq_true]
    intro k mem
    have pairs := LayoutImage.apart_pairs (List.all_eq_true.mp localCheck k mem)
    simp only [List.filterMap_nil,List.append_nil]
    exact LayoutImage.pairs_apart (List.pairwise_append.mp pairs).1

/-- Compare occurrences, even when their values happen to be identical. -/
private theorem compareAt {α : Type} {xs : List α} {R : α → α → Prop}
    (pairs : xs.Pairwise R) {m n : Nat} {s t : α}
    (hs : xs[m]? = some s) (ht : xs[n]? = some t) (ne : m ≠ n) : R s t ∨ R t s := by
  obtain ⟨hm,rfl⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hn,rfl⟩ := List.getElem?_eq_some_iff.mp ht
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact .inl (List.pairwise_iff_getElem.mp pairs m n hm hn lt)
  · exact .inr (List.pairwise_iff_getElem.mp pairs n m hn hm gt)

private theorem Geometry.place (g : Geometry l) {s : Piece} (mem : s ∈ l.pieces)
    (full : s.size ≠ 0) :
    ∃ r p, (l.image.all l.rooms)[s.room]? = some (r,p) ∧ r.ghost = false ∧
      s.offset + s.size ≤ p.size ∧ l.address s = p.addr + s.offset := by
  have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp g.bounded s mem)).resolve_left
    (fun e => full (beq_iff_eq.mp e))
  obtain ⟨⟨r,p⟩,at_,ok⟩ := of_any h
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
  refine ⟨r,p,at_,ok.1,ok.2,?_⟩
  unfold LayoutImage.all at at_
  have hp : l.image.places[s.room]? = some p := by
    simpa using (List.getElem?_zip_eq_some.mp at_).2
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp hp
  unfold LayoutResult.address
  rw [getElem!_pos l.image.places s.room lt]

theorem Geometry.pieces (g : Geometry l) {m n : Nat} {s t : Piece}
    (hs : l.pieces[m]? = some s) (ht : l.pieces[n]? = some t) (ne : m ≠ n)
    (fs : s.size ≠ 0) (ft : t.size ≠ 0) :
    l.address s + s.size ≤ l.address t ∨ l.address t + t.size ≤ l.address s := by
  obtain ⟨r,p,hp,solid,bound,addr⟩ := g.place (List.mem_of_getElem? hs) fs
  obtain ⟨u,q,hq,solid',bound',addr'⟩ := g.place (List.mem_of_getElem? ht) ft
  rw [addr,addr']
  by_cases same : s.room = t.room
  · have eq : p = q := congrArg Prod.snd (Option.some.inj (hp.symm.trans (same ▸ hq)))
    subst q
    have lt : s.room < l.rooms.size := by
      unfold LayoutImage.all at hp
      simpa using (List.getElem?_eq_some_iff.mp (List.getElem?_zip_eq_some.mp hp).1).1
    have here := List.all_eq_true.mp g.offsets s.room (List.mem_range.mpr lt)
    have pairs := List.pairwise_map.mp (List.pairwise_append.mp (LayoutImage.apart_pairs here)).1
    unfold LayoutRooms.row at pairs
    have pairs := (List.Perm.pairwise_iff (fun h => by omega) (List.mergeSort_perm _ _)).mp pairs
    rcases compareAt (List.pairwise_filter.mp pairs) hs ht ne with h|h
    · have := h (by simp [fs]) (by simp [same,ft]); simp only at this; omega
    · have := h (by simp [same,ft]) (by simp [fs]); simp only at this; omega
  · have pairs := List.pairwise_filter.mp (List.pairwise_map.mp (LayoutImage.apart_pairs g.rooms))
    have fp : p.size ≠ 0 := by omega
    have fq : q.size ≠ 0 := by omega
    rcases compareAt pairs hp hq same with h|h
    · have := h (by simp [fp,solid]) (by simp [fq,solid']); simp only at this; omega
    · have := h (by simp [fq,solid']) (by simp [fp,solid]); simp only at this; omega

/-- The placement rows need only cover the sections tested by Case.apart.
Other stages may supply addresses for merged constants and unwind data. -/
structure Placed (c : Case) (kept : Section → Bool) (l : LayoutResult) : Prop where
  parts : l.pieces.map (·.toLayoutPart) = (placed c.program kept).map (.of c.program)
  covers : ∀ i a, (i,a) ∈ c.present → Case.whole (c.data i) = true → (c.data i).size ≠ 0 →
    (i,a) ∈ l.rows c.program kept

private theorem Placed.piece (h : Placed c kept l) {i a : Nat}
    (mem : (i,a) ∈ c.present) (one : Case.whole (c.data i) = true) (full : (c.data i).size ≠ 0) :
    ∃ (k : Nat) (s : Piece), (placed c.program kept)[k]? = some i ∧ l.pieces[k]? = some s ∧
      a = l.address s ∧ (c.data i).size = s.size := by
  obtain ⟨⟨j,s⟩,m,e⟩ := List.mem_map.mp (h.covers i a mem one full)
  cases e
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp m
  rw [List.getElem?_zip_eq_some] at at_
  refine ⟨k,s,at_.1,at_.2,rfl,?_⟩
  have part := congrArg (·[k]?) h.parts
  simp only [List.getElem?_map,at_.1,at_.2,Option.map_some,Option.some.injEq] at part
  rw [data_source]
  exact congrArg LayoutPart.size part.symm

private def spans (c : Case) (keep : Contribution → Bool) :=
  c.present.filterMap fun (i,a) =>
    let d := c.data i
    if d.size != 0 && Case.whole d && keep d then some (a,d.size) else none

/-- All ordinary pieces live in one disjoint memory space. This covers both
filters of Case.apart without needing a TLS template or program headers. -/
theorem apart (h : Placed c kept l) (g : Geometry l) : c.apart = true := by
  have numbers : c.present.Pairwise fun s t => s.1 ≠ t.1 := by
    unfold Case.present
    rw [List.pairwise_filterMap]
    refine List.nodup_range.imp fun {i j} ne s hs t ht => ?_
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp hs
    obtain ⟨b,_,rfl⟩ := Option.map_eq_some_iff.mp ht
    exact ne
  have check (keep : Contribution → Bool) :
      let sorted := (spans c keep).mergeSort fun s t => s.1 ≤ t.1
      (sorted.zip (sorted.drop 1)).all (fun (s,t) => s.1+s.2 ≤ t.1) = true := by
    refine follow (fun s mem => ?_) ?_
    · obtain ⟨⟨i,a⟩,_,is⟩ := List.mem_filterMap.mp mem
      simp only at is
      split at is
      · next ok => cases is; simp only [Bool.and_eq_true,bne_iff_ne] at ok; exact ok.1.1
      · cases is
    · unfold spans
      rw [List.pairwise_filterMap]
      refine numbers.imp_of_mem fun {s t} ms mt ne u hu v hv => ?_
      simp only at hu hv
      split at hu
      case isFalse => cases hu
      next su =>
      split at hv
      case isFalse => cases hv
      next tv =>
      cases hu; cases hv
      simp only [Bool.and_eq_true,bne_iff_ne] at su tv
      obtain ⟨m,x,im,hm,ax,sx⟩ := h.piece ms su.1.2 su.1.1
      obtain ⟨n,y,jn,hn,ay,sy⟩ := h.piece mt tv.1.2 tv.1.1
      have diff : m ≠ n := fun eq => ne (Option.some.inj (im.symm.trans (eq ▸ jn)))
      simp only [ax,ay,sx,sy]
      exact g.pieces hm hn diff (sx ▸ su.1.1) (sy ▸ tv.1.1)
  exact Bool.and_eq_true_iff.mpr ⟨check (fun d => !(d.zero && d.tls)),check (·.tls)⟩

theorem layout (h : Placed c kept l) (g : Geometry l)
    (listed : c.listed = true) (required : c.required = true) (enters : c.enters = true)
    (ranges : c.ranges = true) (walked : c.walked = true) (headers : c.headers = true)
    (stepped : c.stepped = true) (pages : c.pages = true) : LinkReference.Equivalence.DriverOwesJoin.Layout c :=
  ⟨listed,apart h g,required,enters,ranges,walked,headers,stepped,pages⟩

#print axioms Geometry.ofChecks
#print axioms Geometry.pieces
#print axioms apart
#print axioms layout
end SystemLink.Stages.DriverPlacedApart
