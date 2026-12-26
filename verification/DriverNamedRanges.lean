import ImagePacking

/-! Ordinary, unmerged output sections with C identifiers. The packing proof allows
unused space at the end of any room. Here the final packing cursor supplies the
size for these rooms, and the input file and section numbers supply the order. -/
namespace SystemLink.Stages.DriverNamedRanges
open LayoutRooms

variable {l : LayoutResult} {mine : Nat → List Piece} {k : Nat} {r : LayoutRoom} {p : Place}

/-- Cursor after appending the parts, including their alignment gaps. -/
def cursor (n : Nat) (ps : List Piece) : Nat :=
  ps.foldl (fun a s => alignUp a s.align + s.size) n

private theorem terminal {n b : Nat} {ps : List Piece} (h : Chain n ps b) :
    cursor n ps = b := by
  induction h with
  | nil => rfl
  | cons e _ ih => unfold cursor at *; rw [List.foldl_cons,← e]; exact ih

/-- Direct objects, without link-order metadata or empty inputs in the named rooms.
Other rooms may contain linker tables, trailing space or empty inputs. -/
structure Ordinary (l : LayoutResult) (mine : Nat → List Piece) : Prop where
  packing : Packed l.rooms l.pieces mine
  distinct : (l.rooms.toList.map LayoutRoom.name).Nodup
  groups : ∀ s ∈ l.pieces, ∀ r, l.rooms[s.room]? = some r →
    spoken (outputName s.name) = true ∨ spoken r.name = true → outputName s.name = r.name
  direct : ∀ k r, l.rooms[k]? = some r → spoken r.name = true →
    ∀ s ∈ mine k, s.size ≠ 0 ∧ s.owner = none
  order : ∀ k r, l.rooms[k]? = some r → spoken r.name = true →
    (mine k).Pairwise fun s t => s.file < t.file ∨ s.file = t.file ∧ s.index < t.index
  extent : ∀ k r, l.rooms[k]? = some r → spoken r.name = true →
    r.pool = false ∧ r.size = cursor 0 (mine k) ∧ ∃ p, l.image.places[k]? = some p ∧ p.size = r.size

private theorem unique (h : Ordinary l mine) {j : Nat} {u : LayoutRoom}
    (a : l.rooms[k]? = some r) (b : l.rooms[j]? = some u) (e : r.name = u.name) : k = j := by
  apply h.distinct.eq_of_getElem?_eq
  · simpa using (Array.getElem?_eq_some_iff.mp a).1
  · simp [a,b,e]

theorem table (h : Ordinary l mine) (a : l.rooms[k]? = some r) (sp : spoken r.name = true) :
    LayoutRooms.Table l.rooms l.pieces r.name k r := by
  refine ⟨a,rfl,?_,?_⟩
  · have count := h.distinct.count_of_mem (List.mem_map_of_mem (f := LayoutRoom.name)
      (List.mem_of_getElem? (by simpa using a : l.rooms.toList[k]? = some r)))
    rw [List.count_eq_length_filter,List.filter_map,List.length_map] at count
    exact Nat.le_of_eq count
  · intro s ms _
    constructor
    · intro e
      obtain ⟨u,b⟩ := h.packing.homes s ms
      exact unique h b a ((h.groups s ms u b (.inl (e.symm ▸ sp))).symm.trans e)
    · intro eq
      exact h.groups s ms r (by rw [eq,a]) (.inr sp)

theorem named (h : Ordinary l mine) (a : l.rooms[k]? = some r) (sp : spoken r.name = true) :
    LayoutResult.Named l mine k r := by
  obtain ⟨_,size,place⟩ := h.extent k r a sp
  obtain ⟨b,_,c⟩ := h.packing.chain k r a
  have direct := h.direct k r a sp
  refine ⟨by rw [size,terminal c]; exact c,?_,place,.inl ⟨?_,?_⟩⟩
  · suffices ∀ (ps : List Piece) n, (∀ s ∈ ps, s.size ≠ 0) → calm n ps from
      this _ _ fun s m => (direct s m).1
    intro ps
    induction ps with
    | nil => intro n _; trivial
    | cons s ps ih =>
      intro n all
      exact ⟨fun z => absurd z (all s (by simp)),ih _ fun t m => all t (by simp [m])⟩
  · apply List.any_eq_false.mpr
    intro s ms
    simp [LayoutResult.owner,(direct s ms).2]
  · refine (h.order k r a sp).imp fun {s t} before _ _ => ?_
    rcases before with lt|⟨eq,lt⟩
    · simp [ordered,Nat.ne_of_gt lt,Nat.not_lt.mpr (Nat.le_of_lt lt)]
    · simp [ordered,eq,Nat.le_of_lt lt]

/-- Both directions, including the check for a named room with no corresponding input. -/
theorem ranges (h : Ordinary l mine) : l.ranges = true := by
  apply LayoutResult.ranges_of h.packing
  · intro s ms _ sp
    obtain ⟨u,a⟩ := h.packing.homes s ms
    have same := h.groups s ms u a (.inl sp)
    rw [same] at sp ⊢
    exact ⟨_,_,table h a sp,.inr (named h a sp)⟩
  · intro j u q pair _ _ sp
    unfold LayoutImage.all at pair
    rw [List.getElem?_zip_eq_some] at pair
    simp only [Array.getElem?_toList] at pair
    have n := named h pair.1 sp
    obtain ⟨w,at_,size⟩ := n.place
    obtain rfl := Option.some.inj (at_.symm.trans pair.2)
    refine ⟨by rw [size]; exact n.chain,fun s m => ?_⟩
    obtain ⟨ms,home⟩ := h.packing.member.mp m
    exact h.groups s ms u (by rw [home,pair.1]) (.inr sp)

/-- Lookup by name selects exactly the indexed room used for the part addresses. -/
theorem called (h : Ordinary l mine) (a : l.rooms[k]? = some r)
    (b : l.image.places[k]? = some p) (nz : p.size ≠ 0) : l.called r.name = some p := by
  unfold LayoutResult.called
  cases got : (l.image.all l.rooms).find? fun (u,q) => u.name == r.name && q.size != 0 with
  | none =>
    have mem : (r,p) ∈ l.image.all l.rooms := by
      apply List.mem_iff_getElem?.mpr
      exact ⟨k,by simp [LayoutImage.all,List.getElem?_zip_eq_some,a,b]⟩
    have := List.find?_eq_none.mp got _ mem
    simp [nz] at this
  | some pair =>
    obtain ⟨u,q⟩ := pair
    obtain ⟨j,row⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some got)
    unfold LayoutImage.all at row
    rw [List.getElem?_zip_eq_some] at row
    simp only [Array.getElem?_toList] at row
    have yes := List.find?_some got
    simp only [Bool.and_eq_true,beq_iff_eq] at yes
    have eq := yes.1
    obtain rfl := unique h row.1 a eq
    exact row.2.symm.trans b

/-- The same half-open interval governs the boundary check and every observed
piece address. Its right endpoint is the aligned packing cursor, not the sum
of input sizes. -/
theorem bounds (h : Ordinary l mine) (a : l.rooms[k]? = some r) (sp : spoken r.name = true)
    (b : l.image.places[k]? = some p) (nz : p.size ≠ 0) (start stop : Nat) :
    (l.bounds r.name start (some stop) = true ↔ start = p.addr ∧ stop = p.addr + cursor 0 (mine k)) ∧
    ∀ s ∈ l.pieces, outputName s.name = r.name →
      l.address s = p.addr + s.offset ∧ p.addr ≤ l.address s ∧ l.address s + s.size ≤ p.addr + p.size := by
  obtain ⟨_,end_,q,at_,size⟩ := h.extent k r a sp
  obtain rfl := Option.some.inj (at_.symm.trans b)
  constructor
  · simp [LayoutResult.bounds,called h a b nz,size,end_]
  · intro s ms eq
    obtain ⟨u,atRoom⟩ := h.packing.homes s ms
    have home := unique h atRoom a ((h.groups s ms u atRoom (.inl (eq.symm ▸ sp))).symm.trans eq)
    have inside := (named h a sp).chain.inside s (h.packing.member.mpr ⟨ms,home⟩)
    obtain ⟨lt,get⟩ := Array.getElem?_eq_some_iff.mp b
    unfold LayoutResult.address
    rw [home,getElem!_pos l.image.places k lt,get]
    exact ⟨rfl,by omega,by omega⟩

private theorem splitName (s pat : String) :
    ∃ t, (pat ++ s).dropPrefix? pat = some t ∧ t.copy = s := by
  cases e : (pat ++ s).dropPrefix? pat with
  | none =>
    have h := (String.Slice.dropPrefix?_eq_none_iff (s := (pat ++ s).toSlice) (pat := pat)).mp e
    simp [String.startsWith_toSlice] at h
  | some t =>
    have h := String.eq_append_of_dropPrefix?_string_eq_some e
    simp at h; exact ⟨t,rfl,h.symm⟩

private theorem noStart (s : String) : ("__stop_" ++ s).dropPrefix? "__start_" = none := by
  apply (String.Slice.dropPrefix?_eq_none_iff (s := ("__stop_" ++ s).toSlice) (pat := "__start_")).mpr
  rw [String.startsWith_toSlice, String.startsWith_string_eq_false_iff,String.toList_append]
  change ¬ ['_', '_', 's', 't', 'a', 'r', 't', '_'] <+: ['_', '_', 's', 't', 'o', 'p', '_'] ++ s.toList
  simp

/-- When both names are requested, the linker-name condition determines the
two values uniquely, even if the supplied names have incorrect values. -/
theorem paired (h : Ordinary l mine) (a : l.rooms[k]? = some r)
    (b : l.image.places[k]? = some p) (nz : p.size ≠ 0) {x : LayoutInput} {start stop : Nat}
    (request : x.names = ["__stop_" ++ r.name,"__start_" ++ r.name])
    (values : l.names = [("__stop_" ++ r.name,stop),("__start_" ++ r.name,start)]) :
    l.named x = true ↔ start = p.addr ∧ stop = p.addr + p.size := by
  obtain ⟨s,starts,hs⟩ := splitName r.name "__start_"
  obtain ⟨t,stops,ht⟩ := splitName r.name "__stop_"
  simp [LayoutResult.named,values,request,noStart,starts,stops,hs,ht,
    LayoutResult.bounds,called h a b nz]
  <;> grind

/-- With arbitrary other linker names and either request order, recover the
two edge lookups used by the meaning of the file. Only the map correspondence
from the layout join is needed, without assuming its other conditions. -/
theorem edges (h : Ordinary l mine) (a : l.rooms[k]? = some r)
    (b : l.image.places[k]? = some p) (nz : p.size ≠ 0) {x : LayoutInput}
    (ok : l.named x = true) (distinct : (l.names.map Prod.fst).Nodup)
    (low : "__start_" ++ r.name ∈ x.names) (high : "__stop_" ++ r.name ∈ x.names)
    {places : Meaning.Places} (edge : places.edge = Std.HashMap.ofList l.names) :
    places.edge["__start_" ++ r.name]? = some p.addr ∧
    places.edge["__stop_" ++ r.name]? = some (p.addr + p.size) := by
  unfold LayoutResult.named at ok
  rw [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  rw [← ok.1] at low high
  obtain ⟨⟨_,start⟩,ms,rfl⟩ := List.mem_map.mp low
  obtain ⟨⟨_,stop⟩,mt,rfl⟩ := List.mem_map.mp high
  obtain ⟨s,starts,hs⟩ := splitName r.name "__start_"
  obtain ⟨t,stops,ht⟩ := splitName r.name "__stop_"
  have lo := ok.2 _ ms
  have hi := ok.2 _ mt
  simp [starts,hs,LayoutResult.bounds,called h a b nz] at lo
  simp [noStart,stops,ht,called h a b nz] at hi
  have one := (List.pairwise_map.mp distinct).imp fun ne => beq_eq_false_iff_ne.mpr ne
  rw [edge,← hi,← lo.1]
  exact ⟨Std.HashMap.getElem?_ofList_of_mem (k := "__start_" ++ r.name) (by simp) one ms,
    Std.HashMap.getElem?_ofList_of_mem (k := "__stop_" ++ r.name) (by simp) one mt⟩

#print axioms edges

#print axioms ranges
#print axioms bounds
#print axioms paired
end SystemLink.Stages.DriverNamedRanges
