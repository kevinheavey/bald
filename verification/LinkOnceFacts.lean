import LinkOnce

namespace LinkResolve.LinkOnce
open Relr.Elf Relr.Elf.Objects

variable {b : ByteArray} {f : FileInfo} {strings : Section} {r : Row}
  {key : List Nat → Nat} {file : Nat} {os : List Object} {g : Group}

theorem physical (m : r ∈ rows b f strings) :
    r.2 ∈ f.sections.toList ∧ r.2.index > 0 ∧
    nameAt b strings (number b (number b 40 8 + 64*r.2.index) 4) = .ok r.1 ∧
    suffix r.1 ≠ [] ∧ ordinary r.1 r.2.flags r.2.kind := by
  obtain ⟨s,atRow,selected⟩ := List.mem_filterMap.mp m
  unfold record at selected
  split at selected <;> try contradiction
  rename_i valid
  split at selected <;> try contradiction
  rename_i name spell
  split at selected <;> try contradiction
  rename_i good
  cases selected
  have pos := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp valid).1).1
  have ok := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp good).1).2
  exact ⟨atRow,of_decide_eq_true pos,spell,by simpa using ok,good⟩

theorem suffix_subset (name : List Nat) : suffix name ⊆ name :=
  List.Subset.trans (List.drop_subset ..)
    (List.Subset.trans (List.dropWhile_subset ..) (List.drop_subset ..))

theorem claims {x : LinkOnceEntry} (m : g ∈ x.claims os) :
    g.sections = x.members ∧ (g.signature = x.name ∨
      g.signature = x.shape.signature ∧ ∃ o ∈ os, ∃ y ∈ o.linkonce.singles,
        x.shape.signature = y.signature ∧ x.shape.kind = y.kind ∧
        x.shape.symbols ≠ [] ∧ x.shape.symbols.isPerm y.symbols) := by
  unfold LinkOnceEntry.claims LinkOnceEntry.keys at m
  split at m
  · rename_i shared
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨rfl,.inl rfl⟩
    obtain rfl := List.mem_singleton.mp m
    refine ⟨rfl,.inr ⟨rfl,?_⟩⟩
    have owner := ((Bool.and_eq_true ..).mp shared).2
    obtain ⟨o,found,tests⟩ := (Option.any_eq_true ..).mp owner
    obtain ⟨y,first,hit⟩ := (Option.any_eq_true ..).mp ((Bool.and_eq_true ..).mp tests).2
    refine ⟨o,List.mem_of_find?_eq_some found,y,List.mem_of_find?_eq_some first,?_⟩
    simpa [LinkOnceShape.matches,and_assoc] using hit
  · obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,.inl rfl⟩

theorem first_legacy {x : LinkOnceEntry} (shared : x.shared os) :
    ((os.flatMap (fun o => o.linkonce.entries)).find? (fun y => y.name == x.name)) = some x :=
  beq_iff_eq.mp ((Bool.and_eq_true ..).mp shared).1

theorem source {gs : List Group} {x : LinkOnceEntry}
    (m : x ∈ (read key file b f strings gs).entries) :
    ∃ r ∈ rows b f strings, x = entry key file (LinkBuckets.build Symbol.sect f.symbols.toList)
        (LinkFirst.build Prod.fst (rows b f strings)) r := by
  unfold read at m
  split at m
  · contradiction
  dsimp only at m
  split at m
  · contradiction
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨_,mem,rfl⟩

theorem companion_rows {rs : List Row} {name : List Nat} :
    (companions (LinkFirst.build Prod.fst rs) name).length ≤ 1 ∧ companions (LinkFirst.build Prod.fst rs) name ⊆ rs := by
  simp only [companions,LinkFirst.exact]
  split
  · constructor
    · exact Option.length_toList_le ..
    intro r m
    exact List.mem_of_find?_eq_some (by simpa using m)
  · simp

def fromRow (key : List Nat → Nat) (file : Nat) (b : ByteArray) (f : FileInfo)
    (strings : Section) (r : Row) :=
  entry key file (LinkBuckets.build Symbol.sect f.symbols.toList) (LinkFirst.build Prod.fst (rows b f strings)) r

theorem members (atRow : r ∈ rows b f strings)
    (claim : g ∈ (fromRow key file b f strings r).claims os) :
    g.sections.length ≤ 2 ∧ ∀ id ∈ g.sections, ∃ s ∈ f.sections.toList,
      0 < s.index ∧ id = s.index + LinkIndex.stride * file := by
  have info := companion_rows (rs := rows b f strings) (name := r.1)
  rw [(claims claim).1]
  simp only [fromRow,entry,List.length_map,List.length_cons]
  refine ⟨Nat.succ_le_succ info.1,?_⟩
  intro id mem
  obtain ⟨s,slot,rfl⟩ := List.mem_map.mp mem
  have source : s ∈ rows b f strings := by
    rcases List.mem_cons.mp slot with rfl | inside
    · exact atRow
    exact info.2 inside
  exact ⟨_,(physical source).1,(physical source).2.1,rfl⟩

end LinkResolve.LinkOnce
