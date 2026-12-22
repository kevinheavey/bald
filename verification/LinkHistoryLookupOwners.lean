import LinkHistoryLookupDirectory

/-! A consumer using each SONAME once can apply the typed lookup
result without checking the combined table for duplicate symbols. -/
namespace LinkHistoryLookup
open LinkDelta.Dynamic
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry entries)
open Relr.Dynamic.Mixed (Image)

private theorem separate {es : List Entry} (unique : (keys es).Nodup) : Separated es := by
  induction es with
  | nil => simp [Separated]
  | cons e es ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp unique
    have absent {x : Entry} (mem : x ∈ es) : erase e.sym ≠ erase x.sym :=
      fun h => fresh (List.mem_map.mpr ⟨shape x,List.mem_map_of_mem mem,h.symm⟩)
    intro x mem y other eq
    rcases List.mem_cons.mp mem with rfl|m <;> rcases List.mem_cons.mp other with rfl|n
    · rfl
    · exact (absent n eq).elim
    · exact (absent m eq.symm).elim
    · exact ih rest x m y n eq

private theorem owner {os : List Image} {s : Symbol} (hit : s ∈ keys (entries os)) :
    s.owner ∈ os.map (·.dir.soname) := by
  obtain ⟨_,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨e,index,rfl⟩ := List.mem_map.mp mem
  obtain ⟨o,inScope,found⟩ := List.mem_flatMap.mp index
  obtain ⟨i,_,row⟩ := List.mem_filterMap.mp found
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp row
  exact List.mem_map.mpr ⟨o,inScope,rfl⟩

theorem distinct {l r : Files} {ks : List Position} {os : List Image}
    (placed : Placed l Position.reference ks os) (signed : ∀ k ∈ ks, Signed l r k.path)
    (names : (os.map (·.dir.soname)).Nodup) : (keys (entries os)).Nodup := by
  induction placed with
  | nil => simp [keys,entries]
  | @cons k b ks os lib file _ ih =>
    obtain ⟨_,_,other,_,⟨p⟩⟩ := signed k List.mem_cons_self
    cases Option.some.inj (file.symm.trans other)
    obtain ⟨fresh,names⟩ := List.nodup_cons.mp names
    let o := lib.place k.reference
    have left : (keys (entries [o])).Nodup := by
      unfold keys o
      rw [Library.place,shapes,lib.unique p.left]
      exact p.distinct
    have right := ih (fun j mem => signed j (List.mem_cons_of_mem _ mem)) names
    have append : keys (entries (o :: os)) = keys (entries [o]) ++ keys (entries os) := by
      simp only [keys,entries,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append]
    rw [append]
    refine List.nodup_append.mpr ⟨left,right,?_⟩
    rintro a first b second rfl
    have own : a.owner = o.dir.soname := List.mem_singleton.mp (owner first)
    have h := owner second
    rw [own] at h
    exact fresh h

theorem Context.typed {l r : Files} {ks : List Position} (ctx : Context l r ks)
    (signed : ∀ k ∈ ks, Signed l r k.path) (names : (ctx.left.map (·.dir.soname)).Nodup)
    (dw : Bool) {s t : Symbol} (ref : erase s = erase t) :
    decision dw (entries ctx.left) s = decision dw (entries ctx.right) t := by
  have first := distinct ctx.first signed names
  have second := (ctx.compatible.entries.map Shape.sym).nodup first
  exact ctx.compatible.choose (separate first) (separate second) dw ref

end LinkHistoryLookup
