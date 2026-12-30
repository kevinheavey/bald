import MachoLinkEnds

/-! The files of a link in the order in which the Lean linker reads them, after it has given their unwind records relocations (`ObjectFile.explicit`). -/
namespace MachoLink
open CoreLink

theorem each_ok {α β : Type} {f : α → Result β} : ∀ {l : List α} {l' : List β}, l.mapM f = .ok l' → l'.length = l.length ∧ ∀ (i : Nat) a, l[i]? = some a → ∃ b, l'[i]? = some b ∧ f a = .ok b
  | [], l', h => by rw [List.mapM_nil] at h; cases h; exact ⟨rfl,by simp⟩
  | a :: l, l', h => by
    rw [List.mapM_cons] at h
    obtain ⟨b,one,h⟩ := bind_ok.mp h
    obtain ⟨bs,more,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨len,at_⟩ := each_ok more
    refine ⟨by simp [len],fun i x hx => ?_⟩
    cases i with
    | zero => simp at hx; subst hx; exact ⟨b,rfl,one⟩
    | succ i => exact at_ i x (by simpa using hx)

/-- Other files see the same definitions. -/
theorem ObjectFile.Grown.defines {g f : ObjectFile} (h : g.Grown f) : f.defines.offers = g.defines.offers := by
  obtain ⟨l,is,own⟩ := h.added
  apply Array.toList_inj.mp
  change ((f.symbols.mapIdx _).filterMap id).toList = ((g.symbols.mapIdx _).filterMap id).toList
  simp only [Array.toList_filterMap,Array.toList_mapIdx]
  rw [is,List.mapIdx_append,List.filterMap_append]
  refine (List.append_right_eq_self).mpr (List.filterMap_eq_nil_iff.mpr fun x hx => ?_)
  obtain ⟨i,lt,rfl⟩ := List.mem_mapIdx.mp hx
  have : l[i].claim = none := by unfold Symbol.claim; rw [(own _ (List.getElem_mem lt)).1]; rfl
  simp [this]

theorem offers_congr {ss ts : List (Summary Claim)} (h : ss.map (·.offers) = ts.map (·.offers)) (n : String) : offersOf ss n = offersOf ts n := by
  have by_offers : ∀ ss : List (Summary Claim), offersOf ss n = (ss.map (·.offers)).zipIdx.flatMap fun (os,i) => (os.toList.filter (·.name == n)).map (i,·) := fun ss => by
    unfold offersOf; rw [List.zipIdx_map,List.flatMap_map]; rfl
  rw [by_offers,by_offers,h]

/-- `read` before that step, and `now` after it. -/
theorem Resolved.From.explicit {r : Resolved} {lax : Bool} {read : List ObjectFile} {to_ : Nat → Nat} (h : r.From lax read to_) {files : Array ObjectFile} (run : r.files.mapM ObjectFile.explicit = .ok files) :
    ∃ now : List ObjectFile, now.length = read.length ∧ (∀ (i : Nat) f, read[i]? = some f → ∃ g, now[i]? = some g ∧ f.explicit = .ok g) ∧ ({ r with files } : Resolved).From lax now to_ := by
  have run : r.files.toList.mapM ObjectFile.explicit = .ok files.toList := by
    rw [Array.mapM_eq_mapM_toList] at run
    obtain ⟨l,run,e⟩ : ∃ l, r.files.toList.mapM ObjectFile.explicit = .ok l ∧ files = l.toArray := by
      cases x : r.files.toList.mapM ObjectFile.explicit with
      | error e => rw [x] at run; cases run
      | ok l => rw [x] at run; cases run; exact ⟨l,rfl,rfl⟩
    rw [run,e]
  obtain ⟨len,each⟩ := each_ok run
  have same (p : Nat) (f : ObjectFile) (at_ : r.files[p]? = some f) : ∃ g, files[p]? = some g ∧ f.explicit = .ok g := by
    obtain ⟨g,hg,e⟩ := each p f (by simpa using at_); exact ⟨g,by simpa using hg,e⟩
  let now := (List.range read.length).map fun i => files[to_ i]!
  have now_ (i : Nat) (f : ObjectFile) (at_ : read[i]? = some f) : ∃ g, now[i]? = some g ∧ f.explicit = .ok g ∧ files[to_ i]? = some g := by
    obtain ⟨g,hg,e⟩ := same _ f (h.files i f at_)
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    refine ⟨g,?_,e,hg⟩
    simp only [now,List.getElem?_map,List.getElem?_range lt,Option.map_some,getElem!_def,hg]
  have long : now.length = read.length := by simp [now]
  refine ⟨now,long,fun i f at_ => ?_,fun i g at_ => ?_,fun p g at_ => ?_,fun i j a b e => h.apart i j (long ▸ a) (long ▸ b) e,fun n => ?_⟩
  · obtain ⟨g,a,b,_⟩ := now_ i f at_; exact ⟨g,a,b⟩
  · have lt := long ▸ (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨g',a,_,b⟩ := now_ i _ (List.getElem?_eq_getElem lt)
    rw [at_] at a; cases a; exact b
  · have at_ : files[p]? = some g := at_
    have lt : p < r.files.size := by
      have := (Array.getElem?_eq_some_iff.mp at_).1
      have : files.size = r.files.size := by simpa using len
      omega
    obtain ⟨i,hi,e⟩ := h.all p _ (Array.getElem?_eq_getElem lt)
    obtain ⟨g',a,_,b⟩ := now_ i _ hi
    rw [e,at_] at b; cases b; exact ⟨i,a,e⟩
  · obtain ⟨c,won,is⟩ := h.chosen n
    refine ⟨c,?_,is⟩
    rw [← won]
    congr 1
    refine offers_congr ?_ n
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map]
    cases at_ : read[i]? with
    | none => rw [List.getElem?_eq_none (by rw [long]; exact List.getElem?_eq_none_iff.mp at_)]
    | some f =>
      obtain ⟨g,a,b,_⟩ := now_ i f at_
      rw [a]
      simp only [Option.map_some,(ObjectFile.explicit_grown b).defines]

#print axioms Resolved.From.explicit
end MachoLink
