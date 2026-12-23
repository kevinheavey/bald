import PeLinkTablesRead

/-! Write base relocations: the fields to change when the image is not
loaded at its preferred address. -/
namespace PeLink.Tables
open CoreLink Memory

/-- Neighboring fields on the same page. -/
def pages (fields : List (Nat × Nat)) : List (Nat × List (Nat × Nat)) :=
  fields.foldr (init := []) fun f groups =>
    match groups with
    | (page,fs) :: r => if page = f.1/4096 then (page,f :: fs) :: r else (f.1/4096,[f]) :: groups
    | [] => [(f.1/4096,[f])]

/-- One page's block. IMAGE_REL_BASED_ABSOLUTE pads it to four bytes. -/
def blockBytes (g : Nat × List (Nat × Nat)) : List UInt8 :=
  let words := g.2.map (fun f => f.2*4096+f.1%4096) ++ (if g.2.length%2 = 0 then [] else [0])
  leBytes 4 (g.1*4096) ++ leBytes 4 (8+2*words.length) ++ words.flatMap (leBytes 2)

/-- Fields are an address and IMAGE_REL_BASED_*, in order of address.
A field listed twice would be changed twice. -/
def writeRelocations (address : Nat) (fields : List (Nat × Nat)) : Result Table := do
  let blocks := pages fields
  let bytes := blocks.flatMap blockBytes
  require (address%4 = 0) "base relocations are not aligned"
  require (ordered (fun x y => decide (x.1 < y.1)) fields) "base relocations are out of order"
  each fields (fun f => f.1 < 2^32 && 0 < f.2 && f.2 < 16 && f.2 ≠ 4)
    fun f => s!"bad base relocation of type {f.2} at {f.1}"
  require (address+bytes.length < 2^32) "base relocations are out of range"
  return ⟨(address,bytes.length),[.ofList address bytes]⟩

private theorem pages_flat (fields : List (Nat × Nat)) :
    (pages fields).flatMap (·.2) = fields := by
  induction fields with
  | nil => rfl
  | cons f r ih =>
    simp only [pages,List.foldr_cons] at ih ⊢
    split
    · rename_i e; rw [e] at ih; split <;> simp_all
    · rename_i e; rw [e] at ih; simp_all

private theorem pages_page (fields : List (Nat × Nat)) :
    ∀ g ∈ pages fields, g.2 ≠ [] ∧ ∀ f ∈ g.2, f.1/4096 = g.1 := by
  induction fields with
  | nil => simp [pages]
  | cons f r ih =>
    obtain ⟨a,kind⟩ := f
    simp only [pages,List.foldr_cons] at ih ⊢
    split
    · rename_i eq
      rw [eq] at ih
      split
      · rename_i same
        have ⟨h1,h2⟩ := List.forall_mem_cons.mp ih
        refine List.forall_mem_cons.mpr ⟨⟨by simp,?_⟩,h2⟩
        exact List.forall_mem_cons.mpr ⟨same.symm,h1.2⟩
      · exact List.forall_mem_cons.mpr ⟨by simp,by rw [eq]; exact ih⟩
    · simp

private theorem read_blocks {m : Memory} {fuel a : Nat} {blocks : List (Nat × List (Nat × Nat))}
    (hf : blocks.length < fuel)
    (good : ∀ g ∈ blocks, g.2 ≠ [] ∧ ∀ f ∈ g.2,
      f.1/4096 = g.1 ∧ f.1 < 2^32 ∧ 0 < f.2 ∧ f.2 < 16 ∧ f.2 ≠ 4)
    (small : (blocks.flatMap blockBytes).length < 2^32)
    (h : m.Holds a (blocks.flatMap blockBytes)) :
    m.relocationBlocks fuel a (blocks.flatMap blockBytes).length = .ok (blocks.map (·.2)) := by
  induction blocks generalizing fuel a with
  | nil =>
    obtain ⟨f,rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1,by simp at hf; omega⟩
    simp [relocationBlocks,pure,Except.pure]
  | cons g r ih =>
    obtain ⟨n,rfl⟩ : ∃ n, fuel = n+1 := ⟨fuel-1,by simp at hf; omega⟩
    have ⟨nonempty,here⟩ := good g (by simp)
    let words := g.2.map (fun f => f.2*4096+f.1%4096) ++ (if g.2.length%2 = 0 then [] else [0])
    have even : words.length%2 = 0 := by
      simp only [words,List.length_append,List.length_map]; split <;> simp <;> omega
    have size : (blockBytes g).length = 8+2*words.length := by
      simp only [blockBytes,List.length_append,leBytes_length]
      rw [flatMap_length (n := 2) (by simp)]
    simp only [List.flatMap_cons,List.length_append,size] at small
    have bounded : ∀ w ∈ words, w < 65536 ∧ w/4096 ≠ 4 := by
      intro w hw
      simp only [words,List.mem_append,List.mem_map] at hw
      rcases hw with ⟨f,hf,rfl⟩ | hw
      · have := here f hf; omega
      · split at hw <;> simp_all
    simp only [List.flatMap_cons,holds_append,size] at h
    have ⟨⟨h0,h1⟩,h2⟩ := (by simpa only [blockBytes,holds_append] using h.1 :
      (m.Holds a (leBytes 4 (g.1*4096)) ∧ m.Holds (a+(leBytes 4 (g.1*4096)).length) (leBytes 4 (8+2*words.length)))
        ∧ m.Holds (a+(leBytes 4 (g.1*4096) ++ leBytes 4 (8+2*words.length)).length) (words.flatMap (leBytes 2)))
    simp only [List.length_append,leBytes_length] at h1 h2
    have page : g.1*4096 < 256^4 := by
      obtain ⟨f,hf⟩ := List.exists_mem_of_ne_nil _ nonempty
      have := here f hf; omega
    have e0 := number_leBytes h0 page
    have e1 := number_leBytes h1 (by omega)
    have e2 := rows_ok (read := (m.number · 2)) (stride := 2) (by simp)
      (fun w hw a h => number_leBytes h (bounded w hw).1) h2
    have fields : ((words.filter fun w => decide (w/4096 ≠ 0)).map fun v => (g.1*4096+v%4096,v/4096))
        = g.2 := by
      have pad : (if g.2.length%2 = 0 then [] else [0]).filter (fun w => decide (w/4096 ≠ 0)) = [] := by
        split <;> simp
      have keep : (g.2.map fun f => f.2*4096+f.1%4096).filter (fun w => decide (w/4096 ≠ 0))
          = g.2.map fun f => f.2*4096+f.1%4096 := by
        rw [List.filter_eq_self]
        intro w hw
        obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
        have := here f hf
        simp only [decide_eq_true_eq]; omega
      simp only [words,List.filter_append,pad,keep,List.append_nil,List.map_map]
      have : ∀ f ∈ g.2, ((fun v => (g.1*4096+v%4096,v/4096)) ∘ fun f : Nat × Nat =>
          f.2*4096+f.1%4096) f = f := by
        intro f hf
        have := here f hf
        simp only [Function.comp]
        apply Prod.ext <;> simp only <;> omega
      rw [List.map_congr_left this]; simp
    have rest := ih (fuel := n) (a := a+(8+2*words.length)) (by simp at hf; omega)
      (fun g hg => good g (by simp [hg])) (by omega) h.2
    have half : 2*words.length/2 = words.length := by omega
    have all : (words.all fun v => decide (v/4096 ≠ 4)) = true := by
      simp only [List.all_eq_true,decide_eq_true_eq]; exact fun w hw => (bounded w hw).2
    have checks : (decide (8 ≤ 8+2*words.length)
        && decide (8+2*words.length ≤ 8+2*words.length+(r.flatMap blockBytes).length)
        && decide ((8+2*words.length)%4 = 0)) = true := by
      simp only [Bool.and_eq_true,decide_eq_true_eq]; omega
    simp only [relocationBlocks,List.flatMap_cons,List.length_append,size,bind,Except.bind,
      show 8+2*words.length+(r.flatMap blockBytes).length ≠ 0 by omega,ite_false,e0,e1,checks,
      require,ite_true,half,show a+8 = a+(4+4) by omega,e2,all,Nat.add_sub_cancel_left,rest,
      pure,Except.pure,List.map_cons,fields]

/-- Reading blocks gives back their fields, in any order and with any repeated. -/
theorem relocations_held {a : Nat} {fields : List (Nat × Nat)} {m : Memory}
    (good : ∀ f ∈ fields, f.1 < 2^32 ∧ 0 < f.2 ∧ f.2 < 16 ∧ f.2 ≠ 4)
    (small : ((pages fields).flatMap blockBytes).length < 2^32)
    (h : m.Holds a ((pages fields).flatMap blockBytes)) :
    m.relocations a ((pages fields).flatMap blockBytes).length = .ok fields := by
  have count (gs : List (Nat × List (Nat × Nat))) : gs.length ≤ (gs.flatMap blockBytes).length := by
    induction gs with
    | nil => simp
    | cons g r ih =>
      have : 0 < (blockBytes g).length := by simp only [blockBytes,List.length_append,leBytes_length]; omega
      simp only [List.flatMap_cons,List.length_append,List.length_cons]; omega
  have := read_blocks (fuel := ((pages fields).flatMap blockBytes).length+1)
    (blocks := pages fields) (by have := count (pages fields); omega)
    (fun g hg => ⟨(pages_page fields g hg).1,fun f hf => by
      have hm : f ∈ fields := by
        rw [← pages_flat fields]; exact List.mem_flatMap.mpr ⟨g,hg,hf⟩
      exact ⟨(pages_page fields g hg).2 f hf,good f hm⟩⟩) small h
  simp only [relocations,this,Functor.map,Except.map]
  rw [← List.flatMap_def,pages_flat]

/-- Reading written base relocations gives back the fields. -/
theorem read_relocations {address : Nat} {fields : List (Nat × Nat)} {t : Table} {m : Memory}
    (ok : writeRelocations address fields = .ok t) (h : t.In m) :
    m.relocations t.directory.1 t.directory.2 = .ok fields := by
  simp only [writeRelocations,bind,Except.bind] at ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  rename_i good
  split at ok
  · cases ok
  rename_i small
  cases ok
  have small := require_ok.mp small
  have good := each_ok good
  simp only [decide_eq_true_eq,Bool.and_eq_true] at small good
  exact relocations_held (fun f hf => by have := good f hf; omega) (by omega)
    (Piece.ofList_in.mp (h _ List.mem_cons_self))

end PeLink.Tables
