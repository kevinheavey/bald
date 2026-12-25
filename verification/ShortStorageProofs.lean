import SystemLinkPrepareProofs

/-! The file in which the detailed description keeps COMMON storage: a section and a symbol for each name. -/
namespace Short
open SystemLink (Resolved Contribution InputSymbol Global ObjectFile Linkage)

/-- Section `i` of the file and its symbol are for the global name `k`. -/
structure Holding (r : Resolved) (ss : Array Contribution) (ys : Array InputSymbol) (i k : Nat) : Prop where
  row : ∃ (g : Global) (n a : Nat), r.globals[k]? = some g ∧ g.owner = .common n a ∧ ys[i]? = some ⟨g.name,1,1,0,.inside i,0,n,0⟩ ∧
    ∃ owner, ss[i]? = some ⟨i,".bss",8,3,a,n,0,owner,.empty,#[]⟩

/-- The file so far. `ks` has the names of the sections behind the first. -/
structure Filled (r : Resolved) (j : Nat) (ss : Array Contribution) (ys : Array InputSymbol) (ks : List Nat) : Prop where
  sizes : ss.size = ks.length+1 ∧ ys.size = ks.length+1
  first : ss[0]? = some ⟨0,"",0,0,1,0,0,0,.empty,#[]⟩ ∧ ys[0]? = some ⟨"",0,0,0,.undefined,0,0,0⟩
  each : ∀ i k, ks[i]? = some k → k < j ∧ Holding r ss ys (i+1) k
  once : ks.Nodup

/-- What `allocate` adds. -/
structure Added (r t : Resolved) (last : ObjectFile) (ks : List Nat) : Prop where
  files : t.files = r.files.push last
  dropped : t.dropped = r.dropped.push {}
  path : last.path = "<common>"
  filled : Filled r r.globals.size last.sections last.symbols ks

theorem allocate_added (r : Resolved) : Linkage.allocate r = r ∨ ∃ last ks, Added r (Linkage.allocate r) last ks := by
  unfold Linkage.allocate
  simp only [Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Id.run_bind,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one]
  generalize hp : (forIn (m := Id) (List.range' 0 r.globals.size) _ _).run = p
  have built : ∃ ks, Filled r r.globals.size p.1 p.2.1 ks := by
    suffices h : ∃ ks, Filled r (List.range' 0 r.globals.size).length p.1 p.2.1 ks by simpa using h
    rw [← hp]
    apply CoreLink.loop_run (P := fun is (p : Array Contribution × Array InputSymbol × Array (Option Nat) × Array Global) => ∃ ks, Filled r is.length p.1 p.2.1 ks)
    · exact ⟨[],⟨by simp,by simp⟩,⟨rfl,rfl⟩,by simp,List.nodup_nil⟩
    intro before k after p split ⟨ks,sizes,first,each,once⟩
    have inside : before.length < r.globals.size := by
      have := congrArg List.length split
      simp only [List.length_range',List.length_append,List.length_cons] at this
      omega
    have here : k = before.length := by
      have at_ : (List.range' 0 r.globals.size)[before.length]? = some k := by simp [split]
      rw [List.getElem?_range' inside] at at_
      simp only [Option.some.injEq] at at_
      omega
    subst here
    have row : r.globals[before.length]? = some r.globals[before.length]! := by simp [getElem!_pos,inside]
    cases ho : (r.globals[before.length]!).owner with
    | common n a =>
      refine ⟨_,rfl,ks++[before.length],?_⟩
      rw [List.length_append,List.length_singleton]
      refine ⟨⟨by simp [sizes.1],by simp [sizes.2]⟩,⟨?_,?_⟩,fun i k at_ => ?_,?_⟩
      · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact first.1
      · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact first.2
      · rw [List.getElem?_append] at at_
        split at at_
        · rename_i lt
          obtain ⟨small,⟨g,m,b,hg,own,y,o,s⟩⟩ := each i k at_
          refine ⟨by omega,⟨g,m,b,hg,own,?_,o,?_⟩⟩
          · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact y
          · simp only [Array.getElem?_push]; rw [ite_eq_right (by omega)]; exact s
        · rename_i ge
          have : i = ks.length := by
            have := (List.getElem?_eq_some_iff.mp at_).1
            simp only [List.length_singleton] at this
            omega
          subst this
          simp only [Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq] at at_
          subst at_
          refine ⟨by omega,⟨_,n,a,row,ho,?_,r.files.findIdx (fun f => f.symbols.any fun s => s.location == .common && s.size == n && s.name == (r.globals[before.length]!).name),?_⟩⟩
          · simp only [Array.getElem?_push]; rw [ite_eq_left (by omega),sizes.1]
          · simp only [Array.getElem?_push]; rw [ite_eq_left (by omega),sizes.1]
      · refine List.nodup_append.mpr ⟨once,by simp,fun a ha b hb e => ?_⟩
        obtain ⟨i,at_⟩ := List.getElem?_of_mem ha
        have := (each i a at_).1
        simp only [List.mem_singleton] at hb
        omega
    | _ =>
      refine ⟨p,rfl,ks,sizes,first,fun i k at_ => ⟨?_,(each i k at_).2⟩,once⟩
      have := (each i k at_).1
      rw [List.length_append,List.length_singleton]
      omega
  clear hp
  obtain ⟨ks,filled⟩ := built
  split
  · exact .inl rfl
  · exact .inr ⟨_,ks,rfl,rfl,rfl,filled⟩

end Short
