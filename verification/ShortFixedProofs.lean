import ShortSupplyProofs

/-! What the checker tests about a file at a fixed address, in the form that the proofs use. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {first last : Nat} {x : Inputs} {common : Nat × Nat → Option Name}

theorem condition (ok : ∀ t ∈ c.conditions, t.2 = true) {n : String} {v : Bool} (mem : (n,v) ∈ c.conditions) : v = true := ok _ mem

/-- The code of a relocation that asks for the choice of a resolver. -/
theorem indirect_code {code : Nat} (is : SystemLink.Machine.request .x86 code = some .indirect) : code = 37 := by
  unfold SystemLink.Machine.request at is
  split at is
  · cases is
  · have := List.find?_some is
    have : SystemLink.Machine.number .x86 .indirect = code := by simpa using this
    exact this.symm

theorem spread {n v m : Nat} (le : CoreLink.Layout.alignUp n 4096 ≤ v) : CoreLink.Layout.alignUp n 4096 ≤ CoreLink.Layout.alignUp (v+m) 4096 := by
  unfold CoreLink.Layout.alignUp at *
  split at le <;> split <;> omega

/-- **The kernel maps the file as the detailed description reads it**, and the startup code of a program at a fixed address calls its resolvers. -/
theorem fixed_of {b : ByteArray} (opened : File.open b c.places.startup = .ok c.file) (startup : c.places.startup = some (first,last)) (loaded : c.loaded = false) (kind : c.view.kind = 2)
    (pages : c.pages = true) (headers : c.headers = true) (applied : c.applied = true) (fillable : c.fillable = true) (requests : c.requests = true)
    (low : c.low = true) (counted : c.started = true) (alone : ∀ k, c.plan.libraryRow k = none) : Fixed c first last ∧ c.bytes = b := by
  -- The file is read from its bytes.
  obtain ⟨read,bytes⟩ : View.read b .x86 c.places.startup = .ok c.view ∧ c.bytes = b := by
    unfold File.open at opened
    split at opened
    · rename_i v h
      have := Except.ok.inj opened
      unfold Case.view Case.bytes
      rw [← this]
      exact ⟨h,rfl⟩
    · cases opened
  subst bytes
  rw [startup] at read
  obtain ⟨reads,started⟩ := view_reads read
  have shared : c.shared = false := (Bool.or_eq_false_iff.mp loaded).1
  have interp : c.view.interp = none := by simpa using (Bool.or_eq_false_iff.mp loaded).2
  have segment : ∀ {h : Header}, h ∈ Short.headers c.bytes → h.segment ∈ c.view.segments := fun mem => by rw [reads.segments]; exact List.mem_map_of_mem mem
  unfold Case.pages at pages
  dsimp only at pages
  simp only [Bool.and_eq_true] at pages
  obtain ⟨⟨fits,order⟩,_⟩ := pages
  have layout := (c.file.read).layout
  have loads_ : c.view.segments.filter (·.kind == 1) = (loads c.bytes).map Header.segment := by
    rw [reads.segments,List.filter_map]
    rfl
  refine ⟨⟨reads,⟨⟨?_,?_,?_⟩,?_,?_⟩,started,?_,shared,?_⟩,rfl⟩
  · have ident := reads.ident
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq] at ident
    have get : ∀ i < 6, byte c.bytes i = [127,69,76,70,2,1][i]! := by
      intro i hi
      have := ident i (by omega)
      rw [show byte c.bytes i = Elf.bytes c.bytes i from rfl,this]
      match i, hi with
      | 0,_ | 1,_ | 2,_ | 3,_ | 4,_ | 5,_ => rfl
    refine ⟨?_,?_,reads.sizes.1,reads.sizes.2⟩
    · simp only [num,List.range,List.range.loop,List.foldr,Nat.zero_add]
      rw [get 0 (by omega),get 1 (by omega),get 2 (by omega),get 3 (by omega),get 4 (by omega),get 5 (by omega)]
      rfl
    · rw [← reads.kind,kind]; rfl
  · intro h mem
    have one := List.all_eq_true.mp fits h.segment (by rw [loads_]; exact List.mem_map_of_mem mem)
    simp only [Header.segment,Bool.and_eq_true,beq_iff_eq] at one
    have two := List.all_eq_true.mp low h.segment (segment (mem_loads.mp mem).1)
    simp only [Header.segment,(mem_loads.mp mem).2,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at two
    have three := List.all_eq_true.mp layout h.segment (segment (mem_loads.mp mem).1)
    simp only [Header.segment,(mem_loads.mp mem).2,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Mapping.well,decide_eq_true_eq] at three
    have same : c.file.bytes.size = c.bytes.size := rfl
    exact ⟨one.1,three.1.1,by omega,.inr two.1,two.2⟩
  · have := adjacent (r := fun (s t : Mapping.Segment) => decide (CoreLink.Layout.alignUp (s.vaddr+s.memsz) 4096 ≤ t.vaddr/4096*4096)) (by
      intro a b d ab bd
      have ab := of_decide_eq_true ab
      have bd := of_decide_eq_true bd
      refine decide_eq_true (Nat.le_trans ?_ bd)
      exact spread (Nat.le_trans ab (Nat.div_mul_le_self ..))) (xs := c.view.segments.filter (·.kind == 1)) order
    rw [loads_,List.pairwise_map] at this
    refine this.imp fun {g h} le => .inl ?_
    simpa [CoreLink.Layout.alignUp,up,page,Header.segment] using le
  · exact reads.interp interp
  · unfold Case.headers at headers
    dsimp only at headers
    simp only [Bool.and_eq_true] at headers
    have visible := headers.1.1.1
    rw [shared,Bool.false_or,List.any_eq_true] at visible
    obtain ⟨s,ms,yes⟩ := visible
    rw [reads.segments] at ms
    obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ms
    simp only [Header.segment,Bool.and_eq_true,beq_iff_eq,num_eq] at yes
    exact ⟨h,mem_loads.mpr ⟨mh,yes.1.1⟩,of_decide_eq_true yes.1.2,of_decide_eq_true yes.2⟩
  · unfold Case.started at counted
    rw [startup] at counted
    have counted : last-first = 24*c.view.entries.length := by simpa using counted
    refine ⟨by omega,fun e me => ?_⟩
    have code : e.code = 37 := by
      unfold Case.applied at applied
      rw [loaded,kind] at applied
      have some_ : c.view.entries.isEmpty = false := by cases h : c.view.entries with
        | nil => rw [h] at me; cases me
        | cons => rfl
      rw [some_,startup] at applied
      simp only [bne_self_eq_false,Bool.false_or,Option.any_some,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at applied
      have := applied.2.2 e me
      rw [reads.machine] at this
      exact indirect_code this
    have asks : c.view.machine.request e.code = some .indirect := by rw [reads.machine,code]; rfl
    refine ⟨code,?_,?_⟩
    · unfold Case.requests at requests
      rw [loaded] at requests
      have := List.all_eq_true.mp requests e me
      dsimp only at this
      simp only [asks] at this
      simpa using this
    · unfold Case.fillable at fillable
      rw [started.tags] at fillable
      have := List.all_eq_true.mp (by simpa using fillable) e me
      rwa [Fixed.written reads.machine code] at this
  · intro k
    unfold Case.dynamic SystemLink.Plan.dynamic
    have none_ := alone k
    unfold SystemLink.Plan.libraryRow at none_
    have still : c.plan.shared = false := shared
    rw [loaded,still]
    have place : c.place k = c.plan.place k := rfl
    rw [place]
    cases e : c.plan.place k with
    | shared l i => rw [e] at none_; cases none_
    | missing => simp
    | _ => simp

end Short
