import ShortSupplyProofs

/-! What the checker tests about a file that needs no loader, in the form that the proofs use. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {x : Inputs} {common : Nat × Nat → Option Name}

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

/-- **The kernel maps the file as the detailed description reads it**, at any address if it can move. Its startup code calls the resolvers or applies
its relocations. -/
theorem alone_of {b : ByteArray} (opened : File.open b c.places.startup = .ok c.file) (loaded : c.loaded = false) (kind : c.view.kind = 2 ∨ c.view.kind = 3)
    (pages : c.pages = true) (headers : c.headers = true) (applied : c.applied = true) (fillable : c.fillable = true) (requests : c.requests = true)
    (low : c.low = true) (counted : c.started = true) (movable : c.movable = true) (alone : ∀ k, c.plan.libraryRow k = none) :
    (∀ β, Fit c β → Alone c β) ∧ c.bytes = b := by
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
  -- Either there is a list for the startup code, or the program has relocations of its own.
  have startup : (c.view.kind = 2 ∧ ∃ first last, c.places.startup = some (first,last)) ∨ c.view.kind ≠ 2 ∧ c.places.startup = none := by
    by_cases two : c.view.kind = 2
    · refine .inl ⟨two,?_⟩
      unfold Case.started at counted
      rw [two] at counted
      cases e : c.places.startup with
      | none => rw [e] at counted; cases counted
      | some a => exact ⟨_,_,rfl⟩
    · exact .inr ⟨two,(movable_parts movable two).1⟩
  have reads : Reads c.bytes c.view := by
    rcases startup with ⟨_,_,_,e⟩ | ⟨_,e⟩ <;> rw [e] at read
    · exact (view_reads read).1
    · exact linked_reads read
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
  have loads : Loads (c.view.kind != 2) c.bytes := by
    refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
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
      · rw [← reads.kind]
        rcases kind with e | e <;> rw [e] <;> rfl
    · intro h mem
      have one := List.all_eq_true.mp fits h.segment (by rw [loads_]; exact List.mem_map_of_mem mem)
      simp only [Header.segment,Bool.and_eq_true,beq_iff_eq] at one
      have two := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp low).1).1 h.segment (segment (mem_loads.mp mem).1)
      simp only [Header.segment,(mem_loads.mp mem).2,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at two
      have three := List.all_eq_true.mp layout h.segment (segment (mem_loads.mp mem).1)
      simp only [Header.segment,(mem_loads.mp mem).2,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,Mapping.well,decide_eq_true_eq] at three
      have same : c.file.bytes.size = c.bytes.size := rfl
      exact ⟨one.1,three.1.1,by omega,two.1,two.2⟩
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
      have visible := headers.1.1
      rw [shared,Bool.false_or,List.any_eq_true] at visible
      obtain ⟨s,ms,yes⟩ := visible
      rw [reads.segments] at ms
      obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ms
      simp only [Header.segment,Bool.and_eq_true,beq_iff_eq,num_eq] at yes
      exact ⟨h,mem_loads.mpr ⟨mh,yes.1.1⟩,of_decide_eq_true yes.1.2,of_decide_eq_true yes.2⟩
  -- What the entries ask for.
  have entries : (∀ e ∈ c.view.entries, e.code = 37 ∨ c.view.kind ≠ 2 ∧ e.code = 8) ∧ (∀ e ∈ c.view.entries, c.view.allows 2 e.site 8 = true) ∧
      ∀ first last, c.places.startup = some (first,last) → Started c.bytes first last c.view → Resolves first last c.view := by
    rcases startup with ⟨two,first,last,e⟩ | ⟨two,e⟩
    · rw [e] at read
      have started := (view_reads read).2
      have code : ∀ e ∈ c.view.entries, e.code = 37 := by
        intro e me
        unfold Case.applied at applied
        rw [loaded,two] at applied
        have some_ : c.view.entries.isEmpty = false := by cases h : c.view.entries with
          | nil => rw [h] at me; cases me
          | cons => rfl
        rw [some_,‹c.places.startup = _›] at applied
        simp only [bne_self_eq_false,Bool.false_or,Option.any_some,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at applied
        have := applied.2.2 e me
        rw [reads.machine] at this
        exact indirect_code this
      have allows : ∀ e ∈ c.view.entries, c.view.allows 2 e.site 8 = true := by
        intro e me
        unfold Case.fillable at fillable
        rw [started.tags] at fillable
        have := List.all_eq_true.mp (by simpa using fillable) e me
        rwa [Alone.written reads.machine (.inl (code e me))] at this
      refine ⟨fun e me => .inl (code e me),allows,fun first' last' e' _ => ?_⟩
      cases e'.symm.trans ‹c.places.startup = some (first,last)›
      unfold Case.started at counted
      rw [e',two] at counted
      have counted : last-first = 24*c.view.entries.length := by simpa using counted
      refine ⟨by omega,fun e me => ⟨code e me,?_,allows e me⟩⟩
      have asks : c.view.machine.request e.code = some .indirect := by rw [reads.machine,code e me]; rfl
      unfold Case.requests at requests
      rw [loaded] at requests
      have := List.all_eq_true.mp requests e me
      dsimp only at this
      simp only [asks] at this
      simpa using this
    · have ok := movable
      unfold Case.movable at ok
      simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at ok
      have each := List.all_eq_true.mp ok.1.1.1.1.1.2
      refine ⟨fun e me => ?_,fun e me => (Bool.and_eq_true_iff.mp (each e me)).2,fun _ _ e' => by rw [e] at e'; cases e'⟩
      have := (Bool.and_eq_true_iff.mp (each e me)).1
      simp only [List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq] at this
      exact this.symm.imp id fun h => ⟨two,h⟩
  obtain ⟨codes,writes,resolves⟩ := entries
  refine ⟨fun β fit => ⟨reads,loads,codes,writes,shared,?_,fun two => ?_,fun two => ?_,fit.1,fit.2.1,fit.2.2⟩,rfl⟩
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
  · rcases startup with ⟨_,first,last,e⟩ | ⟨no,_⟩
    · rw [e] at read
      have started := (view_reads read).2
      exact ⟨first,last,e,started,resolves first last e started⟩
    · exact absurd two no
  · rcases startup with ⟨yes,_⟩ | ⟨_,e⟩
    · exact absurd yes two
    · rw [e] at read
      exact ⟨e,read⟩

/-- What the checker knows about the addresses in the file. -/
theorem bounded (low : c.low = true) (movable : c.movable = true) : Bounded c := by
  unfold Case.low at low
  simp only [Bool.and_eq_true] at low
  refine ⟨fun q b at_ => ?_,fun n a at_ => ?_,fun two grounded n mem a at_ => ?_⟩
  · simpa using List.all_eq_true.mp low.1.2 (q,b) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr at_)
  · simpa using List.all_eq_true.mp low.2 (n,a) (edge_of at_)
  · unfold Case.movable at movable
    simp only [Bool.or_eq_true,beq_iff_eq,two,false_or,Bool.and_eq_true] at movable
    have := List.all_eq_true.mp movable.1.1.1.1.2 n mem
    rw [grounded,at_] at this
    simpa using this

/-- The relocations of a program that applies them itself make sense. -/
theorem entries_of (h : Alone c 0) (moves : c.view.kind ≠ 2) : Entries c.bytes := by
  have o := h.owns moves
  have same := linked_entries o.map o.read
  refine ⟨(List.Perm.pairwise_iff (fun h => h.symm) same).mp (List.pairwise_map.mpr o.apart),fun f mf => ?_⟩
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp (same.mem_iff.mpr mf)
  exact ⟨(o.only e me).symm,fun i lt => allows_access h.reads h.loads (h.writes e me) lt⟩

end Short
