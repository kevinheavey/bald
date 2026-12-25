import UnwindStage

/-! A record in memory says the same as that of the inputs if it has the same bytes apart from its references, and each reference leads to where the relocation
says. This is what a linker does that copies records and adds no padding. -/
namespace SystemLink.Stages
open Std Relr Meaning

/-- The bytes of a record of section `i`, as contents of their own. -/
def part (c : Case) (i start size : Nat) : Contribution :=
  {c.data i with flags := (c.data i).flags &&& (0xffffffff-4), data := (c.data i).data.extract start (start+size)}

/-- The relocation `s` has a rule, and the field at its place in the record satisfies it. The record of section `i` that starts at `start` is at `a`. -/
def Fine (c : Case) (i start size a : Nat) (s : Reloc) (rule : Rule) : Prop :=
  X86.rule s.code = some rule ∧ c.field a c.program.atoms[i]!.file (part c i start size) {s with offset := s.offset-start} rule = some (s.offset-start,rule.width)

/-- The record `r` of section `i` is at `a`, and `p` is that place in the file. -/
structure Copied (c : Case) (i : Nat) (r : Frames.Record) (a p : Nat) : Prop where
  long : 8 ≤ r.size
  length : c.number a 4 = some (r.size-4)
  fixed : c.constant a r.size 4 = true
  place : c.near a r.size = some p
  fields : ∀ s ∈ r.relocs, ∃ rule, Fine c i r.start r.size a s rule
  rest : ∀ q, 8 ≤ q → q < r.size → (∀ s ∈ r.relocs, ∀ rule, X86.rule s.code = some rule → ¬(s.offset-r.start ≤ q ∧ q < s.offset-r.start+rule.width)) →
    Elf.bytes c.bytes (p+q) = Elf.bytes (c.data i).data (r.start+q)

theorem mapped {α β : Type} {f : α → Option β} : ∀ (l : List α), (∀ x ∈ l, (f x).isSome) → l.mapM f = some (l.filterMap f)
  | [], _ => rfl
  | x :: l, h => by
    have rest := mapped l fun y m => h y (List.mem_cons_of_mem _ m)
    obtain ⟨y,run⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    simp [List.mapM_cons,run,rest]

theorem recorded_of_copied {c : Case} {i a p : Nat} {r : Frames.Record} (h : Copied c i r a p) (first : Nat) : c.recorded i r first a = true := by
  have size : 4+(r.size-4) = r.size := by have := h.long; omega
  let change : Reloc → Option Case.Change := fun s =>
    c.field a c.program.atoms[i]!.file (part c i r.start r.size) {s with offset := s.offset-r.start} =<< X86.rule s.code
  have one (s : Reloc) (m : s ∈ r.relocs) : ∃ rule, X86.rule s.code = some rule ∧ change s = some (s.offset-r.start,rule.width) := by
    obtain ⟨rule,known,fine⟩ := h.fields s m
    refine ⟨rule,known,?_⟩
    change (X86.rule s.code).bind _ = _
    rw [known]
    exact fine
  have all := mapped (f := change) r.relocs.toList fun s m => by
    obtain ⟨_,_,run⟩ := one s (by simpa using m)
    rw [run]; rfl
  unfold Case.recorded
  simp only [h.length,size,h.fixed,h.long,h.place,bind,Option.bind_some,Bool.true_and,decide_true,guard,ite_true,pure]
  change ((r.relocs.toList.mapM change).bind _).getD false = true
  rw [all,Option.bind_some,ite_eq_left_of_eq_true]
  · simp
  refine eq_true (List.all_eq_true.mpr fun q m => ?_)
  have lt : q < r.size-8 := by simpa using m
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  by_cases inside : ∃ s ∈ r.relocs, ∃ rule, X86.rule s.code = some rule ∧ s.offset-r.start ≤ 8+q ∧ 8+q < s.offset-r.start+rule.width
  · obtain ⟨s,m,rule,known,low,high⟩ := inside
    obtain ⟨rule',known',run⟩ := one s m
    rw [known] at known'
    cases known'
    exact .inl ⟨_,List.mem_filterMap.mpr ⟨s,by simpa using m,run⟩,low,high⟩
  · exact .inr (h.rest (8+q) (by omega) (by omega) fun s m rule known c => inside ⟨s,m,rule,known,c⟩)

/-- **The claim finds the record of a function where the linker put it**: at `a`, with its header `n` bytes before the second word. Both are copies of those of the
inputs, and the record has the address of the function. -/
theorem written_of_copied {c : Case} {d : Described} {start first a p n p' q code : Nat} (fde : d.record.cie = some start) (header : d.header.start = start)
    (rules : Frames.instructions c.program.atoms[d.atom]!.data.data start d.encoding d.record.start = .ok first) (record : Copied c d.atom d.record a p)
    (back : c.number (a+4) 4 = some n) (its : Copied c d.atom d.header (a+4-n) p') (at_ : c.near (a+8) 8 = some q)
    (reads : Frames.address c.bytes d.encoding q (a+8) = .ok code) (is : Listing.codeOf c d = some code) : Listing.written c d a = true := by
  subst header
  unfold Listing.written
  simp only [fde,bind,Option.bind_some,rules,Except.toOption,recorded_of_copied record,guard,ite_true,back,recorded_of_copied its,at_,reads,is,beq_self_eq_true]
  rfl

/-- **A field with the distance to a symbol satisfies its relocation** (`R_X86_64_PC32`): that of the code, an exception table, or a word with the address of
the personality routine. `place` is where the field is, and `symbol` where the symbol is. -/
theorem fine_distance {c : Case} {i start size a place raw symbol : Nat} {s : Reloc} (kind : s.code = 2) (at_ : a+(s.offset-start) = place) (value : c.number place 4 = some raw)
    (still : c.file.still place 4 = true) (reaches : (Case.signed 4 raw-((symbol : Int)+s.addend-place)) % 2^64 = 0) (small : symbol < 2^64)
    (mobile : c.immobile (c.link.key c.program.atoms[i]!.file s.symbol) = false) (stands : c.stands (c.link.key c.program.atoms[i]!.file s.symbol) symbol s.addend (c.plan.kind (c.link.key c.program.atoms[i]!.file s.symbol) != 3) = true) :
    ∃ rule, Fine c i start size a s rule := by
  refine ⟨_,by rw [kind]; rfl,?_⟩
  have plain : ((c.data i).flags &&& (0xffffffff-4)) &&& 4 = 0 := by
    rw [Nat.and_assoc]; exact Nat.and_zero _
  have target : (((place : Int)+Case.signed 4 raw-s.addend) % 2^64).toNat = symbol := by omega
  have data_ : (part c i start size).code = false := by
    simp [part,Contribution.code,plain]
  unfold Case.field
  simp only [at_,Rule.whole,value,bind,Option.bind_some,target,data_,Bool.and_false,Bool.false_and,Bool.false_eq_true,ite_false,still,Bool.true_and,Bool.false_or,mobile,Bool.not_false,stands,ite_true]

/-- **A field with the address of a symbol satisfies its relocation** (`R_X86_64_32`). Compilers use it for programs at fixed addresses, for an exception table
or the personality routine. -/
theorem fine_address {c : Case} {i start size a place raw symbol : Nat} {s : Reloc} (kind : s.code = 10) (at_ : a+(s.offset-start) = place) (value : c.number place 4 = some raw)
    (still : c.file.still place 4 = true) (reaches : ((raw : Int)-((symbol : Int)+s.addend)) % 2^64 = 0) (small : symbol < 2^64)
    (fixed : (c.view.kind == 2 || c.immobile (c.link.key c.program.atoms[i]!.file s.symbol)) = true)
    (stands : c.stands (c.link.key c.program.atoms[i]!.file s.symbol) symbol s.addend true = true) : ∃ rule, Fine c i start size a s rule := by
  refine ⟨_,by rw [kind]; rfl,?_⟩
  have target : (((raw : Int)-s.addend) % 2^64).toNat = symbol := by omega
  unfold Case.field
  simp [at_,Rule.whole,value,still,fixed]
  exact target.symm ▸ stands

#print axioms recorded_of_copied
#print axioms written_of_copied
#print axioms fine_distance
#print axioms fine_address
end SystemLink.Stages
