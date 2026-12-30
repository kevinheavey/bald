import PeFastReloc
import Straight
import IteratorStream
import ParseRun

/-! The loop over the relocations of a section. It asks its caller what each relocation does and writes simple fields itself. If all
succeed, then each relocation was done once and in order, by one of the two. What it says about the fields and the base relocations comes from
the proofs of `apply_fast` and of the caller (clanker-docs/pe-link-claim.md). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_fast_reloc
open core.iter.traits.iterator
namespace FieldLoop
set_option linter.unusedSimpArgs false

private theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem push_val {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : v.push x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

private theorem loop_ok {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | .cont z => loop body z = ok y | .done w => w = y := by
  rw [loop.eq_1] at h
  obtain ⟨c,hc,h⟩ := bound h
  refine ⟨c,hc,?_⟩
  cases c with
  | cont => exact h
  | done => exact ok_inj h

private theorem same {file : Slice Std.U8} {moves : alloc.vec.Vec (Std.U64 × Std.U16)} {b c : Bool} {out}
    (h : (ok (b,file,moves) : Result (Bool × Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16))) = ok (c,out)) : b = c ∧ (file,moves) = out := by
  cases ok_inj h; exact ⟨rfl,rfl⟩

/-- The base relocation of a short form. -/
def moved (f : Fast) (site : Std.U64) : List (Std.U64 × Std.U16) :=
  match f with | .Address64 _ => [(site,10#u16)] | _ => []

/-- A short form writes its base relocation if it applies, and otherwise changes nothing. -/
theorem fast_moves {f : Fast} {file : Slice Std.U8} {k : Std.Usize} {site : Std.U64} {moves : alloc.vec.Vec (Std.U64 × Std.U16)} {b : Bool}
    {out : Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16)} (run : apply_fast f file k site moves = ok (b,out)) :
    if b then out.2.val = moves.val ++ moved f site else out = (file,moves) := by
  -- Every path either gives up at once, or writes the field and ends.
  have stop : ∀ {c : Bool} {file' : Slice Std.U8} {moves' : alloc.vec.Vec (Std.U64 × Std.U16)}, ok (c,file',moves') = ok (b,out) →
      c = b ∧ (file',moves') = out := same
  unfold apply_fast at run
  cases f <;> dsimp only at run
  case No => obtain ⟨rfl,rfl⟩ := stop run; simp
  case Add32 | Rva32 =>
    obtain ⟨o,_,run⟩ := bound run
    cases o with
    | none => obtain ⟨rfl,rfl⟩ := stop run; simp
    | some =>
      dsimp only at run
      obtain ⟨o,_,run⟩ := bound run
      cases o with
      | none => obtain ⟨rfl,rfl⟩ := stop run; simp
      | some =>
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨rfl,rfl⟩ := stop run
        simp [moved]
  case Add64 =>
    obtain ⟨o,_,run⟩ := bound run
    cases o with
    | none => obtain ⟨rfl,rfl⟩ := stop run; simp
    | some =>
      obtain ⟨_,_,run⟩ := bound (bound run).choose_spec.2
      obtain ⟨rfl,rfl⟩ := stop run
      simp [moved]
  case Rel32 =>
    obtain ⟨o,_,run⟩ := bound run
    cases o with
    | Err => obtain ⟨rfl,rfl⟩ := stop run; simp
    | Ok =>
      dsimp only at run
      obtain ⟨o,_,run⟩ := bound run
      cases o with
      | none => obtain ⟨rfl,rfl⟩ := stop run; simp
      | some =>
        dsimp only at run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨_,_,run⟩ := bound run
        obtain ⟨o,_,run⟩ := bound run
        cases o with
        | Err => obtain ⟨rfl,rfl⟩ := stop run; simp
        | Ok =>
          obtain ⟨_,_,run⟩ := bound run
          obtain ⟨rfl,rfl⟩ := stop run
          simp [moved]
  case Address64 =>
    obtain ⟨o,_,run⟩ := bound run
    cases o with
    | none => obtain ⟨rfl,rfl⟩ := stop run; simp
    | some =>
      dsimp only at run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,push,run⟩ := bound run
      obtain ⟨rfl,rfl⟩ := stop run
      simpa [moved,bald_pe_write_plan.IMAGE_REL_BASED_DIR64] using push_val push

abbrev State := Slice Std.U8 × alloc.vec.Vec (Std.U64 × Std.U16)

/-- What the loop does with the relocations from number `n` on, given what each does with the file and the list. -/
inductive Each (one : Nat → bald_coff_types.Reloc → Std.U64 → State → State → Prop) (rva : Std.U64) : Nat → List bald_coff_types.Reloc →
    State → State → Prop
  | nil {n a} : Each one rva n [] a a
  | cons {n r rs site a b c} (at_ : site.val = rva.val+r.virtual_address.val) (first : one n r site a b) (rest : Each one rva (n+1) rs b c) :
      Each one rva n (r :: rs) a c

variable {E S R : Type} {T : Type u} (inst : fields.Steps T S E) (steps : T) (it : Iterator R bald_coff_types.Reloc)

/-- **What the caller owes** for a section. `good` is what holds of its state between relocations, and `ready` what the state has settled for one. -/
structure Owes (one : Nat → bald_coff_types.Reloc → Std.U64 → State → State → Prop) (good : S → Prop) (ready : S → bald_coff_types.Reloc → Std.Usize → Prop) : Prop where
  finds : ∀ s r s' a, good s → inst.find steps s r = ok (.Ok a,s') → good s' ∧ ready s' r a
  /-- The symbol and the type settle it. -/
  pairs : ∀ s r r' a, r'.symbol = r.symbol → r'.rtype = r.rtype → ready s r a → ready s r' a
  shorts : ∀ s r a f, good s → ready s r a → inst.short steps s a = ok f →
    ∀ n site k file moves out, k.val = r.virtual_address.val → apply_fast f file k site moves = ok (true,out) → one n r site (file,moves) out
  applies : ∀ s r s' a n site file moves file' moves', good s → ready s r a →
    inst.apply steps s file n r site a moves = ok (.Ok (),s',file',moves') → good s' ∧ (∀ r' a', ready s r' a' → ready s' r' a') ∧ one n.val r site (file,moves) (file',moves')

/-- The number that the loop keeps is for this pair. -/
def Held (ready : S → bald_coff_types.Reloc → Std.Usize → Prop) (s : S) (last : Option ((Std.U32 × Std.U16) × Std.Usize)) : Prop :=
  ∀ p a, last = some (p,a) → ∀ r : bald_coff_types.Reloc, r.symbol = p.1 → r.rtype = p.2 → ready s r a

theorem number_ready {one good ready} (owes : Owes inst steps one good ready) {s s' : S} {last last' : Option ((Std.U32 × Std.U16) × Std.Usize)}
    {r : bald_coff_types.Reloc} {a : Std.Usize} (ok_ : good s) (held : Held ready s last)
    (run : fields.number inst steps s last r = ok (.Ok a,s',last')) : good s' ∧ ready s' r a ∧ Held ready s' last' := by
  have found : ∀ {s' last'} {l : Option ((Std.U32 × Std.U16) × Std.Usize)}, (do
      let (x,t) ← inst.find steps s r
      let cf ← core.result.Result.Insts.CoreOpsTry.branch x
      match cf with
      | .Continue v => ok (core.result.Result.Ok v,t,some ((r.symbol,r.rtype),v))
      | .Break residual => do
        let x ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.Usize (core.convert.FromSame E) residual
        ok (x,t,l)) = ok (core.result.Result.Ok a,s',last') → good s' ∧ ready s' r a ∧ Held ready s' last' := by
    intro s' last' l run
    obtain ⟨⟨x,t⟩,find_,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    cases x with
    | Err =>
      cases ok_inj tried
      obtain ⟨_,made,run⟩ := bound run
      obtain ⟨_,_,made⟩ := bound made
      cases ok_inj made
      cases ok_inj run
    | Ok v =>
      cases ok_inj tried
      cases ok_inj run
      obtain ⟨good_,ready_⟩ := owes.finds _ _ _ _ ok_ find_
      refine ⟨good_,ready_,fun p a is r' symbol kind => ?_⟩
      cases is
      exact owes.pairs _ r r' _ symbol kind ready_
  unfold fields.number at run
  obtain ⟨i,same_,run⟩ := bound run
  cases ok_inj (show ok r.symbol = ok i from same_)
  cases last with
  | none => exact found run
  | some p =>
    obtain ⟨previous,at_⟩ := p
    obtain ⟨b,equal,run⟩ := bound run
    cases b with
    | false => exact found run
    | true =>
      cases ok_inj run
      have is : previous = (r.symbol,r.rtype) := by
        obtain ⟨x,y⟩ := previous
        obtain ⟨c,first,equal⟩ := bound equal
        rcases ParseRun.tested equal with ⟨rfl,second⟩ | ⟨_,none_⟩
        · have first := of_decide_eq_true (ok_inj first)
          have second := of_decide_eq_true (ok_inj second)
          exact Prod.ext first second
        · cases ok_inj none_
      subst is
      exact ⟨ok_,held _ _ rfl r rfl rfl,held⟩

theorem loop_each {one good ready} (owes : Owes inst steps one good ready) {rva : Std.U64} {i : R} {rs : List bald_coff_types.Reloc}
    (reads : IteratorStream.Reads it.next i rs) : ∀ {s s' : S} {last : Option ((Std.U32 × Std.U16) × Std.Usize)} {n : Std.Usize} {file file' : Slice Std.U8} {moves moves' : alloc.vec.Vec (Std.U64 × Std.U16)},
    good s → Held ready s last → fields.apply_fields_loop inst it ⟨i,n⟩ steps s file rva moves last = ok (.Ok (),s',file',moves') →
    Each one rva n.val rs (file,moves) (file',moves') := by
  induction reads with
  | @nil i j stop =>
    intro s s' last n file file' moves moves' _ _ run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,e⟩,next,run⟩ := bound run
    obtain ⟨⟨o',k⟩,inner,next⟩ := bound next
    cases ok_inj (stop.symm.trans inner)
    cases ok_inj next
    cases ok_inj run
    cases rest
    exact .nil
  | @cons i j r rs step _ ih =>
    intro s s' last n file file' moves moves' ok_ held run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,e⟩,next,run⟩ := bound run
    obtain ⟨⟨o',k⟩,inner,next⟩ := bound next
    cases ok_inj (step.symm.trans inner)
    dsimp only at next
    obtain ⟨m,sum,next⟩ := bound next
    cases ok_inj next
    have count : m.val = n.val+1 := by
      have := UScalar.add_equiv n 1#usize
      rw [sum] at this
      simpa using this.2.1
    obtain ⟨⟨f,s1,last1⟩,found,run⟩ := bound run
    obtain ⟨cf,tried,run⟩ := bound run
    cases f with
    | Err =>
      cases ok_inj tried
      obtain ⟨_,made,run⟩ := bound run
      obtain ⟨_,_,made⟩ := bound made
      cases ok_inj made
      cases ok_inj run
      cases rest
    | Ok a =>
      cases ok_inj tried
      obtain ⟨va,is_va,run⟩ := bound run
      obtain ⟨o1,site,run⟩ := bound run
      cases ok_inj is_va
      cases ok_inj site
      have sum := Std.U64.checked_add_bv_spec rva (core.convert.num.FromU64U32.from r.virtual_address)
      cases o1 : U64.checked_add rva (core.convert.num.FromU64U32.from r.virtual_address) with
      | none =>
        rw [o1] at run
        obtain ⟨_,_,run⟩ := bound run
        cases ok_inj run
        cases rest
      | some p =>
        rw [o1] at run sum
        dsimp only at run sum
        obtain ⟨f,short_,run⟩ := bound run
        obtain ⟨k,is_k,run⟩ := bound run
        cases ok_inj is_k
        obtain ⟨⟨b,file1,moves1⟩,fast,go⟩ := bound run
        obtain ⟨good1,ready1,held1⟩ := number_ready inst steps owes ok_ held found
        have short := owes.shorts _ _ _ _ good1 ready1 short_
        have at_ : p.val = rva.val+r.virtual_address.val := by simpa using sum.2.1
        have all := ih good1 held1 (n := m) (file := file1) (moves := moves1) (file' := file') (moves' := moves') (s' := s')
        cases b with
        | true =>
          cases ok_inj go
          exact .cons at_ (short _ _ _ _ _ _ (by simp) fast) (count ▸ all rest)
        | false =>
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (by simpa using fast_moves fast)
          obtain ⟨⟨r1,s2,file2,moves2⟩,did,run⟩ := bound go
          obtain ⟨cf,tried,run⟩ := bound run
          cases r1 with
          | Err =>
            cases ok_inj tried
            obtain ⟨_,made,run⟩ := bound run
            obtain ⟨_,_,made⟩ := bound made
            cases ok_inj made
            cases ok_inj run
            cases rest
          | Ok u =>
            cases ok_inj tried
            cases ok_inj run
            obtain ⟨good2,stays,one2⟩ := owes.applies _ _ _ _ _ _ _ _ _ _ good1 ready1 did
            exact .cons at_ one2 (count ▸ ih good2 (fun p a is r symbol kind => stays _ _ (held1 p a is r symbol kind)) rest)

variable (counts : ∀ i, it.enumerate i = ok ⟨i,0#usize⟩)
include counts

/-- **Each relocation of the section is done once and in order,** if the function succeeds. -/
theorem fields_each {one good ready} (owes : Owes inst steps one good ready) {rva : Std.U64} {i : R} {rs : List bald_coff_types.Reloc}
    (reads : IteratorStream.Reads it.next i rs) {s s' : S} {file file' : Slice Std.U8} {moves moves' : alloc.vec.Vec (Std.U64 × Std.U16)}
    (start : good s) (run : fields.apply_fields inst it steps s file i rva moves = ok (.Ok (),s',file',moves')) :
    Each one rva 0 rs (file,moves) (file',moves') := by
  unfold fields.apply_fields at run
  obtain ⟨_,made,run⟩ := bound run
  cases ok_inj ((counts i).symm.trans made)
  exact loop_each inst steps it owes reads (n := 0#usize) start (fun _ _ no => by cases no) run

omit counts in
/-- The list grows by what each relocation needs, so it has exactly the places of those that need one. -/
theorem each_moves {one} {want : bald_coff_types.Reloc → Std.U64 → List (Std.U64 × Std.U16)} {rva : Std.U64}
    (adds : ∀ n r site a b, one n r site a b → b.2.val = a.2.val ++ want r site) {n : Nat} {rs : List bald_coff_types.Reloc} {a b : State}
    (each : Each one rva n rs a b) : ∃ more : List (Std.U64 × Std.U16), b.2.val = a.2.val ++ more ∧
      ∀ e, e ∈ more ↔ ∃ r ∈ rs, ∃ site : Std.U64, site.val = rva.val+r.virtual_address.val ∧ e ∈ want r site := by
  induction each with
  | nil => exact ⟨[],by simp⟩
  | @cons n r rs site a b c at_ first _ ih =>
    obtain ⟨more,is,mem⟩ := ih
    refine ⟨want r site ++ more,by rw [is,adds _ _ _ _ _ first,List.append_assoc],fun e => ?_⟩
    have one_site : ∀ t : Std.U64, t.val = rva.val+r.virtual_address.val → t = site := fun t h =>
      UScalar.eq_of_val_eq (h.trans at_.symm)
    simp only [List.mem_append,mem,List.mem_cons,exists_eq_or_imp]
    refine or_congr ⟨fun h => ⟨site,at_,h⟩,fun ⟨t,h,e⟩ => one_site t h ▸ e⟩ Iff.rfl

/-- **The base relocations of a section**, for a caller that gives a short form only where that needs the same ones. -/
theorem fields_moves {good : S → Prop} {ready : S → bald_coff_types.Reloc → Std.Usize → Prop} {want : bald_coff_types.Reloc → Std.U64 → List (Std.U64 × Std.U16)}
    (finds : ∀ s r s' a, good s → inst.find steps s r = ok (.Ok a,s') → good s' ∧ ready s' r a)
    (pairs : ∀ s r r' a, r'.symbol = r.symbol → r'.rtype = r.rtype → ready s r a → ready s r' a)
    (shorts : ∀ s r a f, good s → ready s r a → inst.short steps s a = ok f → f ≠ .No → ∀ site, moved f site = want r site)
    (applies : ∀ s r s' a n site file moves file' moves', good s → ready s r a →
      inst.apply steps s file n r site a moves = ok (.Ok (),s',file',moves') → good s' ∧ (∀ r' a', ready s r' a' → ready s' r' a') ∧ moves'.val = moves.val ++ want r site)
    {rva : Std.U64} {i : R} {rs : List bald_coff_types.Reloc} (reads : IteratorStream.Reads it.next i rs) {s s' : S} {file file' : Slice Std.U8}
    {moves moves' : alloc.vec.Vec (Std.U64 × Std.U16)} (start : good s)
    (run : fields.apply_fields inst it steps s file i rva moves = ok (.Ok (),s',file',moves')) :
    ∃ more : List (Std.U64 × Std.U16), moves'.val = moves.val ++ more ∧
      ∀ e, e ∈ more ↔ ∃ r ∈ rs, ∃ site : Std.U64, site.val = rva.val+r.virtual_address.val ∧ e ∈ want r site := by
  refine each_moves (one := fun _ r site a b => b.2.val = a.2.val ++ want r site) (fun _ _ _ _ _ h => h)
    (fields_each inst steps it counts (ready := ready) ⟨finds,pairs,?_,applies⟩ reads start run)
  intro s r a f ok_ settled is n site k file moves out _ did
  have := fast_moves did
  rw [ite_eq_left rfl] at this
  by_cases no : f = .No
  · subst no; cases ok_inj did
  · rw [this,shorts s r a f ok_ settled is no]

#print axioms fast_moves
#print axioms fields_each
#print axioms fields_moves
end FieldLoop
