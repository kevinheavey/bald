import DriverProductionCarryLookup

/-! The GNU parser can defer relocation tables for non-loaded targets.
Follow the header loop to rule that out when all targets are loaded. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun bald_input_parse
namespace LinkReference.Equivalence.DriverRefusalTables
open bald_input_relocations bald_reloc_records
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
variable {ρ : Type} [Foreign ρ] [Calls ρ]

def Eager (hs : Slice bald_elf_abi.Shdr) : Prop :=
  ∀ x ∈ hs.val, IsTable x → ∀ y, hs.val[x.sh_info.val]? = some y → Loaded y

private theorem headers {q : Inputs (σ := ρ)} {f f' : Found} {l l' : Later (σ := ρ)}
    {tables tables' slots slots'}
    (gnu : q.storage.lld_input_validation = ok false) (eager : Eager q.sections)
    (none_ : l.lazy.val = [])
    (h : read_headers (σ := ρ) false q slots tables f l = ok (.Ok (),tables',l',slots',f')) :
    l'.lazy.val = [] := by
  unfold read_headers at h
  peel h with it first
  peel h with p run
  obtain ⟨r,s1,t1,f1,l1⟩ := p
  cases same h
  unfold read_headers_loop at run
  refine loop_ok (fun p => p.1 = ⟨q.sections,p.1.i⟩ ∧ p.2.2.2.2.lazy.val = [])
    (fun p => q.sections.val.length - p.1.i)
    (fun z => z.1 = .Ok () → z.2.2.2.2.lazy.val = []) ?_ ?_ _ _ ?_ run rfl
  · rintro ⟨⟨xs,k⟩,s,t,f,l⟩ y ⟨eq,empty⟩ step
    cases eq
    unfold read_headers_loop.body at step
    peel step with p took
    obtain ⟨o,it'⟩ := p
    dsimp only [Std.uncurry] at step
    rcases take_ok took with ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩
    · cases same step
    dsimp only [Std.uncurry] at step
    peel step with b kind
    have inside : k < q.sections.val.length := (List.getElem?_eq_some_iff.mp here).1
    have less : q.sections.val.length - (k+1) < q.sections.val.length - k := by omega
    obtain ⟨yes,step⟩ | ⟨_,step⟩ := tested step
    · peel step with p read
      obtain ⟨r,t1,l1,s1,f1⟩ := p
      dsimp only [Std.uncurry] at step
      peel step with cf go
      obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · cases same step
        obtain ⟨t,_,_,target,_,_,later⟩ := read_table_ok (q := q) gnu read
        have load := eager x (List.mem_of_getElem? here) ((is_table_ok kind).mp yes) _ target
        refine ⟨⟨rfl,List.eq_nil_iff_forall_not_mem.mpr ?_⟩,less⟩
        intro z mem
        have before := (later z mem).resolve_right (fun h => h.2 load)
        exact List.not_mem_nil (empty ▸ before)
      · peel step with r1 left
        cases same step
    · cases same step
      exact ⟨⟨rfl,empty⟩,less⟩
  · rintro ⟨⟨xs,k⟩,s,t,f,l⟩ z ⟨eq,empty⟩ step
    cases eq
    unfold read_headers_loop.body at step
    peel step with p took
    obtain ⟨o,it'⟩ := p
    dsimp only [Std.uncurry] at step
    rcases take_ok took with ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩
    · cases same step
      exact fun _ => empty
    dsimp only [Std.uncurry] at step
    peel step with b kind
    obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
    · peel step with p read
      obtain ⟨r,t1,l1,s1,f1⟩ := p
      dsimp only [Std.uncurry] at step
      peel step with cf go
      obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · cases same step
      · peel step with r1 left
        cases same step
        intro e
        dsimp only at e
        exact (residual (e ▸ left)).elim
    · cases same step
  · rw [← same first]
    exact ⟨rfl,none_⟩

theorem eager_read {par storage nm data sections count symtab n} {p : Parsed (σ := ρ)}
    (gnu : bald_input_storage.LinkStorage.lld_input_validation (σ := ρ) storage = ok false)
    (eager : Eager sections)
    (h : parse_with_mode (σ := ρ) par storage nm data sections (count,symtab) n false = ok (.Ok p)) :
    p.lazy.val = [] := by
  unfold parse_with_mode at h
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by cases no
  obtain ⟨_,h⟩ := h
  unfold parse_impl at h
  dsimp only at h
  peel h with slots made
  peel h with o cut
  peel h with machine word
  peel h with ordered _ord
  obtain ⟨none_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with s empty
    peel h with s1 empty1
    cases same h
    cases same empty
    cases same empty1
    rfl
  peel h with tables made1
  peel h with nsyms _n
  peel h with own _o
  peel h with kind _i
  peel h with image _i
  peel h with b _b
  peel h with b1 _b1
  peel h with r run
  obtain ⟨pass,tables1,later,slots1,found⟩ := r
  dsimp only [Std.uncurry] at h
  peel h with r checked
  peel h with cf go
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr => exact (residual h).elim
  peel h with cf1 go1
  obtain ⟨⟨⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go1
  case inr => exact (residual h).elim
  peel h with lazy_ kept_
  peel h with w first
  peel h with t2 read
  cases same h
  have nil_ := headers (q := ⟨storage,nm,data,sections,nsyms,own,machine,image,b,b1⟩)
    gnu eager (by simp) run
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z mem
  exact List.not_mem_nil (nil_ ▸ lazy_ok kept_ z mem)

#print axioms eager_read
end LinkReference.Equivalence.DriverRefusalTables
