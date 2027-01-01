import ParseTables
import ParseLoops

/-! The walk over the section headers finds the symbol table, its table of
extended section indices and whether any section holds relocations. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open bald_elf_abi (Shdr)
open bald_input_parse_tables (SectionScan)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The section is a table of relocations. -/
def tabled (x : Shdr) : Bool := x.sh_type.val == 4 || x.sh_type.val == 9 || x.sh_type.val == 0x40000014

theorem count_next {l : List Shdr} {k n : Nat} {x} (here : l[k]? = some x) (h : (l.take k).countP tabled ≤ n) : (l.take (k+1)).countP tabled ≤ n+1 := by
  rw [List.take_add_one,here,List.countP_append]
  have : (some x).toList.countP tabled ≤ 1 := List.countP_le_length.trans (by simp)
  omega

theorem count_same {l : List Shdr} {k n : Nat} {x} (here : l[k]? = some x) (h : (l.take k).countP tabled ≤ n)
    (other : x.sh_type.val ≠ 4 ∧ x.sh_type.val ≠ 9 ∧ x.sh_type.val ≠ 0x40000014) : (l.take (k+1)).countP tabled ≤ n := by
  rw [List.take_add_one,here,List.countP_append]
  simpa [tabled,other] using h

/-- What the scan knows about the sections before `k`. -/
structure Seen (l : List Shdr) (k : Nat) (s : SectionScan) : Prop where
  table : ∀ i, s.symtab = some i → i.val < k ∧ ∃ x, l[i.val]? = some x ∧ x.sh_type.val = 2
  noTable : s.symtab = none → ∀ (j : Nat) x, j < k → l[j]? = some x → x.sh_type.val ≠ 2
  extra : ∀ j n, s.shndx_ext = some (j,n) → j.val < k ∧ ∃ x, l[j.val]? = some x ∧ x.sh_type.val = 18 ∧
    n.val = x.sh_link.val ∧ ∀ i, s.symtab = some i → n = i
  noExtra : s.shndx_ext = none → ∀ (j : Nat) x, j < k → l[j]? = some x → x.sh_type.val = 18 →
    ∃ i, s.symtab = some i ∧ x.sh_link.val ≠ i.val
  enough : (l.take k).countP tabled ≤ s.relocation_tables.val
  few : s.relocation_tables.val ≤ min k l.length
  groups : l.length ≤ 4294967296 → s.groups.val.map (·.val) = (List.range k).filter fun j => (l[j]?).any (·.sh_type.val == 17)

omit [Calls σ] in
/-- If nothing is counted, there is no table. -/
theorem Seen.rows {l : List Shdr} {k} {s : SectionScan} (h : Seen l k s) (zero : s.relocation_tables.val = 0) (j : Nat) (x) (lt : j < k)
    (at_ : l[j]? = some x) : x.sh_type.val ≠ 4 ∧ x.sh_type.val ≠ 9 ∧ x.sh_type.val ≠ 0x40000014 := by
  have none_ := h.enough
  rw [zero,Nat.le_zero,List.countP_eq_zero] at none_
  have := none_ x (List.mem_of_getElem? (by rw [List.getElem?_take_of_lt lt]; exact at_))
  simpa [tabled] using this

/-- The three results that the proofs need. -/
def SameFinds (s t : SectionScan) : Prop :=
  t.symtab = s.symtab ∧ t.shndx_ext = s.shndx_ext ∧ t.relocation_tables = s.relocation_tables ∧ t.groups = s.groups

omit [Calls σ] in
theorem Seen.of {l k} {s t : SectionScan} (h : Seen l k s) (e : SameFinds s t) : Seen l k t := by
  obtain ⟨a,b,c,d⟩ := e
  constructor
  · rw [a]; exact h.table
  · rw [a]; exact h.noTable
  · rw [a,b]; exact h.extra
  · rw [a,b]; exact h.noExtra
  · rw [c]; exact h.enough
  · rw [c]; exact h.few
  · rw [d]; exact h.groups

omit [Calls σ] in
/-- The list of groups after a section of another type. -/
theorem Seen.same {l : List Shdr} {k} {s : SectionScan} (seen : Seen l k s) {x} (here : l[k]? = some x) (other : x.sh_type.val ≠ 17)
    (small : l.length ≤ 4294967296) :
    s.groups.val.map (·.val) = (List.range (k+1)).filter fun j => (l[j]?).any (·.sh_type.val == 17) := by
  rw [List.range_succ,List.filter_append,seen.groups small]
  simp [here,other]

theorem gnu_same {s t : SectionScan} {x nm p b}
    (h : SectionScan.note_gnu s x nm p = ok (b,t)) : SameFinds s t := by
  unfold SectionScan.note_gnu at h
  peel h with a _a
  peel h with ir _ir
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · cases same h; exact ⟨rfl,rfl,rfl,rfl⟩
    peel h with c _c
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · cases same h; exact ⟨rfl,rfl,rfl,rfl⟩
    peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with u4 _4
    cases same h; exact ⟨rfl,rfl,rfl,rfl⟩
  · peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with u4 _4
    cases same h; exact ⟨rfl,rfl,rfl,rfl⟩

/-- The shortcut only skips name and feature work. It always goes through
the same section-type dispatch and cannot tell the walk to stop. -/
theorem note_path {s t : SectionScan} {i x nm p b} (h : SectionScan.note s i x nm p = ok (b,t)) :
    (SectionScan.ordinary x nm = ok true ∧ b = false ∧ SectionScan.note_kind s i x nm = ok t) ∨
    SectionScan.note_special s i x nm p = ok (b,t) := by
  unfold SectionScan.note at h
  peel h with yes run
  rcases tested h with ⟨eq,h⟩ | ⟨_,h⟩
  · peel h with found kind
    cases same h
    exact .inl ⟨eq ▸ run,rfl,kind⟩
  exact .inr h

theorem note_ok {s t : SectionScan} {i x nm p} (h : SectionScan.note s i x nm p = ok (false,t)) :
    ∃ r, SameFinds s r ∧ SectionScan.note_kind r i x nm = ok t := by
  obtain ⟨_,_,kind⟩ | h := note_path h
  · exact ⟨s,⟨rfl,rfl,rfl,rfl⟩,kind⟩
  unfold SectionScan.note_special at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with g _g
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · peel h with r gnu
    obtain ⟨b,r⟩ := r
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · cases same h
    peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with r2 kind
    cases same h
    have := gnu_same gnu
    refine ⟨_,?_,kind⟩
    exact this
  · peel h with u1 _1
    peel h with u2 _2
    peel h with u3 _3
    peel h with r2 kind
    cases same h
    refine ⟨_,?_,kind⟩
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- The object has at most one table of extended section indices. -/
def OneExtra (l : List Shdr) : Prop :=
  ∀ (i j : Nat) x y, l[i]? = some x → l[j]? = some y → x.sh_type.val = 18 → y.sh_type.val = 18 → i = j

omit [Calls σ] in
/-- Nothing that the scan looks for is in a section of another type. -/
theorem Seen.next {l : List Shdr} {k} {s : SectionScan} (seen : Seen l k s) {x} (here : l[k]? = some x)
    (a : x.sh_type.val ≠ 2 ∨ s.symtab ≠ none) (b : x.sh_type.val ≠ 18)
    (c : x.sh_type.val ≠ 4 ∧ x.sh_type.val ≠ 9 ∧ x.sh_type.val ≠ 0x40000014) (g : x.sh_type.val ≠ 17) : Seen l (k+1) s := by
  have old {j y} (lt : j < k+1) (at_ : l[j]? = some y) : j < k ∨ y = x := by
    by_cases e : j = k
    · rw [e,here] at at_; exact .inr (Option.some.inj at_).symm
    · exact .inl (by omega)
  constructor
  · intro i h
    obtain ⟨lt,rest⟩ := seen.table i h
    exact ⟨by omega,rest⟩
  · intro none_ j y lt at_
    rcases old lt at_ with h | rfl
    · exact seen.noTable none_ j y h at_
    · exact a.resolve_right fun f => f none_
  · intro j n h
    obtain ⟨lt,rest⟩ := seen.extra j n h
    exact ⟨by omega,rest⟩
  · intro none_ j y lt at_ kind
    rcases old lt at_ with h | rfl
    · exact seen.noExtra none_ j y h at_ kind
    · exact (b kind).elim
  · exact count_same here seen.enough c
  · have := seen.few; omega
  · exact seen.same here g

omit [Calls σ] in
/-- Another table of relocations. -/
theorem Seen.count {l : List Shdr} {k} {s t : SectionScan} (seen : Seen l k s) {x} (here : l[k]? = some x)
    (more : t.relocation_tables.val = s.relocation_tables.val + 1) (a : x.sh_type.val ≠ 2) (b : x.sh_type.val ≠ 18)
    (c : t.symtab = s.symtab) (d : t.shndx_ext = s.shndx_ext) (e : t.groups = s.groups) (g : x.sh_type.val ≠ 17) : Seen l (k+1) t := by
  have old {j y} (lt : j < k+1) (at_ : l[j]? = some y) : j < k ∨ y = x := by
    by_cases e : j = k
    · rw [e,here] at at_; exact .inr (Option.some.inj at_).symm
    · exact .inl (by omega)
  constructor
  · intro i h
    rw [c] at h
    obtain ⟨lt,rest⟩ := seen.table i h
    exact ⟨by omega,rest⟩
  · intro none_ j y lt at_
    rw [c] at none_
    rcases old lt at_ with h | rfl
    · exact seen.noTable none_ j y h at_
    · exact a
  · intro j n h
    rw [d] at h
    obtain ⟨lt,rest⟩ := seen.extra j n h
    rw [c]
    exact ⟨by omega,rest⟩
  · intro none_ j y lt at_ kind
    rw [d] at none_
    rw [c]
    rcases old lt at_ with h | rfl
    · exact seen.noExtra none_ j y h at_ kind
    · exact (b kind).elim
  · rw [more]; exact count_next here seen.enough
  · have := seen.few
    have := (List.getElem?_eq_some_iff.mp here).1
    omega
  · rw [e]; exact seen.same here g

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem kind_ok {l : Slice Shdr} (one : OneExtra l.val) {k} {s t : SectionScan} (seen : Seen l.val k s) {i x nm}
    (at_ : i.val = k) (here : l.val[k]? = some x) (h : SectionScan.note_kind s i x nm = ok t) : Seen l.val (k+1) t := by
  have old {j y} (lt : j < k+1) (at_ : l.val[j]? = some y) : j < k ∨ (j = k ∧ y = x) := by
    by_cases e : j = k
    · rw [e,here] at at_; exact .inr ⟨e,(Option.some.inj at_).symm⟩
    · exact .inl (by omega)
  unfold SectionScan.note_kind at h
  split at h
  · rename_i kind
    cases same h
    exact seen.next here (.inl (by rw [kind]; decide)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
  · rename_i kind
    cases same h
    exact seen.next here (.inl (by rw [kind]; decide)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
  · rename_i kind
    rcases tested h with ⟨none_,h⟩ | ⟨some_,h⟩
    · have none_ : s.symtab = none := by simpa using none_
      peel h with o kept
      cases same h
      constructor
      · intro j e
        cases e
        exact ⟨by omega,x,by rw [at_]; exact here,by rw [kind]; decide⟩
      · intro e; cases e
      · intro j n e
        dsimp only at e
        subst e
        cases before : s.shndx_ext with
        | none => rw [before] at kept; simp [core.option.Option.filter] at kept
        | some p =>
          rw [before] at kept
          simp only [core.option.Option.filter] at kept
          peel kept with keep test
          have kept := same kept
          split at kept
          case isFalse => cases kept
          cases kept
          obtain ⟨lt,y,a,b,c,_⟩ := seen.extra j n before
          refine ⟨by omega,y,a,b,c,?_⟩
          intro i' e
          cases e
          simp [SectionScan.note_kind.closure.Insts.CoreOpsFunctionFnOnceTupleShared5PairUsizeUsizeBool.call_once] at test
          subst test
          simpa using ‹decide _ = true›
      · intro e j y lt at' extra
        refine ⟨i,rfl,?_⟩
        dsimp only at e
        rcases old lt at' with h | ⟨_,rfl⟩
        · cases before : s.shndx_ext with
          | none =>
            obtain ⟨_,e,_⟩ := seen.noExtra before j y h at' extra
            rw [none_] at e
            cases e
          | some p =>
            obtain ⟨m,n⟩ := p
            obtain ⟨_,z,a,b,c,_⟩ := seen.extra m n before
            obtain rfl := one _ _ _ _ a at' b extra
            rw [a] at at'
            cases at'
            rw [before,e] at kept
            simp only [core.option.Option.filter] at kept
            peel kept with keep test
            have kept := same kept
            split at kept <;> cases kept
            simp [SectionScan.note_kind.closure.Insts.CoreOpsFunctionFnOnceTupleShared5PairUsizeUsizeBool.call_once] at test
            subst test
            rw [← c]
            intro eq
            simp [UScalar.eq_of_val_eq eq] at *
        · rw [kind] at extra; exact absurd extra (by decide)
      · exact count_same here seen.enough (by rw [kind]; decide)
      · have := seen.few; dsimp only; omega
      · exact seen.same here (by rw [kind]; decide)
    · cases same h
      exact seen.next here (.inr (by simpa using some_)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
  · rename_i kind
    have empty : s.shndx_ext = none := by
      cases before : s.shndx_ext with
      | none => rfl
      | some p =>
        obtain ⟨lt,y,a,b,_⟩ := seen.extra p.1 p.2 before
        have := one _ _ _ _ a here b (by rw [kind]; decide)
        omega
    rw [empty] at h
    peel h with o none_
    obtain rfl : o = none := by simpa [core.option.Option.map,eq_comm] using none_
    peel h with link wide
    obtain rfl := same wide
    peel h with b pick
    have set : ∀ {r : SectionScan}, r.symtab = s.symtab → r.relocation_tables = s.relocation_tables → r.groups = s.groups →
        r.shndx_ext = some (i,UScalar.cast .Usize x.sh_link) →
        (∀ q, s.symtab = some q → (UScalar.cast .Usize x.sh_link : Usize) = q) → Seen l.val (k+1) r := by
      intro r a b g c link
      constructor
      · intro j e
        rw [a] at e
        obtain ⟨lt,rest⟩ := seen.table j e
        exact ⟨by omega,rest⟩
      · intro e j y lt at'
        rw [a] at e
        rcases old lt at' with h | ⟨_,rfl⟩
        · exact seen.noTable e j y h at'
        · rw [kind]; decide
      · intro j n e
        rw [c] at e
        cases e
        refine ⟨by omega,x,by rw [at_]; exact here,by rw [kind]; decide,widened _,?_⟩
        rw [a]; exact link
      · intro e; rw [c] at e; cases e
      · rw [b]; exact count_same here seen.enough (by rw [kind]; decide)
      · have := seen.few; rw [b]; omega
      · rw [g]; exact seen.same here (by rw [kind]; decide)
    have skip : (∃ q, s.symtab = some q ∧ x.sh_link.val ≠ q.val) → Seen l.val (k+1) s := by
      intro other
      constructor
      · intro j e
        obtain ⟨lt,rest⟩ := seen.table j e
        exact ⟨by omega,rest⟩
      · intro e j y lt at'
        rcases old lt at' with h | ⟨_,rfl⟩
        · exact seen.noTable e j y h at'
        · rw [kind]; decide
      · intro j n e; rw [empty] at e; cases e
      · intro _ j y lt at' extra
        rcases old lt at' with h | ⟨_,rfl⟩
        · exact seen.noExtra empty j y h at' extra
        · exact other
      · exact count_same here seen.enough (by rw [kind]; decide)
      · have := seen.few; omega
      · exact seen.same here (by rw [kind]; decide)
    unfold bald_elf64_view.select_symtab_companion at pick
    cases table : s.symtab with
    | none =>
      rw [table] at pick
      simp only [core.option.Option.is_none_or] at pick
      obtain rfl := same pick
      rw [ite_eq_left rfl] at h
      peel h with wide _w
      cases same _w
      cases same h
      exact set rfl rfl rfl rfl (by intro q e; rw [table] at e; cases e)
    | some q =>
      rw [table] at pick
      dsimp only at pick
      rcases tested pick with ⟨eq,pick⟩ | ⟨ne,pick⟩
      · have : b = true := by
          simpa [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq,eq_comm] using pick
        subst this
        rw [ite_eq_left rfl] at h
        peel h with wide _w
        cases same _w
        cases same h
        refine set rfl rfl rfl rfl ?_
        intro p e
        rw [table] at e
        cases e
        exact eq
      · obtain rfl := same pick
        cases same h
        refine skip ⟨q,table,?_⟩
        rw [← widened]
        exact fun e => ne (UScalar.eq_of_val_eq e)
  iterate 3
    rename_i kind
    peel h with n sum
    have := seen.few
    have := (List.getElem?_eq_some_iff.mp here).1
    have more : n.val = s.relocation_tables.val + 1 := by sum sum under l.len
    cases same h
    exact seen.count here more (by rw [kind]; decide) (by rw [kind]; decide) rfl rfl rfl (by rw [kind]; decide)
  · rename_i kind
    peel h with f _f
    cases same h
    exact (seen.next here (.inl (by rw [kind]; decide)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)).of ⟨rfl,rfl,rfl,rfl⟩
  · rename_i kind
    have seen := seen.next here (.inl (by rw [kind]; decide)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
    peel h with a _a
    peel h with b _b
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩ <;> cases same h
    · exact seen.of ⟨rfl,rfl,rfl,rfl⟩
    · exact seen
  · rename_i kind
    cases same h
    exact (seen.next here (.inl (by rw [kind]; decide)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)).of ⟨rfl,rfl,rfl,rfl⟩
  · rename_i kind
    have seen := seen.next here (.inl (by rw [kind]; decide)) (by rw [kind]; decide) (by rw [kind]; decide) (by rw [kind]; decide)
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with a _a
      peel h with b _b
      cases same h
      exact seen.of ⟨rfl,rfl,rfl,rfl⟩
    · cases same h
      exact seen
  · rename_i kind
    peel h with id number_
    peel h with v push
    cases same h
    have old_ {j : Nat} {y} (lt : j < k+1) (at' : l.val[j]? = some y) : j < k ∨ y.sh_type.val = 17 := by
      rcases old lt at' with h | ⟨_,rfl⟩
      · exact .inl h
      · exact .inr (by rw [kind]; decide)
    constructor
    · intro j e
      obtain ⟨lt,rest⟩ := seen.table j e
      exact ⟨by omega,rest⟩
    · intro e j y lt at'
      rcases old_ lt at' with h | h
      · exact seen.noTable e j y h at'
      · omega
    · intro j n e
      obtain ⟨lt,rest⟩ := seen.extra j n e
      exact ⟨by omega,rest⟩
    · intro e j y lt at' extra
      rcases old_ lt at' with h | h
      · exact seen.noExtra e j y h at' extra
      · omega
    · exact count_same here seen.enough (by rw [kind]; decide)
    · have := seen.few; dsimp only; omega
    · intro small
      have lt := (List.getElem?_eq_some_iff.mp here).1
      have id_ : id.val = k := by
        unfold bald_input_types.SectionId.from_usize_unchecked at number_
        have cast : (UScalar.cast .U32 i : Std.U32) = id := by
          first
            | (peel number_ with a _a; exact (same _a).trans (same number_))
            | (peel number_ with a _a; peel number_ with b _b; peel number_ with c _c; exact (same _c).trans (same number_))
        rw [← cast,UScalar.cast_val_eq,at_]
        exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt small)
      have grown : v.val = s.groups.val ++ [id] := by
        unfold alloc.vec.Vec.push at push
        dsimp only at push
        split at push
        · cases same push; simp
        · simp at push
      have yes : ((l.val[k]?).any fun y => y.sh_type.val == 17) = true := by 
        rw [here]
        show (x.sh_type.val == 17) = true
        rw [kind]; decide
      dsimp only
      rw [grown,List.map_append,seen.groups small,List.range_succ,List.filter_append,List.filter_cons_of_pos (p := fun j => (l.val[j]?).any fun y : Shdr => y.sh_type.val == 17) yes]
      simp [id_]
  · cases same h
    have differs {v : Std.U32} (h : x.sh_type = v → False) : x.sh_type.val ≠ v.val := fun e => h (UScalar.eq_of_val_eq e)
    exact seen.next here (.inl (differs (v := 2#u32) (by assumption))) (differs (v := 18#u32) (by assumption))
      ⟨differs (v := 4#u32) (by assumption),differs (v := 9#u32) (by assumption),
        differs (v := 0x40000014#u32) (by assumption)⟩ (differs (v := 17#u32) (by assumption))

/-- Read one section header, keeping what is known. -/
theorem walked_ok {l : Slice Shdr} (one : OneExtra l.val) {k} {s t : SectionScan} (seen : Seen l.val k s) {i x nm p}
    (at_ : i.val = k) (here : l.val[k]? = some x) (h : SectionScan.note s i x nm p = ok (false,t)) : Seen l.val (k+1) t := by
  obtain ⟨r,same_,kind⟩ := note_ok h
  exact kind_ok one (seen.of same_) at_ here kind

/-- The checks that each section header passes. -/
def Checked (names : Slice Std.U8) (x : Shdr) : Prop :=
  x.sh_name.val < names.len.val ∧ (x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64) = 0#u64

/-- The walk ends here without an object. -/
macro "failure " h:ident : tactic =>
  `(tactic| (refine .inr ?_
             repeat (replace $h:ident := ParseRun.bind_ok.mp $h:ident; obtain ⟨_,_,$h:ident⟩ := $h:ident)
             cases ParseRun.same $h:ident
             refine ⟨_,rfl,?_⟩
             intro _ e
             first
               | (cases e; done)
               | (cases e; exact (ParseRun.residual (by assumption)).elim)))

open bald_input_parse_tables in
theorem steps_ok {nm : Str} {d : Slice Std.U8} {e l names policy} {it back s ns y} (one : OneExtra l.val) {k}
    (at_ : Before l k it) (seen : Seen l.val k s) (old : ∀ (j : Nat) x, j < k → l.val[j]? = some x → Checked names x)
    (h : walk_sections_loop.body nm d e l names policy it back s ns = ok y) :
    (∃ it' back' s' ns', y = .cont (it',back',s',ns') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ Seen l.val (k+1) s' ∧
      ∀ (j : Nat) x, j < k+1 → l.val[j]? = some x → Checked names x) ∨
    ∃ z, y = .done z ∧ ∀ t, z = .Ok (.Object t) → Seen l.val l.val.length t ∧
      ∀ x ∈ l.val, Checked names x := by
  unfold walk_sections_loop.body at h
  peel h with r step
  obtain ⟨o,it'⟩ := r
  obtain ⟨rfl,done⟩ | ⟨i,x,rfl,pos,here,at'⟩ := next_ok at_ step
  · peel h with f _f
    peel h with g _g
    obtain ⟨r,_⟩ := g
    peel h with c go
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
    · cases same h
      refine .inr ⟨_,rfl,?_⟩
      intro t e
      cases e
      have all : k = l.val.length ∨ l.val.length < k := by omega
      constructor
      · have : Seen l.val l.val.length s := by
          constructor
          · intro i e
            obtain ⟨_,x,a,b⟩ := seen.table i e
            exact ⟨(List.getElem?_eq_some_iff.mp a).1,x,a,b⟩
          · intro e j x lt
            exact seen.noTable e j x (by omega)
          · intro j n e
            obtain ⟨_,x,a,b⟩ := seen.extra j n e
            exact ⟨(List.getElem?_eq_some_iff.mp a).1,x,a,b⟩
          · intro e j x lt
            exact seen.noExtra e j x (by omega)
          · rw [List.take_length]
            have := seen.enough
            rwa [List.take_of_length_le (by omega)] at this
          · have := seen.few; omega
          · intro small
            have more : ((List.range (k - l.val.length)).map (l.val.length + ·)).filter (fun j => (l.val[j]?).any (·.sh_type.val == 17)) = [] := by
              refine List.filter_eq_nil_iff.mpr fun j mem => ?_
              obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
              rw [List.getElem?_eq_none (Nat.le_add_right _ _)]
              simp
            rw [seen.groups small]
            conv => lhs; rw [show k = l.val.length + (k - l.val.length) by omega]
            rw [List.range_add,List.filter_append,more,List.append_nil]
        exact this.of ⟨rfl,rfl,rfl,rfl⟩
      · intro x mem
        obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
        exact old j _ (by omega) (List.getElem?_eq_getElem lt)
    · dsimp only at h
      failure h
  · peel h with ahead _a
    peel h with _u _p
    have next (small : ¬names.len ≤ (UScalar.cast .Usize x.sh_name : Usize))
        (even : ¬((x.sh_addralign &&& core.num.U64.wrapping_sub x.sh_addralign 1#u64) != 0#u64) = true)
        {nm} (note : ∃ s', SectionScan.note s i x nm policy.probe_lto = ok (false,s') ∧
          ∃ back' ns', y = .cont (it',back',s',ns')) :
        ∃ it' back' s' ns', y = .cont (it',back',s',ns') ∧ k < l.val.length ∧ Before l (k+1) it' ∧ Seen l.val (k+1) s' ∧
          ∀ (j : Nat) x, j < k+1 → l.val[j]? = some x → Checked names x := by
      obtain ⟨s',note,back',ns',e⟩ := note
      refine ⟨it',back',s',ns',e,(List.getElem?_eq_some_iff.mp here).1,at',walked_ok one seen pos here note,?_⟩
      intro j z lt get
      by_cases eq : j = k
      · rw [eq,here] at get
        cases get
        refine ⟨?_,by simpa only [bne_iff_ne,ne_eq,not_not] using even⟩
        have := widened x.sh_name
        scalar_tac
      · exact old j z (by omega) get
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
    · peel h with n wide
      obtain rfl := same wide
      rcases tested h with ⟨_,h⟩ | ⟨small,h⟩
      · failure h
      peel h with m _m
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
      · failure h
      peel h with w _w
      obtain rfl := same _w
      peel h with v _v
      obtain rfl := same _v
      rcases tested h with ⟨_,h⟩ | ⟨even,h⟩
      · failure h
      peel h with label _n
      peel h with r _r
      obtain ⟨r,ns1,b⟩ := r
      peel h with c go
      obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · dsimp only at h
        peel h with r note
        obtain ⟨b,s1⟩ := r
        rcases tested h with ⟨_,h⟩ | ⟨no,h⟩
        · failure h
        peel h with inside _i
        rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
        · refine .inl (next (nm := label) small even ⟨s1,?_,_,_,(same h).symm⟩)
          rw [note]
          simpa using no
        · failure h
      · dsimp only at h
        failure h
    · peel h with w0 _w0
      obtain rfl := same _w0
      peel h with v0 _v0
      obtain rfl := same _v0
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
      · failure h
      peel h with n wide
      obtain rfl := same wide
      rcases tested h with ⟨_,h⟩ | ⟨small,h⟩
      · failure h
      peel h with m _m
      rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
      · failure h
      peel h with w _w
      obtain rfl := same _w
      peel h with v _v
      obtain rfl := same _v
      rcases tested h with ⟨_,h⟩ | ⟨even,h⟩
      · failure h
      peel h with label _n
      peel h with r _r
      obtain ⟨r,ns1,b⟩ := r
      peel h with c go
      obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · dsimp only at h
        peel h with r note
        obtain ⟨b,s1⟩ := r
        rcases tested h with ⟨_,h⟩ | ⟨no,h⟩
        · failure h
        peel h with inside _i
        rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
        · refine .inl (next (nm := label) small even ⟨s1,?_,_,_,(same h).symm⟩)
          rw [note]
          simpa using no
        · failure h
      · dsimp only at h
        failure h

open bald_input_parse_tables in
theorem loop_seen {nm : Str} {d : Slice Std.U8} {e l names policy} {it back s ns z} (one : OneExtra l.val)
    (at_ : Before l 0 it) (seen : Seen l.val 0 s)
    (h : walk_sections_loop it back nm d e l names policy s ns = ok (.Ok (.Object z))) :
    Seen l.val l.val.length z ∧ ∀ x ∈ l.val, Checked names x := by
  unfold walk_sections_loop at h
  refine loop_ok
    (fun p => ∃ k, Before l k p.1 ∧ Seen l.val k p.2.2.1 ∧ ∀ (j : Nat) x, j < k → l.val[j]? = some x → Checked names x)
    (fun p => l.val.length - p.1.count.val)
    (fun z => ∀ t, z = .Ok (.Object t) → Seen l.val l.val.length t ∧ ∀ x ∈ l.val, Checked names x)
    ?_ ?_ _ _ ⟨0,at_,seen,by intro j _ lt; omega⟩ h z rfl
  · rintro ⟨it,back,s,ns⟩ y ⟨k,at_,seen,old⟩ step
    obtain ⟨it',back',s',ns',e,lt,at',rest⟩ | ⟨_,e,_⟩ := steps_ok one at_ seen old step
    · cases e
      refine ⟨⟨k+1,at',rest⟩,?_⟩
      have a : it.count.val = k := at_.2
      have b : it'.count.val = k+1 := at'.2
      dsimp only
      omega
    · cases e
  · rintro ⟨it,back,s,ns⟩ y ⟨k,at_,seen,old⟩ step
    obtain ⟨_,_,_,_,e,_⟩ | ⟨_,e,rest⟩ := steps_ok one at_ seen old step
    · cases e
    · cases e
      exact rest

open bald_input_parse_tables in
omit [Calls σ] in
theorem walk_ok {storage} {nm : Str} {headers policy z} (one : OneExtra headers.sections.val)
    (h : walk_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z))) :
    Seen headers.sections.val headers.sections.val.length z ∧ ∀ x ∈ headers.sections.val, Checked headers.shstrtab x := by
  unfold walk_sections at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with d _d
  peel h with r _r
  obtain ⟨r,_⟩ := r
  peel h with cf go
  obtain ⟨cf,_⟩ := cf
  cases cf with
  | Break e =>
    cases r with
    | Ok v => simp [core.result.Result.Insts.CoreOpsTry.branch_mut] at go
    | Err e' =>
      have := (congrArg Prod.fst (same go))
      dsimp only at this h
      cases this
      exact (residual h).elim
  | Continue v =>
    peel h with it first
    cases same first
    peel h with it start
    cases same start
    refine loop_seen one ⟨rfl,rfl⟩ ?_ h
    constructor <;> intros <;> first | omega | contradiction | simp [alloc.vec.Vec.new]

/-- An alignment that is not a power of two is replaced by its lowest set bit. -/
def Repaired (x y : Shdr) : Prop :=
  y = {x with sh_addralign := x.sh_addralign &&& UScalar.wrapping_sub 0#u64 x.sh_addralign}

/-- What the loop will do to the rest of the headers it has not reached. -/
def Repairs (l : List Shdr) (k : Nat) (back : core.slice.iter.IterMut Shdr → core.slice.iter.IterMut Shdr) : Prop :=
  ∀ im, im.slice.val.length = l.length → (back im).slice.val.length = l.length ∧ ∀ j : Nat,
    (j < k → ∀ x y, l[j]? = some x → (back im).slice.val[j]? = some y → Repaired x y) ∧
    (k ≤ j → (back im).slice.val[j]? = im.slice.val[j]?)

theorem repair_step {l : List Shdr} {it : core.slice.iter.IterMut Shdr} {back k y} (at_ : it.i = k)
    (seen : Repairs l k back) (cur : it.slice.val = l)
    (h : bald_input_parse_tables.normalize.normalize_section_alignments_loop.body it back = ok y) :
    (∃ it' back', y = .cont (it',back') ∧ it'.i = k+1 ∧ k < l.length ∧ it'.slice.val = l ∧ Repairs l (k+1) back') ∨
    ∃ im, y = .done im ∧ List.Forall₂ Repaired l im.slice.val := by
  obtain ⟨sl,i⟩ := it
  dsimp only at at_ cur
  subst at_ cur
  unfold bald_input_parse_tables.normalize.normalize_section_alignments_loop.body core.slice.iter.IteratorIterMut.next at h
  by_cases lt : i < sl.val.length
  · have lt' : i < sl.len.val := lt
    have here : sl.val[i]? = some sl[i] := List.getElem?_eq_getElem lt
    simp only [lt',_root_.dite_true] at h
    replace h := bind_ok.mp h
    obtain ⟨r,first,h⟩ := h
    cases same first
    peel h with n neg
    cases same neg
    peel h with a and_
    cases same and_
    cases same h
    refine .inl ⟨_,_,rfl,rfl,lt,rfl,?_⟩
    intro im len
    obtain ⟨size,rest⟩ := seen ⟨im.slice.setAtNat i _,im.i⟩ (by simpa [Slice.setAtNat] using len)
    refine ⟨size,fun j => ?_⟩
    obtain ⟨a,b⟩ := rest j
    constructor
    · intro less x y get got
      by_cases eq : j = i
      · dsimp only at got
        rw [b (by omega)] at got
        rw [eq,here] at get
        cases get
        simp only [Slice.setAtNat,Slice.from_val,eq] at got
        rw [List.getElem?_set_self (by omega)] at got
        cases got
        rfl
      · exact a (by omega) x y get got
    · intro le
      dsimp only
      rw [b (by omega)]
      simp only [Slice.setAtNat,Slice.from_val]
      exact List.getElem?_set_ne (by omega)
  · have lt' : ¬i < sl.len.val := lt
    simp only [lt',_root_.dite_false] at h
    replace h := bind_ok.mp h
    obtain ⟨r,first,h⟩ := h
    cases same first
    cases same h
    refine .inr ⟨_,rfl,?_⟩
    obtain ⟨size,rest⟩ := seen ⟨sl,i⟩ rfl
    rw [List.forall₂_iff_get]
    refine ⟨size.symm,?_⟩
    intro j a b
    exact (rest j).1 (by omega) _ _ (List.getElem?_eq_getElem a) (List.getElem?_eq_getElem b)

omit [Calls σ] in
theorem repaired_ok {storage} {l m : Slice Shdr} (h : bald_input_parse_tables.normalize.normalize_section_alignments storage l = ok m) :
    List.Forall₂ Repaired l.val m.val := by
  unfold bald_input_parse_tables.normalize.normalize_section_alignments at h
  peel h with c copy
  cases same copy
  peel h with i iter
  cases same iter
  peel h with b loop_
  cases same h
  unfold bald_input_parse_tables.normalize.normalize_section_alignments_loop at loop_
  refine loop_ok
    (fun p => ∃ k, p.1.i = k ∧ Repairs l.val k p.2 ∧ p.1.slice.val = l.val)
    (fun p => l.val.length - p.1.i)
    (fun im => List.Forall₂ Repaired l.val im.slice.val)
    ?_ ?_ _ _ ⟨0,rfl,fun im len => ⟨len,fun j => ⟨by omega,fun _ => rfl⟩⟩,rfl⟩ loop_
  · rintro ⟨it,back⟩ y ⟨k,at_,seen,cur⟩ step
    obtain ⟨it',back',e,at',lt,cur',rest⟩ | ⟨_,e,_⟩ := repair_step at_ seen cur step
    · cases e
      refine ⟨⟨k+1,at',rest,cur'⟩,?_⟩
      dsimp only at at_ ⊢
      omega
    · cases e
  · rintro ⟨it,back⟩ y ⟨k,at_,seen,cur⟩ step
    obtain ⟨_,_,e,_⟩ | ⟨_,e,rest⟩ := repair_step at_ seen cur step
    · cases e
    · cases e
      exact rest

/-- An alignment of zero or a power of two stays. -/
theorem Repaired.kept {x y : Shdr} (h : Repaired x y) (p : x.sh_addralign.val = 0 ∨ ∃ n, x.sh_addralign.val = 2^n) : y = x := by
  unfold Repaired at h
  subst h
  have : x.sh_addralign &&& UScalar.wrapping_sub 0#u64 x.sh_addralign = x.sh_addralign := by
    apply UScalar.eq_of_val_eq
    have : x.sh_addralign.val &&& ((0 + (2^64 - x.sh_addralign.val)) % 2^64) = x.sh_addralign.val := by
      have small := x.sh_addralign.hBounds
      rcases p with p | ⟨n,p⟩
      · rw [p]; rfl
      · rw [p] at small ⊢
        have : n < 64 := (Nat.pow_lt_pow_iff_right (by omega)).mp small
        interval_cases n <;> rfl
    rw [UScalar.val_and,UScalar.wrapping_sub_val_eq,UScalar.size_def]
    exact this
  rw [this]

open bald_input_parse_tables in
omit [Calls σ] in
theorem scan_ok {storage} {nm : Str} {headers headers' policy z}
    (one : OneExtra headers.sections.val)
    (h : scan_sections (σ := σ) storage nm headers policy = ok (.Ok (.Object z),headers')) :
    (∃ l, headers' = {headers with sections := l} ∧ List.Forall₂ (fun x y => y = x ∨ Repaired x y) headers.sections.val l.val) ∧
    Seen headers'.sections.val headers'.sections.val.length z ∧
    ∀ x ∈ headers'.sections.val, Checked headers'.shstrtab x := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases v with
    | Object s =>
      peel h with p e
      cases same e
      cases same h
      exact ⟨⟨_,rfl,List.forall₂_same.mpr fun _ _ => .inl rfl⟩,walk_ok one walk⟩
    | Lto =>
      peel h with p e
      cases same e
      cases same h
    | Unaligned =>
      peel h with p e
      cases same e
      replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,h⟩ := h
      peel h with l norm
      peel h with r walk
      cases same h
      have all := repaired_ok norm
      have one' : OneExtra l.val := by
        have back {i : Nat} {y} (h : l.val[i]? = some y) :
            ∃ x, headers.sections.val[i]? = some x ∧ y.sh_type = x.sh_type := by
          obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
          have lt' : i < headers.sections.val.length := by rw [all.length_eq]; exact lt
          refine ⟨_,List.getElem?_eq_getElem lt',?_⟩
          have := (List.forall₂_iff_get.mp all).2 i lt' lt
          unfold Repaired at this
          simp only [List.get_eq_getElem] at this
          rw [this]
        intro i j x y a b c d
        obtain ⟨x',a,ea⟩ := back a
        obtain ⟨y',b,eb⟩ := back b
        exact one i j x' y' a b (ea ▸ c) (eb ▸ d)
      exact ⟨⟨_,rfl,all.imp fun _ _ => .inr⟩,walk_ok one' walk⟩
  · peel h with r bad
    cases same h
    exact (residual bad).elim

#print axioms scan_ok

end bald_input_parse
