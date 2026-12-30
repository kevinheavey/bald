import GroupTables
import ParseSymbolErrors
import LinkReferenceRefusal

/-! What the parser refuses in a section group. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open Relr.Elf (number)
open Relr.Elf.Objects (readInfoAs FileInfo Section)
open LinkReference.Equivalence (Malformed Refusal)
open bald_elf_abi (Shdr Sym)
open bald_input_parse_tables bald_input_parse_groups
open bald_input_types (SectionId)
variable {σ : Type} [Foreign σ] [Calls σ]

omit [Foreign σ] [Calls σ] in
/-- A member that the parser refuses is zero or no section. -/
theorem missing_yes {l : Slice Std.U32} {n : Std.Usize} (some_ : 1 ≤ n.val) (few : n.val < 4294967296) (h : missing_member l n = ok true) :
    ∃ (j : Nat) (x : Std.U32), l.val[j]? = some x ∧ (x.val = 0 ∨ n.val ≤ x.val) := by
  unfold missing_member at h
  peel h with it into
  cases same into
  refine loop_ok (Inv := fun (it : core.slice.iter.Iter Std.U32) => it.slice = l) (left := fun it => l.val.length - it.i)
    (Post := fun b => b = true → ∃ (j : Nat) (x : Std.U32), l.val[j]? = some x ∧ (x.val = 0 ∨ n.val ≤ x.val)) ?_ ?_ _ _ rfl h rfl
  · rintro it y whole step
    simp only [missing_member_loop.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok next
    · simp at step
    rw [whole] at here
    have lt := (List.getElem?_eq_some_iff.mp here).1
    peel step with a sub
    peel step with b wide
    peel step with c last
    split at step
    · simp at step
    · cases same step
      exact ⟨whole,by dsimp only at *; omega⟩
  · rintro it z whole step
    simp only [missing_member_loop.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok next
    · cases same step
      simp
    · rw [whole] at here
      peel step with a sub
      peel step with b wide
      peel step with c last
      split at step
      · rename_i big
        cases same step
        refine fun _ => ⟨it.i,x,here,?_⟩
        have sub_ := less sub rfl
        have wide_ : b.val = a.val := by cases same wide; exact widened a
        have total : c.val = n.val - 1 := by diff last using some_
        have big : c.val ≤ b.val := big
        have bound : x.val < 4294967296 := x.hBounds
        rw [wide_,sub_] at big
        omega
      · simp at step

#print axioms missing_yes

omit [Calls σ] in
/-- The name of each symbol lies in the string table and is the one that the reference reads. -/
theorem names_inside {d : Slice Std.U8} {f : FileInfo} {l : List Shdr} {scan : SectionScan} {t : SymbolTables}
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (agree : Agree l f) (seen : Seen l l.length scan) (syms : SymbolsOf d l scan t) :
    t.symbols.val.length = f.symbols.size ∧ ∀ (k : Nat) x, t.symbols.val[k]? = some x → x.st_name.val < t.strtab.val.length ∧
      ∃ s ∈ f.symbols, BaldStage.text t.strtab x.st_name.val = s.name := by
  obtain ⟨_,chosen,_⟩ := header_of ok_
  have tables := LinkObjects.tables ok_
  cases table : scan.symtab with
  | none =>
    have empty := (syms.none_ table).1
    rw [empty]
    refine ⟨?_,fun k x h => by simp at h⟩
    obtain ⟨st,only_,index,_⟩ | ⟨_,_,none_⟩ := chosen
    · exfalso
      have mem : st ∈ f.sections.toList.filter (fun s => s.kind == 2) := by rw [only_]; exact .head _
      obtain ⟨mem,kind⟩ := List.mem_filter.mp mem
      obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp mem
      have slot : f.sections[j]? = some st := by rwa [Array.getElem?_toList] at slot
      have lt : j < l.length := by rw [agree.count]; exact (Array.getElem?_eq_some_iff.mp slot).1
      have here := List.getElem?_eq_getElem lt
      obtain ⟨s,get,_,k,_⟩ := agree.rows _ _ here
      cases slot.symm.trans get
      exact seen.noTable table _ _ lt here (k.trans (by simpa using kind))
    · rw [none_]; rfl
  | some i =>
    obtain ⟨x,here,_,⟨raw,len,rows,moved⟩,_,strings_,_⟩ := syms.some_ i table
    obtain ⟨_,z,get,kind⟩ := seen.table i table
    cases here.symm.trans get
    obtain ⟨st,slot,index,kind_,from_,size_,link_,_⟩ := agree.rows _ _ here
    have kind2 : st.kind = 2 := by rw [← kind_]; exact kind
    obtain ⟨st',only_,chosen_,_⟩ | ⟨free,_⟩ := chosen
    case inr =>
      have := List.all_eq_true.mp free st (Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot))
      simp [Relr.Elf.Objects.symbolIndependent,kind2] at this
    have mem : st ∈ f.sections.toList.filter (fun s => s.kind == 2) :=
      List.mem_filter.mpr ⟨Array.mem_toList_iff.mpr (Array.mem_of_getElem? slot),by simp [kind2]⟩
    rw [only_] at mem
    obtain rfl : st = st' := by simpa using mem
    have table_ : f.sections[f.table]? = some st := by rw [← chosen_,index]; exact slot
    obtain ⟨_,_,_,st',_,get',_,_,_,_,_,_,many,_⟩ := id tables
    cases table_.symm.trans get'
    rw [ite_eq_left kind2] at many
    have many : raw.length = f.symbols.size := by omega
    refine ⟨by rw [moved,List.length_map,many],fun k y there => ?_⟩
    rw [moved,List.getElem?_map] at there
    cases old : raw[k]? with
    | none => rw [old] at there; simp at there
    | some r =>
      rw [old] at there
      cases Option.some.inj there
      have lt := (List.getElem?_eq_some_iff.mp old).1
      have there := Array.getElem?_eq_getElem (show k < f.symbols.size by omega)
      obtain ⟨st',strings,get',_,_,gets,_,srow,_⟩ := tables.symbol there
      cases table_.symm.trans get'
      have row := rows.row k r old
      have fit := rows.fits
      obtain ⟨_,spelled,_⟩ := srow
      have below := spelled.2.1
      have label := row.label.trans (cell (by omega) (by decide))
      obtain ⟨w,got_,_,inside,which⟩ := strings_
      obtain ⟨s,gets',_,_,a,b,_⟩ := agree.rows _ _ got_
      rw [link_] at gets'
      cases gets.symm.trans gets'
      rw [a,b] at inside which
      have : (common r).st_name = r.st_name := by unfold common; split <;> rfl
      rw [this,label,from_]
      obtain ⟨whole,_⟩ | ⟨zero,_⟩ := which
      · refine ⟨?_,_,Array.getElem_mem _,text_of whole spelled⟩
        rw [whole]
        simp only [field,List.length_take,List.length_drop]
        simp only [Nat.add_zero] at *
        omega
      · omega

omit [Calls σ] in
/-- The signature has a fault only if it is no symbol. -/
theorem signature_refuses {o : Object (σ := σ)} {n i e}
    (names : ∀ (k : Nat) x, o.symbols.symbols.val[k]? = some x → x.st_name.val < o.symbols.strtab.val.length)
    (h : signature o n i = ok (.Err e)) : o.symbols.symbols.val.length ≤ i.val := by
  unfold signature at h
  dsimp only at h
  obtain ⟨past,_⟩ | ⟨_,h⟩ := tested h
  · exact past
  exfalso
  peel h with x at_
  have inside := names _ _ (at_ok at_)
  peel h with start cast
  replace h := (tested h).resolve_left fun ⟨no,_⟩ => by
    rw [← same cast] at no
    have : o.symbols.strtab.val.length ≤ (UScalar.cast .Usize x.st_name : Usize).val := no
    rw [widened] at this
    omega
  obtain ⟨_,h⟩ := h
  peel h with r _k
  repeat' first
    | cases same h
    | (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h

omit [Calls σ] in
/-- LLD's rules for a group name one of these faults. -/
theorem group_check {nm : Str} {i : Std.Usize} {a b : Std.U64} {o : Option Std.U32} {r} (h : bald_input_groups.check nm i (a,b) o = ok r) :
    (r = .Ok () ∧ o ≠ none) ∨ a.val ≠ 4 ∨ b.val % 4 ≠ 0 ∨ o = none ∨ ∃ v, o = some v ∧ 1 < v.val := by
  unfold bald_input_groups.check at h
  dsimp only at h
  obtain ⟨bad,_⟩ | ⟨_,h⟩ := tested h
  · exact .inr (.inl fun is => by simp [show a = 4#u64 from UScalar.eq_of_val_eq is] at bad)
  peel h with m rest
  obtain ⟨z,eq,left⟩ := Straight.result (UScalar.rem_spec b (y := 4#u64) (by decide))
  cases same (rest.symm.trans eq)
  have left : m.val = b.val % 4 := left
  obtain ⟨bad,_⟩ | ⟨_,h⟩ := tested h
  · refine .inr (.inr (.inl fun is => ?_))
    simp [show m = 0#u64 from UScalar.eq_of_val_eq (left.trans is)] at bad
  cases o with
  | none => exact .inr (.inr (.inr (.inl rfl)))
  | some v =>
    dsimp only at h
    split at h
    · exact .inl ⟨(same h).symm,nofun⟩
    · exact .inl ⟨(same h).symm,nofun⟩
    · rename_i zero one
      refine .inr (.inr (.inr (.inr ⟨v,rfl,?_⟩)))
      have : v.val ≠ 0 := fun is => zero (UScalar.eq_of_val_eq is)
      have : v.val ≠ 1 := fun is => one (UScalar.eq_of_val_eq is)
      omega

/-- The parser refuses a group only for its signature or its members, and in LLD mode for its shape. -/
theorem read_refuses (layouts : Layouts σ) {o : Object (σ := σ)} {n p kept e} {d : Slice Std.U8} {f : FileInfo}
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (data : o.headers.data = d) (agree : Agree o.headers.sections.val f)
    (few : o.headers.sections.val.length < 4294967296)
    {lld : Bool} (mode : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok lld)
    (many : o.symbols.symbols.val.length = f.symbols.size)
    (names : ∀ (k : Nat) x, o.symbols.symbols.val[k]? = some x → x.st_name.val < o.symbols.strtab.val.length)
    (group_ : ∀ x, o.headers.sections.val[p.section.val]? = some x → x.sh_type.val = 17 ∧ (lld = false → x.sh_size.val/4 ≠ 0))
    (words : ∀ x w, o.headers.sections.val[p.section.val]? = some x → group_words o x p kept = ok (.Ok w) → Words d x w)
    (h : read_group o n p kept = ok (.Err e)) : Refusal lld (bytes d.val) f := by
  obtain ⟨_,_,inside⟩ := header_of ok_
  have small := d.property
  unfold read_group at h
  peel h with i number_
  peel h with x at_
  have here := at_ok at_
  rw [number_ok number_] at here
  obtain ⟨kind,some_⟩ := group_ x here
  obtain ⟨g,slot,_,kind_,start,size,_,info,stride,_⟩ := agree.rows _ _ here
  have member := Array.mem_of_getElem? slot
  have room_ := (inside g (Array.mem_toList_iff.mpr member)).2
  rw [bytes_size,← kind_,← start,← size] at room_
  have room_ : x.sh_offset.val + x.sh_size.val ≤ d.val.length := by omega
  peel h with r wordy
  peel h with cf go
  obtain ⟨w,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    exfalso
    unfold group_words at wordy
    peel wordy with q div
    have q_ := quotient div
    peel wordy with c cast
    cases same cast
    cases copy : p.copy with
    | none =>
      rw [copy] at wordy
      dsimp only at wordy
      peel wordy with r rows
      cases r with
      | Ok _ => cases same wordy
      | Err _ =>
        have := aligned_err layouts.word rows
        rw [narrowed (by omega),data] at this
        omega
    | some start =>
      rw [copy] at wordy
      dsimp only at wordy
      peel wordy with a _a
      peel wordy with b _b
      cases same wordy
  have right := words x w here wordy
  peel h with b flag
  cases same (flag.symm.trans mode)
  have kind17 : g.kind = 17 := by rw [← kind_]; exact kind
  have shape (bad : g.stride ≠ 4 ∨ g.size % 4 ≠ 0 ∨ g.size = 0 ∨ 1 < number (bytes d.val) g.start 4) : Refusal true (bytes d.val) f :=
    .group rfl member kind17 bad
  obtain ⟨yes,h⟩ | ⟨no,h⟩ := tested h
  -- LLD's rules leave only groups with a first word.
  on_goal 1 =>
    subst yes
    peel h with o first
    peel h with o1 copy
    peel h with r1 checked
    peel h with cf go
    have first_ : o1 = w.val.head? := by
      cases same first
      exact (same copy).symm
    obtain ⟨rfl,there⟩ | bad := group_check checked
    on_goal 2 =>
      refine shape ?_
      rw [← stride,← size,← start]
      by_cases part : x.sh_size.val % 4 = 0
      on_goal 2 => exact .inr (.inl part)
      refine bad.imp id fun bad => .inr ((bad.resolve_left fun no => no part).elim ?_ ?_)
      · intro none_
        left
        rw [first_,List.head?_eq_none_iff] at none_
        have := right.1
        rw [none_] at this
        simp only [List.length_nil] at this
        omega
      · rintro ⟨v,is,big⟩
        right
        have := right.word (i := 0) (v := v) (by rw [← List.head?_eq_getElem?,← first_,is])
        rw [Nat.mul_zero,Nat.add_zero] at this
        rwa [← this]
    cases same go
    have filled : w.val ≠ [] := by rwa [first_,ne_eq,List.head?_eq_none_iff] at there
  on_goal 2 =>
    have filled : w.val ≠ [] := by
      intro none_
      have := right.1
      rw [none_] at this
      exact some_ (by simpa using no) this.symm
  all_goals
    have some_ : x.sh_size.val/4 ≠ 0 := by
      rw [← right.1]
      exact fun none_ => filled (List.length_eq_zero_iff.mp none_)
    peel h with o2 cut
    cases o2 with
    | none =>
      exfalso
      have : w.val = [] := by
        unfold core.slice.Slice.split_first at cut
        split at cut
        · assumption
        · cases same cut
      exact filled this
    | some q =>
      obtain ⟨flags,members⟩ := q
      have parts := split_ok cut
      dsimp only at h
      peel h with b1 gone
      obtain ⟨yes,_⟩ | ⟨_,h⟩ := tested h
      · subst yes
        obtain ⟨j,v,get,bad⟩ := missing_yes (by
          have := (List.getElem?_eq_some_iff.mp here).1
          simp; omega) (by simpa using few) gone
        have get' : w.val[j+1]? = some v := by rw [parts]; simpa using get
        have lt := (List.getElem?_eq_some_iff.mp get').1
        have value := right.word get'
        rw [right.1] at lt
        rw [start,show g.start + 4*(j+1) = g.start+4+4*j by omega] at value
        refine .malformed (.member (j := j) member (by rw [← kind_]; exact kind) (by rw [← size]; omega) ?_)
        rw [← value]
        refine bad.imp id fun h => ?_
        rw [← agree.count]
        exact h
      · peel h with k cast
        peel h with r sign
        peel h with cf go
        obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
        · repeat (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
          cases same h
        · have := signature_refuses names sign
          rw [← same cast,widened,info,many] at this
          exact .malformed (.signature member kind17 (by rw [← size]; omega) this)

/-- `group` and `group_row` return the error of `read_group`. -/
theorem group_failed {o : Object (σ := σ)} {n p kept e} (h : group (σ := σ) o n p kept = ok (.Err e)) : ∃ e, read_group o n p kept = ok (.Err e) := by
  unfold group at h
  peel h with r run
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases same h
  · exact ⟨_,run⟩

theorem row_failed {o : Object (σ := σ)} {n p kept e} (h : group_row (σ := σ) o n p kept = ok (.Err e)) : ∃ e, read_group o n p kept = ok (.Err e) := by
  unfold group_row at h
  peel h with r run
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases same h
  · exact ⟨_,run⟩

/-- Reading the groups returns an error only for a malformed object. -/
theorem comdats_refuse (layouts : Layouts σ) {o : Object (σ := σ)} {d : Slice Std.U8} {f : FileInfo} {scan : SectionScan}
    {ids : Slice SectionId} {record e}
    (ok_ : readInfoAs 8 1 (bytes d.val) = .ok f) (data : o.headers.data = d) (agree : Agree o.headers.sections.val f)
    (seen : Seen o.headers.sections.val o.headers.sections.val.length scan) (syms : SymbolsOf d o.headers.sections.val scan o.symbols)
    (few : o.headers.sections.val.length < 4294967296)
    {lld : Bool} (mode : bald_input_storage.LinkStorage.lld_input_validation (σ := σ) o.storage = ok lld)
    (walked : ids.val = scan.groups.val) (roomy : d.val.length * d.val.length ≤ Std.Usize.max)
    (bound : o.headers.sections.val.length ≤ d.val.length)
    (h : comdat_tables o ids record = ok (.Err e)) : Refusal lld (bytes d.val) f := by
  obtain ⟨_,_,inside⟩ := header_of ok_
  obtain ⟨many,names⟩ := names_inside ok_ agree seen syms
  have listed_ := seen.groups (by omega)
  have fits : ∀ x ∈ o.headers.sections.val, x.sh_type.val = 17 → x.sh_size.val ≤ o.headers.data.val.length := by
    intro x mem kind
    obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨s,there,_,k,a,b,_⟩ := agree.rows _ _ get
    have := (inside s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? there))).2
    rw [bytes_size,← k,← a,← b] at this
    rw [data]
    omega
  have groups : ∀ id ∈ ids.val, ∀ x, o.headers.sections.val[id.val]? = some x → x.sh_type.val = 17 := by
    intro id mem x get
    have : id.val ∈ scan.groups.val.map (·.val) := List.mem_map_of_mem (walked ▸ mem)
    rw [listed_] at this
    have := (List.mem_filter.mp this).2
    rw [get] at this
    simpa using this
  have length_ : ids.val.length ≤ d.val.length := by
    rw [walked,← List.length_map (·.val),listed_]
    exact ((List.length_filter_le _ _).trans (by simp)).trans bound
  unfold comdat_tables at h
  peel h with b none_
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · peel h with s _e
    peel h with s1 _e1
    peel h with s2 _e2
    cases same h
  peel h with lld' flag
  cases same (flag.symm.trans mode)
  peel h with r listed
  obtain ⟨ps,words⟩ := r
  have placed := places_ok fits groups (by rw [data]; exact (Nat.mul_le_mul_right _ length_).trans roomy) listed
  peel h with kept copied
  have plain : (alloc.vec.Vec.deref ps).val = ps.val := by simp [alloc.vec.Vec.deref]
  -- Whatever place fails, its group is at fault.
  have fault {i : Std.Usize} {p : Place} {e} (at_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Place) ps i = ok p)
      (h : read_group o i p kept = ok (.Err e)) : Refusal lld (bytes d.val) f := by
    have mem : p ∈ ps.val := by
      simp only [alloc.vec.Vec.index] at at_
      have := List.mem_of_getElem? (at_ok at_)
      rwa [alloc.vec.Vec.val]
    have chosen : p.section ∈ wanted o.headers.sections.val lld ids.val := by
      rw [← placed.sections]; exact List.mem_map_of_mem mem
    obtain ⟨from_,some_⟩ := List.mem_filter.mp chosen
    refine read_refuses layouts ok_ data agree few mode many (fun k x here => (names k x here).1) (fun x here => ⟨groups _ from_ x here,?_⟩) (fun x w here read => ?_) h
    · intro gnu; simpa [wordsIn,here,gnu] using some_
    · have := words_of (ps := alloc.vec.Vec.deref ps) layouts fits groups (by rw [plain]; exact placed) copied (by rw [plain]; exact mem) here read
      rwa [data] at this
  peel h with r run
  peel h with cf go
  obtain ⟨gs,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · peel h with r run'
      peel h with cf go
      obtain ⟨rows,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
      · peel h with r _r
        cases same h
      · obtain ⟨i,_,call⟩ := unfilled (fun i r g call => by
          simp only [comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError.call_mut] at call
          peel call with p at_
          peel call with r run
          cases same call
          rfl) run'
        simp only [comdat_tables.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeResultGsymMetaError.call_mut] at call
        peel call with p at_
        peel call with r run
        obtain ⟨rfl,_⟩ := Prod.mk.inj (same call)
        obtain ⟨_,run⟩ := row_failed run
        exact fault at_ run
    · peel h with r _r
      peel h with r _r
      cases same h
  · obtain ⟨i,_,call⟩ := unfilled (fun i r g call => by
      simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
      peel call with p at_
      peel call with r run
      cases same call
      rfl) run
    simp only [comdat_tables.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultComdatGroupError.call_mut] at call
    peel call with p at_
    peel call with r run
    obtain ⟨rfl,_⟩ := Prod.mk.inj (same call)
    obtain ⟨_,run⟩ := group_failed run
    exact fault at_ run

#print axioms group_check
end bald_input_parse
