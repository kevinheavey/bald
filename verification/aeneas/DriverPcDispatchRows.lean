import DriverPcHosts

/-! The ordinary Place arm at bin_impl's sink, projected to the two mutable
objects used by the translated lookup, store and write_row. Each invocation
sees the previous invocation's placement slice. No row emits an output ID
or offset. The classifier contract is local to one file and section. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_placement (Placement)
open StoreInput (Item)
open LinkReference.Equivalence.DriverPositiveExample
open DriverPcHosts
namespace DriverPcDispatch
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

abbrev Emit := Nat → Nat → Option Item

/-- Projection after one successful classification. A skipped input makes
no call to the sink. A Place carries the ordinary assignment inputs. -/
def AtRow : Emit
  | 0, 1 => some (text 8#u64)
  | 0, 3 => some data
  | 0, 4 => some bss
  | 1, 1 => some (text 1#u64)
  | 1, 2 => some data
  | 1, 3 => some bss
  | _, _ => none

def Classifies (emit : Emit) : Prop :=
  (∀ j, j < 8 → emit 0 j = AtRow 0 j) ∧ (∀ j, j < 6 → emit 1 j = AtRow 1 j)

theorem classifies : Classifies AtRow := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

def Row (x : Option Item) (j : Nat) (out : OutSecs) (table : Slice Placement)
    (next : OutSecs) (after : Slice Placement) : Prop :=
  match x with
  | none => next = out ∧ after = table
  | some z => ∃ n : Std.Usize, ∃ i o, n.val = j ∧ Call out table n z i o next after

inductive Rows (row : Nat → Option Item) :
    List Nat → OutSecs → Slice Placement → OutSecs → Slice Placement → Prop
  | nil (out table) : Rows row [] out table out table
  | cons {j js out table mid temp last final} :
      Row (row j) j out table mid temp → Rows row js mid temp last final →
      Rows row (j :: js) out table last final

def Dispatch (emit : Emit) (a b : List Nat) (last : OutSecs) (tables : List (Slice Placement)) : Prop :=
  ∃ mid u v, Rows (emit 0) a initial (blank 8#usize) mid u ∧
    Rows (emit 1) b mid (blank 6#usize) last v ∧ tables = [u,v]

theorem Row.unique {x j out table a u b v}
    (h : Row x j out table a u) (k : Row x j out table b v) : a = b ∧ u = v := by
  cases x with
  | none => exact ⟨h.1.trans k.1.symm,h.2.trans k.2.symm⟩
  | some z =>
    obtain ⟨n,_,_,eq,c⟩ := h
    obtain ⟨n',_,_,eq',d⟩ := k
    have e : n = n' := UScalar.eq_of_val_eq (eq.trans eq'.symm)
    subst n'
    obtain ⟨p,q,_,_⟩ := c.unique d (file := 0) rfl
    exact ⟨p,q⟩

theorem Rows.unique {row js out table a u b v}
    (h : Rows row js out table a u) (k : Rows row js out table b v) : a = b ∧ u = v := by
  induction h generalizing b v with
  | nil => cases k; exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    cases k with
    | cons k tail =>
      obtain ⟨rfl,rfl⟩ := h.unique k
      exact ih tail

theorem Dispatch.unique {emit a b out rows out' rows'}
    (h : Dispatch emit a b out rows) (k : Dispatch emit a b out' rows') :
    out = out' ∧ rows = rows' := by
  obtain ⟨_,_,_,p,q,rfl⟩ := h
  obtain ⟨_,_,_,p',q',rfl⟩ := k
  obtain ⟨rfl,rfl⟩ := p.unique p'
  obtain ⟨rfl,rfl⟩ := q.unique q'
  exact ⟨rfl,rfl⟩

/-- Filtering a sequence of section numbers by the individual calls.
Retain the original ELF index across gaps. -/
def emitted (row : Nat → Option Item) (js : List Nat) :=
  js.filterMap fun j => (row j).map fun x => (j,x)

def requests (es : List SerialRows.Step) :=
  es.filterMap fun e => e.2.map fun z => (e.1.val,z.1)

/-- The per-row traversal carries exactly the successful assignment calls
in order. No bound on the supplied list of indices is needed. -/
theorem rows_iff {row js out table last final} :
    Rows row js out table last final ↔
      ∃ es, Walk out table es last final ∧ emitted row js = requests es := by
  induction js generalizing out table with
  | nil =>
    constructor
    · intro h; cases h; exact ⟨[],.nil ..,rfl⟩
    · rintro ⟨_,h,e⟩
      cases h with
      | nil => exact .nil ..
      | cons => simp [requests,emitted] at e
  | cons j js ih =>
    constructor
    · intro h
      cases h with
      | cons step tail =>
        obtain ⟨es,w,e⟩ := ih.mp tail
        cases hit : row j with
        | none =>
          rw [hit] at step
          obtain ⟨rfl,rfl⟩ := step
          exact ⟨es,w,by simpa [emitted,hit] using e⟩
        | some x =>
          rw [hit] at step
          obtain ⟨n,i,o,eq,c⟩ := step
          refine ⟨(n,some (x,i,o)) :: es,.cons c w,?_⟩
          simp only [emitted,requests,List.filterMap_cons,hit,Option.map_some,eq]
          exact congrArg _ e
    · rintro ⟨es,w,e⟩
      cases hit : row j with
      | none =>
        refine .cons (mid := out) (temp := table) (by rw [hit]; exact ⟨rfl,rfl⟩) ?_
        exact ih.mpr ⟨es,w,by simpa [emitted,hit] using e⟩
      | some x =>
        cases w with
        | nil => simp [emitted,requests,hit] at e
        | @cons _ _ n y i o _ _ es _ _ c tail =>
          simp only [emitted,requests,List.filterMap_cons,hit,Option.map_some,
            List.cons.injEq,Prod.mk.injEq] at e
          obtain ⟨⟨eq,rfl⟩,rest⟩ := e
          exact .cons (by rw [hit]; exact ⟨n,i,o,eq.symm,c⟩) (ih.mpr ⟨es,tail,rest⟩)

theorem Classifies.calls {emit} (h : Classifies emit) :
    emitted (emit 0) (List.range 8) = requests left ∧
    emitted (emit 1) (List.range 6) = requests right := by
  have eq (file count : Nat) (a : ∀ j, j < count → emit file j = AtRow file j) :
      emitted (emit file) (List.range count) = emitted (AtRow file) (List.range count) := by
    apply List.filterMap_congr
    intro j m
    rw [a j (List.mem_range.mp m)]
  rw [eq 0 8 h.1,eq 1 6 h.2]
  exact ⟨rfl,rfl⟩

theorem execute {emit : Emit} (h : Classifies emit) :
    ∃ out rows, Dispatch emit (List.range 8) (List.range 6) out rows ∧ Run PC.program out rows := by
  obtain ⟨mid,u,st,a⟩ := fileA (blank 8#usize) (by simp [blank])
  obtain ⟨last,v,_,b⟩ := fileB st (blank 6#usize) (by simp [blank])
  exact ⟨last,[u,v],⟨mid,u,v,rows_iff.mpr ⟨left,a,h.calls.1⟩,rows_iff.mpr ⟨right,b,h.calls.2⟩,rfl⟩,
    left,right,mid,u,v,by kernel_rfl,by kernel_rfl,feed,a,b,rfl⟩

theorem Dispatch.run {emit out rows} (h : Classifies emit)
    (d : Dispatch emit (List.range 8) (List.range 6) out rows) : Run PC.program out rows := by
  obtain ⟨_,_,e,r⟩ := execute h
  obtain ⟨rfl,rfl⟩ := d.unique e
  exact r

theorem dispatch {emit : Emit} (h : Classifies emit) (seed : BaldStage.Addresses) :
    ∃ out rows, Dispatch emit (List.range 8) (List.range 6) out rows ∧
      Run PC.program out rows ∧ Tables out rows ∧ Covered seed out := by
  obtain ⟨out,rows,d,r⟩ := execute h
  exact ⟨out,rows,d,r,r.exact.2,r.pc_coverage seed⟩

/-- A successful call writes only its own section index. This argument
allows repeated or reordered indices and requires no bounds hypothesis. -/
theorem Rows.preserved {row js out table last final} (r : Rows row js out table last final) :
    final.val.length = table.val.length ∧ ∀ k, row k = none → final.val[k]? = table.val[k]? := by
  induction r with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | @cons j js out table mid temp last final step _ ih =>
    cases hit : row j with
    | none =>
      rw [hit] at step
      obtain ⟨rfl,rfl⟩ := step
      exact ih
    | some x =>
      rw [hit] at step
      obtain ⟨n,i,o,eq,c⟩ := step
      obtain ⟨_,_,_,_,_,_,_,_,wrote,_⟩ := c.actual
      obtain ⟨_,p,w,set,_⟩ := SerialRows.write_exact table n i o (SerialRows.write_low wrote)
      obtain rfl := DefaultStage.inj (wrote.symm.trans w)
      refine ⟨ih.1.trans (by simp [set]),fun k skip => ?_⟩
      have ne : n.val ≠ k := by
        intro same
        rw [← eq,same,skip] at hit
        cases hit
      rw [ih.2 k skip,set,List.getElem?_set_ne ne]

def Preserved (emit : Emit) (rows : List (Slice Placement)) : Prop :=
  ∃ u v, rows = [u,v] ∧ u.val.length = 8 ∧ v.val.length = 6 ∧
    (∀ j, emit 0 j = none → u.val[j]? = (blank 8#usize).val[j]?) ∧
    (∀ j, emit 1 j = none → v.val[j]? = (blank 6#usize).val[j]?)

theorem Dispatch.preserved {emit a b out rows} (d : Dispatch emit a b out rows) :
    Preserved emit rows := by
  obtain ⟨_,u,v,h,k,rfl⟩ := d
  obtain ⟨su,hu⟩ := h.preserved
  obtain ⟨sv,hv⟩ := k.preserved
  exact ⟨u,v,rfl,by simpa [blank] using su,by simpa [blank] using sv,hu,hv⟩

/-- The relocation gap at a.o section 2 cannot be reused as the section
number of .data. Both empty .bss rows also have to reach the sink. -/
theorem classifier_reject {emit} (h : Classifies emit) :
    emit 0 2 ≠ some data ∧ emit 0 4 ≠ none ∧ emit 1 3 ≠ none := by
  rw [h.1 2 (by decide),h.1 4 (by decide),h.2 3 (by decide)]
  exact ⟨nofun,nofun,nofun⟩

#print axioms Dispatch.preserved
#print axioms classifier_reject
#print axioms classifies
#print axioms rows_iff
#print axioms Classifies.calls
#print axioms Dispatch.unique
#print axioms Dispatch.run
#print axioms dispatch
end DriverPcDispatch
