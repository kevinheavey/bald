import ImageStage

/-! Recover the rooms of the special headers from the tables in the layout claim.
The two sources of indices (table seats and the driver's output section IDs)
meet through unique loaded names. Only the four names in use need be unique. -/
namespace HeaderFits125
open SystemLink.Stages

inductive Role where
  | dynamic | interpreter | properties | frameIndex
  deriving DecidableEq

def Role.table : Role → Table
  | .dynamic => .dynamic
  | .interpreter => .interpreter
  | .properties => .properties
  | .frameIndex => .frameIndex

def Role.title : Role → String
  | .dynamic => ".dynamic"
  | .interpreter => ".interp"
  | .properties => ".note.gnu.property"
  | .frameIndex => ".eh_frame_hdr"

def Role.kind : Role → Nat
  | .dynamic => 2
  | .interpreter => 3
  | .properties => 0x6474e553
  | .frameIndex => 0x6474e550

def Role.bytes (r : Role) := r.title.toUTF8.data.toList.map (·.toNat)

structure Row where
  label : List Nat
  flags : Nat
  ty : Nat
  size : Nat
  align : Nat
  deriving DecidableEq

def titled (r : Role) (s : Row) : Bool := s.flags.testBit 1 && s.label == r.bytes

def sites (ss : List Row) (r : Role) :=
  (List.range ss.length).filter fun j => ss[j]?.any (titled r)

abbrev Seat := Extra × Nat × Nat

/-- Check the contents and position of a table independently of the writer's ID. -/
def seated (ss : List Row) (order : List Nat) (r : Role) (p : Seat) : Bool :=
  p.2.2 == 0 && order.contains p.2.1 && ss[p.2.1]?.any fun s =>
    titled r s && 0 < s.size && s.size == p.1.size && s.align == p.1.align &&
    (r != .properties || (s.ty == 7 && s.align == 8))

def check (ss : List Row) (order : List Nat) (ps : List Seat) (r : Role) (enabled : Bool) : Bool :=
  let xs := ps.filter (·.1.table == r.table)
  (xs.length == enabled.toNat) && xs.all (seated ss order r) &&
    (!enabled || (sites ss r).length == 1)

def entries (ps : List Seat) := ps.filterMap fun (e,k,_) => e.table.header.map (·,k)

private theorem key (t : Table) (r : Role) (k : Nat) : (t.header.map (·,k)).filter (·.1 == r.kind) =
        if t == r.table then some (r.kind,k) else none := by
  have classify : (t.header == some r.kind) = (t == r.table) := by
    cases r <;> cases t <;> decide
  rw [← classify]
  cases t.header with
  | none => rfl
  | some n =>
    by_cases eq : n = r.kind
    · simp [eq]
    · simp [eq,Option.filter]

theorem by_table (r : Role) (ps : List Seat) :
    ((entries ps).filter (·.1 == r.kind)).map (·.2) =
    (ps.filter (·.1.table == r.table)).map (·.2.1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨⟨t,n,a⟩,k,d⟩ := p
    unfold entries at *
    rw [List.filter_filterMap] at ih ⊢
    simp only [List.filterMap_cons,List.filter_cons,key] at ih ⊢
    by_cases h : (t == r.table) = true
    · rw [ite_eq_left h,ite_eq_left h]
      exact congrArg (k :: ·) ih
    · rw [ite_eq_right h,ite_eq_right h]
      exact ih

variable {ss : List Row} {order : List Nat} {ps : List Seat} {r : Role}

theorem site {j : Nat} {s : Row} (at_ : ss[j]? = some s) (h : titled r s) : j ∈ sites ss r := by
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp at_).1,by simp [at_,h]⟩

theorem active (h : check ss order ps r true) :
    ∃ p s, ps.filter (·.1.table == r.table) = [p] ∧ p.2.1 ∈ order ∧ ss[p.2.1]? = some s ∧
      titled r s ∧ 0 < s.size ∧ (r = .properties → s.ty = 7 ∧ s.align = 8) ∧
      ∀ j t, ss[j]? = some t → titled r t → j = p.2.1 := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.toNat_true,Bool.not_true,Bool.false_or] at h
  obtain ⟨⟨one,all⟩,unique⟩ := h
  obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp one
  rw [hp] at all
  cases at_ : ss[p.2.1]? with
  | none => simp [seated,at_] at all
  | some s =>
    simp [seated,at_] at all
    obtain ⟨⟨_,mem⟩,⟨⟨⟨title,pos⟩,_⟩,_⟩,shape⟩ := all
    refine ⟨p,s,hp,mem,at_,title,pos,fun eq => ?_,fun j t f name => ?_⟩
    · subst r
      simpa using shape
    · obtain ⟨k,hk⟩ := List.length_eq_one_iff.mp unique
      have a := site at_ title
      have b := site f name
      rw [hk,List.mem_singleton] at a b
      exact b.trans a.symm

/-- A driver's selection is checked at its own index, without consulting the seats. -/
def selects (ss : List Row) (r : Role) (id : Option Nat) : Bool :=
  id.all fun j => ss[j]?.any (titled r)

theorem agree {id : Option Nat} (h : check ss order ps r id.isSome) (sel : selects ss r id) :
    ((entries ps).filter (·.1 == r.kind)).map (·.2) = id.toList := by
  rw [by_table]
  cases id with
  | none =>
    have empty : (ps.filter (·.1.table == r.table)).length = 0 := by
      simp only [check,Bool.and_eq_true,beq_iff_eq] at h
      exact h.1.1
    rw [List.length_eq_zero_iff.mp empty]; rfl
  | some j =>
    obtain ⟨p,_,hp,_,_,_,_,_,unique⟩ := active h
    have a : ss[j]?.any (titled r) := sel
    cases e : ss[j]? with
    | none => simp [e] at a
    | some s =>
      rw [hp,unique j s e (by simpa [e] using a)]
      rfl

theorem selected {j : Nat} (h : selects ss r (some j)) :
    ∃ s, ss[j]? = some s ∧ titled r s := by
  change ss[j]?.any _ = true at h
  cases e : ss[j]? with
  | none => simp [e] at h
  | some s => exact ⟨s,rfl,by simpa [e] using h⟩

/-- Presence is decided before the writer scans for properties. -/
structure Requests where
  dynamic : Option Nat
  interpreter : Option Nat
  properties : Bool
  frameIndex : Option Nat

def Requests.enabled (q : Requests) : Role → Bool
  | .dynamic => q.dynamic.isSome
  | .interpreter => q.interpreter.isSome
  | .properties => q.properties
  | .frameIndex => q.frameIndex.isSome

def Requests.valid (q : Requests) (ss : List Row) (order : List Nat)
    (es : List Extra) (seats : List (Nat × Nat)) : Bool :=
  es.length == seats.length &&
    [Role.dynamic,.interpreter,.properties,.frameIndex].all fun t =>
      check ss order (es.zip seats) t (q.enabled t)

theorem Requests.checked {q : Requests} {es : List Extra} {seats : List (Nat × Nat)}
    (h : q.valid ss order es seats) (t : Role) : check ss order (es.zip seats) t (q.enabled t) := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  exact h.2 t (by cases t <;> simp)

theorem covers {kind : Nat} (h : kind ∈ LayoutImage.leading) : ∃ r : Role, kind = r.kind := by
  simp [LayoutImage.leading] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨.dynamic,rfl⟩
  · exact ⟨.interpreter,rfl⟩
  · exact ⟨.properties,rfl⟩
  · exact ⟨.frameIndex,rfl⟩

#print axioms by_table
#print axioms active
#print axioms agree
end HeaderFits125
