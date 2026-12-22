import LinkHistoryLookup

/-! Runtime.choose recovers the physical row *after* symbol search.
It rejects ambiguous matches. Erasing addresses may not conflate
otherwise distinct definitions of the very same symbol. -/
namespace LinkHistoryLookup
open Relr.Dynamic
open Relr.Dynamic.Runtime (Entry choose)

structure Shape where
  sym : Symbol
  info : Nat
  size : Nat
  deriving DecidableEq

def shape (e : Entry) : Shape := ⟨erase e.sym,e.raw.info,e.size⟩

def Separated (es : List Entry) :=
  ∀ a ∈ es, ∀ b ∈ es, erase a.sym = erase b.sym → a.sym = b.sym

instance (es) : Decidable (Separated es) := by unfold Separated; infer_instance

structure Compatible (xs ys : List Entry) : Prop where
  order : Same (xs.map Entry.sym) (ys.map Entry.sym)
  entries : (xs.map shape).Perm (ys.map shape)

def agree (xs ys : List Entry) :=
  test (xs.map Entry.sym) (ys.map Entry.sym) && decide ((xs.map shape).Perm (ys.map shape))

theorem agree_iff {xs ys : List Entry} : agree xs ys = true ↔ Compatible xs ys := by
  rw [agree,Bool.and_eq_true,complete,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.order,h.entries⟩⟩

variable {xs ys us vs : List Entry}

theorem Compatible.append (left : Compatible xs ys) (right : Compatible us vs) :
    Compatible (xs ++ us) (ys ++ vs) := by
  constructor <;> simp only [List.map_append]
  · exact left.order.append right.order
  · exact left.entries.append right.entries

theorem Compatible.refl (xs : List Entry) : Compatible xs xs := ⟨fun _ => rfl,.refl _⟩

theorem Compatible.context (h : Compatible xs ys) (pre post : List Entry) :
    Compatible (pre ++ xs ++ post) (pre ++ ys ++ post) :=
  ((Compatible.refl pre).append h).append (.refl _)

theorem Compatible.trans (h : Compatible xs ys) (g : Compatible ys us) : Compatible xs us :=
  ⟨fun n => (h.order n).trans (g.order n),h.entries.trans g.entries⟩

private theorem present {dw : Bool} {rows : List Symbol} {r w : Symbol}
    (h : search dw rows r = some w) : w ∈ rows :=
  (selected_visible_with dw rows r w ((selected_iff ..).mp h)).1

private def one : List Shape → Except String (Option Shape)
  | [x] => .ok (some x)
  | _ => .error "ambiguous symbol type or size"

private theorem singleton {a b : List Shape} (h : a.Perm b) : one a = one b := by
  by_cases single : ∃ x, a = [x]
  · obtain ⟨x,rfl⟩ := single
    rw [List.perm_singleton.mp h.symm]
  · have many : ¬∃ x, b = [x] := by
      rintro ⟨x,rfl⟩
      exact single ⟨x,List.perm_singleton.mp h⟩
    unfold one
    split
    · exact False.elim (single ⟨_,rfl⟩)
    · split
      · exact False.elim (many ⟨_,rfl⟩)
      · rfl

def decision (dw : Bool) (es : List Entry) (r : Symbol) :=
  (choose dw es r).map (Option.map shape)

private theorem result (sep : Separated xs) (dw : Bool) (r : Symbol) :
    decision dw xs r =
      match (search dw (xs.map Entry.sym) r).map erase with
      | none => .ok none
      | some w => one ((xs.map shape).filter (·.sym == w)) := by
  unfold decision choose
  cases h : search dw (xs.map Entry.sym) r with
  | none => rfl
  | some w =>
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp (present h)
    have eq : (xs.map shape).filter (·.sym == erase b.sym) =
        (xs.filter (·.sym == b.sym)).map shape := by
      rw [List.filter_map]
      apply congrArg (List.map shape)
      apply List.filter_congr
      intro a ma
      apply Bool.eq_iff_iff.mpr
      simp only [Function.comp_apply,beq_iff_eq]
      exact ⟨sep a ma b mb,congrArg erase⟩
    simp only [Option.map_some,eq]
    cases xs.filter (·.sym == b.sym) with
    | nil => rfl
    | cons _ tail => cases tail <;> rfl

/-- An arbitrary future consumer gets the same error, unresolved result,
or provider with the same symbol attributes, type and size. -/
theorem Compatible.choose (h : Compatible xs ys) (left : Separated xs)
    (right : Separated ys) (dw : Bool) {r t : Symbol} (ref : erase r = erase t) :
    decision dw xs r = decision dw ys t := by
  rw [result left,result right,h.order.search dw ref]
  cases (search dw (ys.map Entry.sym) t).map erase with
  | none => rfl
  | some w => exact singleton (h.entries.filter _)

end LinkHistoryLookup
