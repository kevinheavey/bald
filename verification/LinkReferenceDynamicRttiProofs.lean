import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamicLibc

/-! Descriptor selection, finite inheritance graphs. -/
namespace LinkReference.Dynamic
namespace Rtti
open Relr.Elf LinkObjects

variable {ds keep : List Node} {d e : Node}

/-- A selected descriptor is the first definition of its exact name.
Its mangled name section comes from that same definition. -/
theorem first (h : d ∈ retained ds) :
    ∃ pre post, ds = pre ++ d :: post ∧ ∀ x ∈ pre, x.name ≠ d.name := by
  have row := beq_iff_eq.mp (List.mem_filter.mp h).2
  unfold find at row
  simpa using List.find?_eq_some_iff_append.mp row

theorem unique (h : d ∈ retained ds) (h' : e ∈ retained ds) (same : d.name = e.name) :
    d = e := by
  have x := beq_iff_eq.mp (List.mem_filter.mp h).2
  have y := beq_iff_eq.mp (List.mem_filter.mp h').2
  rw [same] at x
  exact Option.some.inj (x.symm.trans y)

/-- Every base contributes a whole subtree, in the original declaration
order. Only the set of reachable names is deduplicated. Two paths
to a shared ancestor still have both of their derivations. -/
def Tree (ds : List Node) : Nat → Name → List Name → Prop
  | 0, _, _ => False
  | n+1, name, ns =>
    ns.Nodup ∧ ∃ (d : Node) (children : List (List Name)), find ds name = some d ∧ ns = name :: children.flatten.eraseDups ∧
      children.length = d.parents.length ∧
      ∀ (i : Nat) (a : Base), d.parents[i]? = some a → ∃ rest, children[i]? = some rest ∧ Tree ds n a.name rest

private theorem branches {f : Base → Option (List Name)} {xs : List Base} {ys : List (List Name)}
    (ok : xs.mapM f = some ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) a, xs[i]? = some a → ∃ ns, ys[i]? = some ns ∧ f a = some ns := by
  induction xs generalizing ys with
  | nil => simp at ok; simp [← ok]
  | cons a xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨b,ab,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨bs,rest,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨len,rows⟩ := ih rest
    refine ⟨by simp [len],?_⟩
    rintro (_ | i) t h
    · simp at h
      subst t
      exact ⟨b,rfl,ab⟩
    · exact rows i t h

theorem finite {n name ns} (ok : ancestry ds n name = some ns) : Tree ds n name ns := by
  induction n generalizing name ns with
  | zero => simp [ancestry] at ok
  | succ n ih =>
    rw [ancestry] at ok
    obtain ⟨v,hv,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨children,hc,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,guarded,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨len,rows⟩ := branches hc
    rw [Tree]
    refine ⟨?_,v,children,hv,rfl,len,?_⟩
    · unfold guard at guarded
      split at guarded <;> simp_all only [reduceCtorEq]
    · intro i a ha
      obtain ⟨rest,row,child⟩ := rows i a ha
      exact ⟨rest,row,ih child⟩

/-- All accepted copies agree on the ordered bases and their offsets.
The full tree is bounded by the number of retained types. -/
theorem accepted (ok : validate ds = .ok keep) :
    keep = retained ds ∧
    (∀ x ∈ ds, ∃ y ∈ keep, y.name = x.name ∧ y.parents = x.parents) ∧
    (∀ x ∈ ds, ∃ ns, Tree keep keep.length x.name ns ∧
      (if shape x.parents < 2 then x.flags = 0 else
        hierarchy keep ns = x.flags ∨
          x.flags = 3 ∧ hierarchy keep ns = 2 ∧ conservative keep ns = true)) := by
  unfold validate at ok
  obtain ⟨_,check,ok⟩ := bind_read ok
  obtain ⟨_,ends,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  cases ok
  refine ⟨rfl,?_,?_⟩
  · intro x mem
    have valid := checked check
    simp only [Bool.and_eq_true] at valid
    have h := List.all_eq_true.mp valid.2 _ mem
    cases he : find ds x.name with
    | none => simp [he] at h
    | some y =>
      have found : y.name = x.name := by simpa using List.find?_some he
      exact ⟨y,List.mem_filter.mpr ⟨List.mem_of_find?_eq_some he,by rw [found,he]; simp⟩,
        found,by simpa [he] using h⟩
  · intro x mem
    have h := List.all_eq_true.mp (checked ends) x mem
    cases he : ancestry (retained ds) (retained ds).length x.name with
    | none => simp [verified,he] at h
    | some ns =>
      refine ⟨ns,finite he,?_⟩
      by_cases compact : shape x.parents < 2 <;>
        simpa [verified,compatible,he,compact,and_assoc] using h

/-- Every fixed route in the retained graph leads to its full sum
of offsets. Multiple routes must retain distinct subobject identities
unless they crossed a virtual edge. -/
theorem fixedLayout (ok : validate ds = .ok keep) (mem : d ∈ keep) :
    ∃ l, Fixed keep ⟨d.name,[]⟩ l := by
  unfold validate at ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨_,good,ok⟩ := bind_read ok
  cases ok
  have row := List.all_eq_true.mp (checked good) _ mem
  unfold separate at row
  cases h : fixedRows (retained ds) (retained ds).length ⟨d.name,[]⟩ 0 with
  | none => simp [h] at row
  | some l => exact ⟨l,by simpa [h] using row⟩

def distance (xs : List Base) := (xs.map Base.offset).sum

theorem Fixed.route {root l id target path pos} (h : Fixed ds root l)
    (start : (id,pos) ∈ l) (p : Route ds id path target)
    (fixed : ∀ a ∈ path, a.isVirtual = false) :
    (target,pos+distance path) ∈ l := by
  induction p generalizing pos with
  | here => simpa [distance] using start
  | @step id d a rest target source edge tail ih =>
    obtain ⟨e,found,rows⟩ := (h.2 _ start).2
    have eq := source.symm.trans found
    cases eq
    have next := rows a edge (fixed a (by simp))
    have mem := ih next (fun x hx => fixed x (List.mem_cons_of_mem _ hx))
    simpa [distance,Nat.add_assoc] using mem

theorem distinct (ok : validate ds = .ok keep) (mem : d ∈ keep)
    {left right x y} (a : Route keep ⟨d.name,[]⟩ left x) (b : Route keep ⟨d.name,[]⟩ right y)
    (fa : ∀ e ∈ left, e.isVirtual = false) (fb : ∀ e ∈ right, e.isVirtual = false)
    (same : x.name = y.name) (diff : x ≠ y) : distance left ≠ distance right := by
  obtain ⟨_,h⟩ := fixedLayout ok mem
  have u := h.route h.1 a fa
  have v := h.route h.1 b fb
  exact fun eq => diff ((h.2 _ u).1 _ v same (congrArg (0+·) eq))

/-- The low bit records distinct subobjects of one type. The high
bit records a diamond, including one induced by a repeated owner
of a virtual edge. Clang's conservative extra low bit is treated at
the compatibility check above. -/
theorem diamond (ds : List Node) (ns : List Name) :
    let (objects,shared) := names ds ns
    let flags := hierarchy ds ns
    flags < 4 ∧ (flags % 2 = 0 ↔ objects.Nodup) ∧
      (flags / 2 = 1 ↔ ¬shared.Nodup ∨ inherited ds objects = true) := by
  simp only [hierarchy]
  generalize names ds ns = pair
  obtain ⟨objects,shared⟩ := pair
  cases inherited ds objects <;> by_cases a : objects.Nodup <;>
    by_cases b : shared.Nodup <;> simp [a,b]

end Rtti

end LinkReference.Dynamic
