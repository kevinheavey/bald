import LinkHints
import LinkReferenceRefinement

/-! Address-bearing fields give independent evidence for unlabeled
sections. A sequence of such edges suffices if a label locates its
first source. Skip SIZE, literal and ambiguous narrow absolute fields. -/
namespace LinkReference
open LinkResolve LinkPlan LinkLayout LinkObjects Hints Relr.Elf
set_option maxRecDepth 4096

variable {j : Job} {b : ByteArray} {l : Layout} {a : Site} {k : Nat} {d : Defn}

theorem recovered (ok : Implements j l b) (scope : Supported j)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (ordinary : a.kind.isSize = false)
    (single : a.kind.form.mixed = false) :
    recover b (segments b) a (atId l a.owner).address d.value = some (atId l d.sectionId).address := by
  let f := place l (oracle j.source.input) a
  have field := ok.2.field live
  have fits := (of_decide_eq_true ((Bool.and_eq_true _ _).mp (ok.2.valid.1.1 _ field)).1).2.2.1
  have range := (loaded ok scope live).1
  have order := (live_binding ok.2 live named).1
  rw [lookup_oracle] at win
  have targetEq : f.target = (atId l d.sectionId).address + d.value := by
    simp [f,place,named,win,targetFor,ordinary,target]
  change f.target < 2^64 at fits
  have word : (f.kind.form.extend (number b f.file f.width) + f.base) % modulus =
      (↑f.target + a.addend) % modulus := by
    have h := LinkLayout.loaded_ok ok.2.valid field
    change LinkLayout.loaded (observed j.source l b).image f =
      (↑f.target + a.addend) % modulus at h
    change f.kind.form.mixed = false at single
    simp only [LinkLayout.loaded,Form.decode,Form.negative,single,Bool.false_and,
      Bool.false_eq_true,ite_false] at h
    exact h
  rw [targetEq] at word fits
  change Relr.Mapping.mapRange _ _ ((atId l a.owner).address + a.offset) a.kind.form.width = _ at range
  simp only [recover,ordinary,single,beq_eq_false_iff_ne.mpr order,Bool.false_or,Bool.false_eq_true,
    ite_false,range,Bind.bind,Option.bind,Option.pure_def,Option.some.injEq]
  change ((f.kind.form.extend (number b f.file f.width) + f.base - a.addend - d.value) %
    modulus).toNat = _
  unfold modulus at *
  omega

namespace Hints

def Accurate (l : Layout) (xs : Addresses) :=
  ∀ x ∈ xs, x.2 = (atId l x.1).address

variable {xs : Addresses}

theorem Accurate.lookup_ok (h : Accurate l xs) {key addr}
    (found : xs.lookup key = some addr) : addr = (atId l key).address := by
  obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp found
  exact h (key,addr) (by rw [eq];simp)

theorem Accurate.member (h : Accurate l xs) (key : Nat) :
    xs.lookup key = some (atId l key).address ↔ (key,(atId l key).address) ∈ xs := by
  constructor
  · intro hit
    obtain ⟨left,right,eq,_⟩ := List.lookup_eq_some_iff.mp hit
    rw [eq]
    simp
  · intro m
    cases hit : xs.lookup key with
    | none => exact False.elim (by simpa using List.lookup_eq_none_iff.mp hit _ m)
    | some addr => rw [h.lookup_ok hit]

theorem Accurate.infer (h : Accurate l xs) (ok : Implements j l b) (scope : Supported j) :
    Accurate l (inferred j b (segments b) xs) := by
  intro x mem
  obtain ⟨a,live,yes⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp mem)
  unfold follow followFrom at yes
  cases named : a.key with
  | none => simp [named] at yes
  | some k =>
    cases win : lookup j.source.input k with
    | none => simp [named,win] at yes
    | some d =>
      cases base : xs.lookup a.owner with
      | none => simp [named,base] at yes
      | some addr =>
        rw [h.lookup_ok base] at base
        cases kind : a.kind.isSize with
        | true => simp [named,base,recover,kind] at yes
        | false =>
          cases single : a.kind.form.mixed with
          | true => simp [named,base,recover,single] at yes
          | false =>
            have read := recovered ok scope live named win kind single
            simp [named,win,base,read] at yes
            obtain ⟨_,rfl⟩ := yes
            rfl

/-- A path of at most n unambiguous uses from an initially located part.
A reference cycle with no seed is left for a placement witness. -/
inductive Located (j : Job) (seeds : Addresses) : Nat → Nat → Prop
  | root {n id addr} : (id,addr) ∈ seeds → Located j seeds n id
  | edge {n a k d} : Located j seeds n a.owner →
      a ∈ sites j.source (oracle j.source.input) → a.key = some k →
      lookup j.source.input k = some d → a.kind.isSize = false → a.kind.form.mixed = false →
      Located j seeds (n+1) d.sectionId

variable {seeds : Addresses} {id n : Nat}

theorem Accurate.step (h : Accurate l xs) (ok : Implements j l b) (scope : Supported j) :
    Accurate l (inferred j b (segments b) xs ++ xs) := by
  intro x m
  exact (List.mem_append.mp m).elim (h.infer ok scope x) (h x)

theorem Accurate.walk (h : Accurate l seeds) (ok : Implements j l b) (scope : Supported j) (n : Nat) :
    Accurate l (propagate j b (segments b) n seeds) := by
  induction n generalizing seeds with
  | zero => exact h
  | succ n ih =>
    rw [propagate]
    split
    · exact h
    exact ih (h.step ok scope)

theorem walk_step (j b ps) (xs : Addresses) (n : Nat) :
    let prev := propagate j b ps n xs
    propagate j b ps (n+1) xs = inferred j b ps prev ++ prev := by
  induction n generalizing xs with
  | zero =>
    simp only [propagate]
    split
    · rename_i eq; simp [List.isEmpty_iff.mp eq]
    rfl
  | succ n ih =>
    simp only [propagate]
    split
    · rename_i eq; simp [List.isEmpty_iff.mp eq]
    exact ih _

theorem located (h : Accurate l seeds) (ok : Implements j l b) (scope : Supported j)
    (path : Located j seeds n id) :
    (propagate j b (segments b) n seeds).lookup id = some (atId l id).address := by
  induction path with
  | @root n id addr root =>
    apply ((h.walk ok scope n).member _).mpr
    have eq : addr = (atId l id).address := h _ root
    rw [← eq]
    induction n with
    | zero => exact root
    | succ n ih =>
      rw [walk_step]
      exact List.mem_append_right _ ih
  | @edge n a k d _ live named win kind single ih =>
    let prev := propagate j b (segments b) n seeds
    have known : Accurate l prev := h.walk ok scope n
    apply ((h.walk ok scope (n+1)).member _).mpr
    rw [walk_step]
    cases old : prev.lookup d.sectionId with
    | some addr =>
      have eq := known.lookup_ok old
      rw [eq] at old
      exact List.mem_append_right _ ((known.member _).mp old)
    | none =>
      apply List.mem_append_left
      apply List.mem_eraseDups.mpr
      refine List.mem_filterMap.mpr ⟨a,live,?_⟩
      change follow j b (segments b) prev a = _
      change prev.lookup a.owner = _ at ih
      simp [follow,followFrom,named,win,old,ih,recovered ok scope live named win kind single]

end Hints
end LinkReference
