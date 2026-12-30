import UnwindDescribes
import UnwindRegistered

/-! Move the claim's check on adjacent input records through section placement.
Coverage and a count suffice even when the writer changes the order of the rows. -/
namespace UnwindKeep127
open SystemLink SystemLink.Meaning SystemLink.Stages

private def before (a b : Described) : Bool :=
  a.code.1 < b.code.1 || a.code.1 == b.code.1 && (a.code.2 < b.code.2 || a.code.2 == b.code.2 && a.offset ≤ b.offset)

private def earlier (a b : Described) : Prop :=
  a.code.1 < b.code.1 ∨ a.code.1 = b.code.1 ∧ (a.code.2 < b.code.2 ∨ a.code.2 = b.code.2 ∧ a.offset+a.size ≤ b.offset)

private theorem chain : ∀ ds : List Described, ds.Pairwise (fun a b => before a b = true) →
    (ds.zip (ds.drop 1)).all (fun (a,b) => a.code != b.code || a.offset+a.size ≤ b.offset) = true → ds.Pairwise earlier
  | [], _, _ => .nil
  | [_], _, _ => List.pairwise_singleton _ _
  | a :: b :: ds, .cons h rest, check => by
    change (_ && ((b :: ds).zip ds).all _) = true at check
    obtain ⟨step,tail⟩ := Bool.and_eq_true _ _ ▸ check
    have ab := h b List.mem_cons_self
    have pair : earlier a b := by
      simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ab
      by_cases same : a.code = b.code
      · simp only [same,bne_self_eq_false,Bool.false_or,decide_eq_true_eq] at step
        exact Or.inr ⟨congrArg Prod.fst same,Or.inr ⟨congrArg Prod.snd same,step⟩⟩
      · have ne : ¬(a.code.1 = b.code.1 ∧ a.code.2 = b.code.2) := fun e => same (Prod.ext e.1 e.2)
        unfold earlier
        omega
    have later := chain (b :: ds) rest tail
    refine .cons (fun c m => ?_) later
    rcases List.mem_cons.mp m with rfl | m
    · exact pair
    have bc := (List.pairwise_cons.mp later).1 c m
    unfold earlier at *
    omega

def width (cs : Case) (s : Section) := cs.link.source.files[s.1]!.sections[s.2]!.size

/-- Bounds of the input functions and of the code sections that contain them. -/
structure Bounds (cs : Case) (ds : List Described) : Prop where
  fits : ∀ d ∈ ds, 0 ≤ d.offset ∧ d.offset+d.size ≤ width cs d.code
  low : ∀ d ∈ ds, ∀ a, cs.places.base[d.code]? = some a → a+width cs d.code < 2^63
  apart : ∀ d ∈ ds, ∀ e ∈ ds, d.code ≠ e.code → ∀ a b, cs.places.base[d.code]? = some a → cs.places.base[e.code]? = some b →
    a+width cs d.code ≤ b ∨ b+width cs e.code ≤ a

def address (cs : Case) (d : Described) := (Listing.codeOf cs d).getD 0
def region (cs : Case) (d : Described) := (address cs d,d.size)
def away (x y : Nat × Nat) : Prop := x.1+x.2 ≤ y.1 ∨ y.1+y.2 ≤ x.1

variable {cs : Case} {ds : List Described}

theorem ranges (sep : separate ds = true) (bounds : Bounds cs ds)
    (placed : ∀ d ∈ ds, (Listing.codeOf cs d).isSome) :
    (ds.map (region cs)).Pairwise away ∧ ∀ d ∈ ds, address cs d < 2^63 := by
  have atBase (d) (m : d ∈ ds) : ∃ a, cs.places.base[d.code]? = some a ∧ address cs d = a+d.offset.toNat := by
    have some_ := placed d m
    unfold Listing.codeOf at some_
    cases p : cs.places.base[d.code]? with
    | none => rw [p] at some_; cases some_
    | some a =>
      refine ⟨a,rfl,?_⟩
      unfold address Listing.codeOf
      rw [p]
      change ((a : Int)+d.offset).toNat = _
      have := bounds.fits d m
      omega
  refine ⟨?_,fun d m => ?_⟩
  · have sorted : (ds.mergeSort before).Pairwise (fun a b => before a b = true) := by
      apply List.pairwise_mergeSort
      · intro a b c x y
        simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at *
        omega
      · intro a b
        simp only [before,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
        omega
    have perm := List.mergeSort_perm ds before
    apply (List.Perm.pairwise_iff (R := away) (fun h => h.symm) (perm.map (region cs))).mp
    apply List.pairwise_map.mpr
    refine (chain _ sorted sep).imp_of_mem fun {d e} md me order => ?_
    have m := perm.mem_iff.mp md
    have n := perm.mem_iff.mp me
    obtain ⟨a,p,x⟩ := atBase d m
    obtain ⟨b,q,y⟩ := atBase e n
    have := bounds.fits d m
    have other := bounds.fits e n
    change address cs d+d.size ≤ address cs e ∨ address cs e+e.size ≤ address cs d
    by_cases same : d.code = e.code
    · rw [same,q] at p
      have := Option.some.inj p
      unfold earlier at order
      rw [same] at order
      omega
    · have := bounds.apart d m e n same a b p q
      omega
  · obtain ⟨a,p,x⟩ := atBase d m
    have := bounds.fits d m
    have := bounds.low d m a p
    omega

private theorem complete {α : Type} : ∀ {xs ys : List α}, xs.Nodup → xs ⊆ ys → ys.length ≤ xs.length → xs.Perm ys
  | [], ys, _, _, le => by simp at le; subst ys; exact .nil
  | x :: xs, ys, .cons fresh rest, sub, le => by
    obtain ⟨as,bs,rfl⟩ := List.append_of_mem (sub List.mem_cons_self)
    have perm := List.perm_middle (a := x) (l₁ := as) (l₂ := bs)
    refine List.Perm.trans (.cons x (complete rest ?_ ?_)) perm.symm
    · intro y m
      exact (List.mem_cons.mp (perm.mem_iff.mp (sub (List.mem_cons_of_mem x m)))).resolve_left (fun e => fresh y m e.symm)
    · simp only [List.length_append,List.length_cons] at *
      omega

/-- No extra row can replace a required one, even with duplicate output addresses. So each row is for one of the functions. -/
theorem separated (sep : separate ds = true) (bounds : Bounds cs ds) (positive : ∀ d ∈ ds, 0 < d.size)
    {ss : List Span} (covers : ∀ d ∈ ds, ∃ s ∈ ss, Listing.codeOf cs d = some s.code ∧ d.size = s.size)
    (count : ss.length ≤ ds.length) : Disjoint ss ∧ (∀ s ∈ ss, s.code < 2^63) ∧ ∀ s ∈ ss, ∃ d ∈ ds, region cs d = (s.code,s.size) := by
  obtain ⟨pw,low⟩ := ranges sep bounds fun d m => by
    obtain ⟨_,_,h,_⟩ := covers d m
    rw [h]; rfl
  have good : ∀ x ∈ ds.map (region cs), 0 < x.2 ∧ x.1 < 2^63 := by
    intro x m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    exact ⟨positive d md,low d md⟩
  have unique : (ds.map (region cs)).Nodup := pw.imp_of_mem fun {x y} m _ h e => by
    subst y
    have := good x m
    unfold away at h
    omega
  have perm : (ds.map (region cs)).Perm (ss.map fun s => (s.code,s.size)) := by
    refine complete unique ?_ (by simpa)
    intro x m
    obtain ⟨d,md,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,ms,h,k⟩ := covers d md
    exact List.mem_map.mpr ⟨s,ms,by simp [region,address,h,k]⟩
  have each (s) (m : s ∈ ss) := good _ (perm.mem_iff.mpr (List.mem_map_of_mem m))
  exact ⟨⟨fun s m => (each s m).1,List.pairwise_map.mp ((List.Perm.pairwise_iff (fun h => h.symm) perm).mp pw)⟩,fun s m => (each s m).2,
    fun s m => List.mem_map.mp (perm.mem_iff.mpr (List.mem_map_of_mem m))⟩

#print axioms separated
end UnwindKeep127
