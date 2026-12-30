import MachoSettle
import MachoSteps

/-! `gather` in `bald-macho-section-merge`, on each thread: what becomes of the input sections of some files, and the atoms that stay by the names of their output sections. -/
open Aeneas Aeneas.Std Result bald_macho_section_merge
open LoopInverse (step got rounds indexed)
open MachoSteps (next_is numbered_is pushed)
open MachoRoutes (Named Knows)
open MachoSettle (kind modulus_is)
open bald_macho_ids (AtomId)
namespace MachoGather
-- Some steps below are needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Sec := bald_macho_input.MachoSection

/-- An atom that gets a place of its own. -/
structure Alive (rules : parallel.Rules) (atom : AtomId) (sec : Sec) : Prop where
  own : rules.folds atom = none
  linked : is_dropped sec = ok false
  live : ∀ l, rules.live = some l → bald_macho_live_state.LiveSections.get l atom = ok (some true)

/-- What a row has of its section. -/
structure RowOf (row : parallel.Row) (sec : Sec) : Prop where
  size : row.size = sec.size
  flags : row.flags = sec.flags
  align : row.align_pow2.val = sec.align_pow2.val
  small : sec.align_pow2.val < 32
  modulus : ∃ m, bald_macho_input.MachoSection.alignment_modulus sec = ok m ∧ row.modulus.val = m.val%2^32

/-- **A group**: atoms that stay, for an output section with the names `n`. -/
structure Grouped (rules : parallel.Rules) (done : List (AtomId × Sec)) (n : Str × Str) (g : parallel.Group) : Prop where
  rows : ∀ r ∈ g.rows.val, ∃ sec, (r.atom,sec) ∈ done ∧ Alive rules r.atom sec ∧ RowOf r sec ∧ section_names sec rules.separate_cstrings rules.routing = ok n ∧ kind sec.flags = kind g.flags
  some_ : g.rows.val ≠ []

/-- What a spot says about its section. -/
def Tells (rules : parallel.Rules) (groups : List parallel.Group) (x : AtomId × Sec) : parallel.Spot → Prop
  | .Folded => rules.folds x.1 ≠ none
  | .None => rules.folds x.1 = none ∧ ¬ Alive rules x.1 x.2
  | .Row g r => Alive rules x.1 x.2 ∧ ∃ G R, groups[g.val]? = some G ∧ G.rows.val[r.val]? = some R ∧ R.atom = x.1

/-- Groups only grow. -/
def Grows (old new : List parallel.Group) : Prop := ∀ (i : Nat) G, old[i]? = some G → ∃ G', new[i]? = some G' ∧ G.rows.val <+: G'.rows.val

theorem Grows.rfl {l : List parallel.Group} : Grows l l := fun _ G h => ⟨G,h,List.prefix_rfl⟩

theorem Tells.grow {rules : parallel.Rules} {old new : List parallel.Group} (h : Grows old new) {x : AtomId × Sec} : ∀ {s : parallel.Spot}, Tells rules old x s → Tells rules new x s
  | .Folded, t => t
  | .None, t => t
  | .Row _ _, ⟨a,G,R,g,r,at_⟩ => by
    obtain ⟨G',g',pre⟩ := h _ G g
    refine ⟨a,G',R,g',?_,at_⟩
    obtain ⟨rest,e⟩ := pre
    rw [← e,List.getElem?_append_left (List.getElem?_eq_some_iff.mp r).1]; exact r

theorem Grouped.more {rules : parallel.Rules} {done more : List (AtomId × Sec)} {n : Str × Str} {g : parallel.Group} (h : Grouped rules done n g) : Grouped rules (done ++ more) n g :=
  ⟨fun r m => by obtain ⟨s,a,rest⟩ := h.rows r m; exact ⟨s,List.mem_append_left _ a,rest⟩,h.some_⟩

theorem kinds {f g : Std.U32} (h : (f ^^^ g) &&& bald_macho_types.SECTION_TYPE = 0#u32) : kind g = kind f := by
  have h := congrArg UScalar.bv h
  change (f.bv ^^^ g.bv) &&& bald_macho_types.SECTION_TYPE.bv = 0#32 at h
  apply UScalar.eq_of_val_eq
  show (g.bv &&& bald_macho_types.SECTION_TYPE.bv).toNat = (f.bv &&& bald_macho_types.SECTION_TYPE.bv).toNat
  congr 1
  generalize bald_macho_types.SECTION_TYPE.bv = t at *
  change BitVec 32 at t
  apply BitVec.eq_of_getElem_eq; intro i _
  have := congrArg (·[i]) h
  simp only [BitVec.getElem_and,BitVec.getElem_xor,BitVec.getElem_zero] at this ⊢
  revert this
  cases f.bv[i] <;> cases g.bv[i] <;> cases t[i] <;> simp

theorem index_mut_is {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back} (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  sorry

/-- **`add`** puts an atom at the end of its group. -/
theorem add_is {rules : parallel.Rules} {done : List (AtomId × Sec)} {ns : List (Str × Str)} {groups groups' : alloc.vec.Vec parallel.Group} {index : Std.Usize} {atom : AtomId} {sec : Sec}
    {spot : parallel.Spot} {n : Str × Str} (h : List.Forall₂ (Grouped rules done) ns groups.val) (few : groups.val.length < 2^32) (rows : ∀ g ∈ groups.val, g.rows.val.length < 2^32)
    (alive : Alive rules atom sec) (names : section_names sec rules.separate_cstrings rules.routing = ok n)
    (at_ : ns[index.val]? = some n ∨ index.val = ns.length) (run : parallel.add groups index atom sec = ok (some spot,groups')) :
    List.Forall₂ (Grouped rules (done ++ [(atom,sec)])) (if index.val = ns.length then ns ++ [n] else ns) groups'.val ∧ Tells rules groups'.val (atom,sec) spot ∧ Grows groups.val groups'.val := by
  sorry

end MachoGather
