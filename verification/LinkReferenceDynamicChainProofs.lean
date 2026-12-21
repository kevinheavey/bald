import LinkReferenceDynamicChainRun
import LinkReferenceDynamicCompareGotProofs

/-! Replace all predictions at once by actual loaded observations.
The execution relation quantifies separately over histories at each
instruction. The two programs need neither a common bias nor a common
history, code address, PLT position or dynamic symbol index. -/
namespace LinkReference.Dynamic.Compare.Chain
open Relr.Dynamic Relr.Elf

variable {j : Job} {b : ByteArray} {g : Group j b}

abbrev History (g : Group j b) := Member g → List Request

def live (g : Group j b) (h : History g) : View g :=
  ⟨fun o => fetch o.val (g.after o.val (h o)).mem,
   fun o e _ _ _ => e.readAt g o.val (h o),
   fun o p n _ => peek n (g.after o.val (h o)).mem p⟩

theorem dataAfter (g : Group j b) (o : Member g) (calls : List Request)
    {p n : Nat} (clean : Clean o.val p n) :
    peek n (g.after o.val calls).mem p = peek n o.val.mem p := by
  have valid := (((Lazy.group_sound g).2.2 o.val o.property).2.2.2.2 calls).1
  apply congrArg Relr.value
  apply List.map_congr_left
  intro i hi
  apply valid.outside
  intro r hr
  have lt := List.mem_range.mp hi
  have h := clean r hr
  omega

/-- A jump observes dispatch, a GOT load observes the actual word,
and instruction fetch and scalar reads recover their original bytes. -/
theorem loadedView (g : Group j b) (h : History g) : live g h = initial g := by
  unfold live initial
  congr 1
  · funext o
    exact fetchObjectAfter g o.property (h o)
  · funext o e site v resolved
    exact readObjectAfter o.property site resolved (h o)
  · funext o p n clean
    exact dataAfter g o (h o) clean

inductive Run (g : Group j b) : Cpu g → List Event → Nat → Prop where
  | halt {c n} (endOfRun : ∀ h, step (live g h) c = .ok (.halt n)) : Run g c [] n
  | next {c es t rest n} (one : ∀ h, step (live g h) c = .ok (.more es t))
      (later : Run g t rest n) : Run g c (es++rest) n

theorem sound {fuel : Nat} {c : Cpu g} {es n}
    (ok : run (initial g) fuel c = .ok (es,n)) : Run g c es n := by
  induction fuel generalizing c es n with
  | zero => contradiction
  | succ fuel ih =>
    rw [run] at ok
    obtain ⟨a,one,ok⟩ := Dir.bound ok
    cases a with
    | halt m =>
      cases ok
      exact .halt (fun h => by rw [loadedView]; exact one)
    | more xs t =>
      obtain ⟨⟨ys,m⟩,rest,ok⟩ := Dir.bound ok
      cases ok
      exact .next (fun h => by rw [loadedView]; exact one) (ih rest)

def Exits (g : Group j b) (es : List Event) (status : Nat) :=
  ∃ c, (∀ h, start g (live g h) = .ok c) ∧ Run g c es status

theorem exits {es n} (ok : observe g = .ok (es,n)) : Exits g es n := by
  unfold observe at ok
  obtain ⟨c,entry,exec⟩ := Dir.bound ok
  exact ⟨c,fun h => by rw [loadedView]; exact entry,sound exec⟩

/-- Equality includes all executed imported calls, the complete
integer return values, the owners and versions of the definitions,
every observed data field and value, and the Linux exit status. -/
theorem sameExit {libs n} (a : Agreement j b libs n) :
    a.trace.any Event.called ∧ Exits a.left a.trace n ∧ Exits a.right a.trace n :=
  ⟨a.called,exits a.first,exits a.second⟩

end LinkReference.Dynamic.Compare.Chain
