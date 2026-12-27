import DriverProductionExtentPlan
import DriverProductionExtentMap
import DriverExtent

/-! The extent call for a production driver. The adapter selecting Request
must pass the final layout, symbol metadata and strip flag of this call.
No success or target size is required of the adapter. -/
namespace DriverProductionExtent
open LinkReference.Equivalence LinkRoutes SystemLink.Stages

def extent (r : Request) : Option Nat :=
  match (run r).match with
  | .ok z => some z.size.val
  | _ => none

def extra (r : Request) (a : BaldStage.Addresses) (z : Sized) : DriverExtent.ExtraBytes :=
  ⟨r.dataEnd.val - a.finish,z.size.val - r.start⟩

variable {r : Request} {a : BaldStage.Addresses} {i : LayoutImage} {rooms : Array LayoutRoom}

/-- The result needed by HeaderClaim.extent on the BaldStage projection. -/
theorem measured (h : r.Ready a) :
    ∃ z, run r = .ok z ∧ Exact r z ∧ extent r = some z.size.val ∧
      a.finish ≤ z.size.val ∧ z.size.val ≤ Aeneas.Std.Usize.max := by
  obtain ⟨z,ok,hz⟩ := plan h
  have first : r.dataEnd.val ≤ r.start := (RunPacking.up_spec (by decide : 0 < 8) _).1
  have := h.loaded
  have end_ := hz.split
  unfold Request.last at end_
  exact ⟨z,ok,hz,by rw [extent,ok,Aeneas.Std.Result.match.ok],by omega,hz.fits.1⟩

theorem bounds (h : r.Ready a) (same : i.finish = a.finish)
    (checked : DriverExtent.Checked i rooms) {z} (hz : Exact r z) :
    DriverExtent.base i (extra r a z) = z.tables.symtab_off.val ∧
    DriverExtent.extent i (extra r a z) = some z.size.val ∧
    DriverExtent.Bounds i rooms (extra r a z) z.size.val := by
  have base : DriverExtent.base i (extra r a z) = r.start := by
    simp only [DriverExtent.base,extra,same,Nat.add_sub_of_le h.loaded]
    rfl
  have le := hz.split
  unfold Request.last at le
  have small := hz.fits.2
  have call : DriverExtent.extent i (extra r a z) = some z.size.val := by
    unfold DriverExtent.extent
    rw [base]
    change (if r.start + (z.size.val - r.start) < 2^64 then some (r.start + (z.size.val - r.start)) else none) = _
    rw [Nat.add_sub_of_le (by omega),ite_eq_left (by omega)]
  exact ⟨base.trans hz.base.symm,call,DriverExtent.bounds checked call⟩

/-- The projection may read any of the arguments that bald-output reads.
It does not take a size or a result of writing. -/
abbrev Project (d : Between) :=
  d.Settings → List d.Object → d.Binding → d.Sections → d.Addresses → Request

variable {d : Between} {c : Calls d.types} {x : Program d.types}
  {l : d.Sections × d.Addresses} {project : Project d}

def call (get : Project d) (s : d.Settings) (xs : List d.Object) (b : d.Binding)
    (o : d.Sections) (addr : d.Addresses) : Option Nat :=
  extent (get s xs b o addr)

/-- Even outside the preflight domain a returned size is a Rust u64.
This supplies the extent premise of DriverOpenStatic.opens. -/
theorem openBound (wire : c.extent = call project) {n}
    (ok : Stage.extent c x l.1 l.2 = some n) : n ≤ Relr.Mapping.limit := by
  unfold Stage.extent at ok
  rw [wire] at ok
  unfold call extent at ok
  split at ok
  · rename_i z _
    cases ok
    have h := z.size.hBounds
    unfold Relr.Mapping.limit
    scalar_tac
  · contradiction

/-- Flatten the serial LinkRoutes order, with the notes from the same
contents call. A concurrent trace still needs the independent schedule
correspondence. -/
def stores (c : Calls d.types) (x : Program d.types) (l : d.Sections × d.Addresses) :
    Option Stores := do
  let one ← c.contents x.settings x.files x.binding l.1 l.2
  let two ← c.dynamic x.settings x.files x.binding l.1 l.2
  let three ← c.unwind x.settings x.files x.binding l.1 l.2
  let four ← c.tables x.settings x.files x.binding l.1 l.2
  let five ← c.headers x.settings x.files x.binding l.1 l.2
  return one.inputs ++ two ++ three ++ one.notes ++ four ++ five

/-- Five other calls remain independent. The map conditions concern only
individual external operations at the computed size. Image edits, if
enabled, must already be reflected in the corresponding store traces. -/
theorem written (wire : c.extent = call project) (t : d.Slots)
    (selected : project x.settings x.files x.binding l.1 l.2 = r)
    (h : r.Ready a) (same : i.finish = a.finish) (checked : DriverExtent.Checked i rooms)
    (f : File) (os : ∀ z, run r = .ok z → f.Conditions z.size.val)
    (one : (c.contents x.settings x.files x.binding l.1 l.2).isSome)
    (two : (c.dynamic x.settings x.files x.binding l.1 l.2).isSome)
    (three : (c.unwind x.settings x.files x.binding l.1 l.2).isSome)
    (four : (c.tables x.settings x.files x.binding l.1 l.2).isSome)
    (five : (c.headers x.settings x.files x.binding l.1 l.2).isSome) :
    ∃ z b, run r = .ok z ∧ Exact r z ∧
      Stage.extent c x l.1 l.2 = some z.size.val ∧
      f.initial z.tables.symtab_off.val z.size.val = some (zeros z.size.val) ∧
      (driven c).write x t l = some b ∧ b.size = z.size.val ∧
      DriverExtent.Bounds i rooms (extra r a z) b.size ∧ b.size ≤ Relr.Mapping.limit ∧
      ∃ ws, stores c x l = some ws ∧ ∀ before after, ws = before ++ after →
        f.complete z.tables.symtab_off.val z.size.val before after = some b := by
  obtain ⟨z,run_,hz,size,-,-⟩ := measured h
  obtain ⟨base,eq,fit⟩ := bounds h same checked hz
  have got : Stage.extent c x l.1 l.2 = some z.size.val := by
    unfold Stage.extent
    rw [wire]
    change extent (project x.settings x.files x.binding l.1 l.2) = _
    rw [selected,size]
  have limit := openBound wire got
  have splitAt := fit.sorted.2.2
  rw [base] at splitAt
  have map := File.fresh (os _ run_) splitAt
  have cap := fit.small
  rw [fit.exactSize] at cap
  obtain ⟨b,done,final⟩ := DriverExtent.completes (c := c) (x := x) (l := l) (t := t)
    checked (got.trans eq.symm) cap one two three four five
  have len := Option.some.inj ((DriverExtent.written done).symm.trans got)
  refine ⟨z,b,run_,hz,got,map,done,len,final,len.symm ▸ limit,?_⟩
  obtain ⟨inputs,h₁⟩ := Option.isSome_iff_exists.mp one
  obtain ⟨dyn,h₂⟩ := Option.isSome_iff_exists.mp two
  obtain ⟨frames,h₃⟩ := Option.isSome_iff_exists.mp three
  obtain ⟨tables_,h₄⟩ := Option.isSome_iff_exists.mp four
  obtain ⟨elf,h₅⟩ := Option.isSome_iff_exists.mp five
  refine ⟨inputs.inputs ++ dyn ++ frames ++ inputs.notes ++ tables_ ++ elf,
    by simp [stores,h₁,h₂,h₃,h₄,h₅],?_⟩
  intro before after cut
  rw [File.completed (os _ run_) splitAt,← cut]
  simp [driven,got,Stage.apply,Stage.rewrite,Stage.headers,h₁,h₂,h₃,h₄,h₅] at done
  simp [write,List.foldl_append,← done]

#print axioms measured
#print axioms bounds
#print axioms openBound
#print axioms written
end DriverProductionExtent
