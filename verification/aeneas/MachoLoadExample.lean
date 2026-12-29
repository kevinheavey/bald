import MachoLoadAll

/-! Archives of any size meet what `extract_is` assumes, if their tables name only what is there. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open MachoLoading (World)
open MachoLoadAll MachoLoads
namespace MachoLoadExample

abbrev each := SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter Std.Usize

/-- What each member defines, as a closure. -/
def lookup : core.ops.function.Fn (Slice (Slice Std.Usize)) Std.Usize (Slice Std.Usize) where
  FnMutInst := { FnOnceInst := { call_once := Slice.index_usize }, call_mut := fun ds m => do let d ← Slice.index_usize ds m; ok (d,ds) }
  call := Slice.index_usize

def silent : core.ops.function.FnMut Unit (Std.Usize × Option Std.Usize) Unit where
  FnOnceInst := { call_once := fun _ _ => ok () }
  call_mut _ _ := ok ((),())

def values (l : List Std.Usize) : List Nat := l.map (·.val)

def world (definers : Slice Std.Usize) (defines : Slice (Slice Std.Usize)) (refers : Slice (alloc.vec.Vec Std.Usize)) : World where
  definer i := (definers.val[i]?).bind fun d => if d.val = Std.Usize.max then none else some d.val
  defines m := ((defines.val[m]?).map (values ·.val)).getD []
  refers m := ((refers.val[m]?).map (values ·.val)).getD []

theorem archives (input : Inputs) (defines : Slice (Slice Std.Usize)) (eager roots : Slice Std.Usize)
    (size : defines.val.length = input.undefined.val.length)
    (inside : ∀ d ∈ defines.val, ∀ i ∈ d.val, i.val < input.definers.val.length)
    (refers : ∀ r ∈ input.undefined.val, ∀ i ∈ r.val, i.val < input.definers.val.length)
    (definers : ∀ d ∈ input.definers.val, d.val = Std.Usize.max ∨ d.val < input.undefined.val.length)
    (eager_ : ∀ i ∈ eager.val, i.val < input.definers.val.length) (roots_ : ∀ i ∈ roots.val, i.val < input.definers.val.length)
    (once : (values input.forced.val).Nodup) (fine : ∀ m ∈ input.forced.val, m.val < input.undefined.val.length) :
    ∃ v t, extract each each each lookup silent input eager roots defines () = ok v ∧
      (world input.definers defines input.undefined).loads input.definers.val.length input.undefined.val.length (values eager.val) (values roots.val)
        (values input.forced.val) = .ok t ∧ values (v.val.map (·.member)) = t.placed := by
  have g : Given each lookup silent (world input.definers defines input.undefined) input.definers.val.length input.undefined.val.length input.undefined defines := by
    refine ⟨rfl,fun m v at_ => ⟨by simp [world,values,at_],refers v (List.mem_of_getElem? at_)⟩,fun m lt => ?_,fun l a => ⟨_,rfl⟩⟩
    obtain ⟨d,at_⟩ : ∃ d, defines.val[m.val]? = some d := ⟨_,List.getElem?_eq_getElem (by rw [size]; exact lt)⟩
    exact ⟨d,⟨d,0⟩,d.val,by simp [lookup,Slice.index_usize,at_],rfl,IteratorStream.slice d,by simp [world,values,at_],inside d (List.mem_of_getElem? at_)⟩
  obtain ⟨v,t,run,loads,placed,_⟩ := extract_is (l := ()) g rfl (fun i d at_ => by simp [world,at_]) (fun i m h => by
      simp only [world,Option.bind_eq_some_iff] at h
      obtain ⟨d,at_,h⟩ := h
      split at h
      · cases h
      · rename_i no
        obtain rfl := Option.some.inj h
        exact (definers d (List.mem_of_getElem? at_)).resolve_left no)
    (first := each) (it1 := ⟨eager,0⟩) rfl (IteratorStream.slice eager) eager_ (asked := each) (it2 := ⟨roots,0⟩) rfl (IteratorStream.slice roots) roots_ once fine
  exact ⟨v,t,run,loads,by simpa [values,Function.comp_def] using placed⟩

#print axioms archives
end MachoLoadExample
