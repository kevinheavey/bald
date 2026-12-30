import PeQueueCases
import PeQueueWalk

/-! A small link that has everything that `walk_ok` asks for: an object and a library, whose member defines the name that the object wants, is listed for another one too, and brings new ones. -/
open Aeneas Aeneas.Std Result bald_pe_extract_queue bald_pe_extract_queue.bald_pe_extract_selection
namespace PeQueueRust
open PeQueueCases

/-- An object that needs names 1 and 5. Name 5 may be name 1 instead. -/
def wanting : bald_pe_extract_steps.Parsed :=
  { symbols := (⟨few [],few [1#usize,5#usize],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)
    libraries := few [], alternates := few [((Array.make 1#usize [98#u8]).to_slice,(5#usize,1#usize))], anti_dependencies := few []
    requests_unloaded := false, suppresses := few [] }

/-- A member that defines names 1 and 3 and refers to 2 and 3. -/
def giving : bald_pe_extract_steps.Parsed :=
  { symbols := (⟨few [1#usize,3#usize],few [2#usize,3#usize],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)
    libraries := few [], alternates := few [], anti_dependencies := few [], requests_unloaded := false, suppresses := few [] }

/-- What is new of it, with the name that it is loaded for first, as Bald has it for an import: name 2 is, but 3 is its own. -/
def given_ (reason : Std.Usize) : Loaded :=
  ⟨{giving with symbols := (⟨few [reason,1#usize,3#usize] (by simp),few [2#usize,3#usize],few [],⟨none⟩,false,false⟩ : bald_pe_extract_types.ArchiveSymbols)},none⟩

def little : PeQueue.World :=
  { file := fun _ => readsOf wanting none, member := fun _ => readsOf giving none, index := fun l => if l = 0 then [(1,(0,8)),(3,(0,8))] else [] }

def errand : List PeQueue.Job := [.file 0,.library 0]

def spot_ : Place := ⟨little,fun _ => none,fun id => [id + 93],newsOf little errand⟩

/-- The loader gives that member whatever it is asked for, one at a time. -/
def fetcher : Load Unit Loaded := ⟨⟨fun l => ok l⟩,fun _ _ reason _ => ok (.Ok (given_ reason),()),fun _ _ _ => ok (few [],())⟩

/-- Only library 0 has an index. -/
def shelf : core.ops.function.Fn Unit Std.Usize (Option bald_pe_library_index.LibraryIndex) :=
  let look (l : Std.Usize) : Result (Option bald_pe_library_index.LibraryIndex) :=
    ok (if l = 0#usize then some ⟨few [(1#usize,(0#usize,8#u64)),(3#usize,(0#usize,8#u64))],few [],few []⟩ else none)
  ⟨⟨⟨fun _ l => look l⟩,fun _ l => do let r ← look l; ok (r,())⟩,fun _ l => look l⟩

def errands : Walk :=
  { symbol_count := 6#usize, defined := few [], command_line := few [.Object wanting,.Library 0#usize], deferred_libraries := (Array.make 0#usize []).to_slice
    stage_two := (Array.make 1#usize [1#usize]).to_slice, fallbacks := true, banned := ⟨[]⟩, late_exports := ⟨[]⟩ }

/-- **What `walk_ok` takes for granted can be true together.** -/
theorem all_hold : spot_.w.True (fun _ => False) ∧ (∀ i m, spot_.whole i = some m → False) ∧ List.Forall₂ (Enters spot_) errand errands.command_line.val ∧
    errands.fallbacks = true ∧ Once errand ∧ spot_.news = newsOf spot_.w errand ∧
    ∀ d : Drain Unit Unit Unit, d.banned = errands.banned → d.late_exports = errands.late_exports →
      Supplied spot_ spot_.key fetcher shelf spelling (fun _ _ => True) d := by
  have lists : PeQueue.Lists little := by
    intro l x h
    by_cases zero : l = 0
    · subst zero
      simp [little] at h
      rcases h with rfl | rfl <;> simp [little,readsOf,names,giving,few]
    · simp [little,zero] at h
  have right : ∀ s m reason, reason.val ∈ (little.member m).defines → Right spot_ s m (given_ reason) := fun s m reason mine =>
    ⟨rfl,by intro x h; exact absurd h (by simp [given_,giving,few]),⟨⟨fun a h => (List.mem_cons.mp h).elim (fun e => e ▸ mine) id,fun a h => .inl (List.mem_cons_of_mem _ h)⟩,.refl _ _,rfl⟩⟩
  refine ⟨?_,by simp [spot_],?_,rfl,?_,rfl,fun d banned late => ⟨by rw [banned]; rfl,by rw [late]; rfl,?_,?_⟩⟩
  · exact fun l x h => ⟨lists l x h,id⟩
  · refine .cons (.object ⟨rfl,rfl,?_⟩ rfl) (.cons (.library 0#usize) .nil)
    intro x h
    simp [wanting,few] at h
    subst h
    rfl
  · intro a b i ha hb
    match a, b with
    | 0, 0 => rfl
    | 0, 1 | 1, _ => simp [errand] at ha hb
    | 0, b + 2 => simp [errand] at hb
    | a + 2, _ => simp [errand] at ha
  · intro slot o h
    cases same h
    by_cases zero : slot = 0#usize
    · subst zero
      exact ⟨rfl,fun _ => rfl,fun no => absurd rfl no,fun no => absurd rfl no,by simp [few,spot_],fun no => absurd rfl no⟩
    · have : slot.val ≠ 0 := fun h => zero (by scalar_tac)
      simp [zero,spot_,little,this]
  · refine ⟨lists,fun _ _ _ _ => trivial,?_,?_⟩
    · intro s q l l' m reason fetching frontier x _ _ mine _ _ h
      cases same h
      exact ⟨trivial,fun y h => by cases same h; exact right _ _ _ mine⟩
    · intro s l l' members stop loaded _ _ _ _ h
      cases same h
      exact ⟨trivial,by simp [few]⟩

/-- The members that Bald loads then, when its translation is run. -/
def brought : Option (List (Nat × Nat)) :=
  match (walk_with_optional shelf spelling fetcher .alone errands (Array.make 1#usize [2#usize]).to_slice ((),()) () none none).match with
  | .ok (.Ok (out,_),_) => some (out.order.val.map plainly)
  | _ => none

#guard brought = some [(0,8)]

#print axioms all_hold
end PeQueueRust
