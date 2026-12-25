import PlanRecord
import RecordValues

/-! **The writes of a plan into the record of an input, as places and bytes.** -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record)
open RecordValues PlanRecord
namespace PlanWrites
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The hashes and sizes that a commit writes for the plan of an input. -/
def writes (f : PatchFile (σ := σ)) : List Write :=
  f.symsize_commits.val.map (fun w => (w.cache_offset.val,le4 w.size)) ++ (hashes f.secs.val).map fun w => (w.1.val,le8 w.2)

/-- `p` has the places that the reader gives the plan. The sizes of sections are one after the other, for those sections that have one. All are inside of the cache. -/
structure Reads (pb : Record) (blob : Std.Usize) (steps : List PlanLoop.Step) (p : Places) : Prop where
  hash : ∀ s ∈ steps, ∃ fields, bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s.id = ok (some fields) ∧
    p.hash s.i.val = fields.section.map (·.val) ∧ p.windows s.i.val = fields.relocation_window.map (·.val)
  size : ∀ k s first, bald_input_cache_fingerprint.PatchBlobView.section_sizes_offset pb = ok first → steps[k]? = some s →
    p.size k = if s.sized then some (first.val + 4 * (steps.take k).countP PlanLoop.Step.sized) else none
  symbol : ∀ i s o, bald_input_types.SymbolId.from_usize_unchecked i = ok s → bald_input_cache_fingerprint.PatchBlobView.symbol_size_field_offset pb s = ok (some o) →
    p.symbol i.val = some o.val
  room : ∀ k o, p.hash k = some o ∨ p.windows k = some o ∨ p.size k = some o ∨ p.symbol k = some o → blob.val + o < UScalar.size .Usize

/-- What the cache has before the patch. -/
def before (pb : Record) : Values := ⟨(pb.sechash.val[·]?),(pb.winhash.val[·]?),(pb.sizes.val[·]?),(pb.sym_sizes.val[·]?)⟩

def Alone (s : PlanLoop.Step) : Bool := match s.planned with | .Nothing => true | _ => false

/-- What it has after it: the new hashes of all sections that are not left alone, the new sizes of those that were resized, and the new sizes of all symbols if the table
of symbols changed. -/
def after (pb : Record) (fp : PlanBuild.Print) (steps : List PlanLoop.Step) : Values where
  hash k := steps[k]?.bind fun s => if Alone s then pb.sechash.val[k]? else some s.sec.sechash
  windows k := steps[k]?.bind fun s => if Alone s then pb.winhash.val[k]? else some s.sec.winhash
  size k := steps[k]?.bind fun s => if s.resized then some (UScalar.cast .U32 s.sec.body.len) else pb.sizes.val[k]?
  symbol k := if steps.any (fun s => match s.planned with | .Defer .Symbols => true | _ => false) then fp.sym_sizes.val[k]? else pb.sym_sizes.val[k]?

private theorem indexed {T : Type} {v : alloc.vec.Vec T} {i : Std.Usize} {x : T} (h : v.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i = ok x := by
  simp [alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,h]

variable {cached : CachedPatch} {c : PatchCandidate} {chash : Std.U64} {time : Option bald_input_name.NoteTime} {data : bald_input_patch_bytes.InputBytes} {output : Slice Std.U8}
  {f : PatchFile} {pb : Record} {fp : PlanBuild.Print} {bytes : Slice Std.U8} {windows} {steps : List PlanLoop.Step} {tables symbols frames : List PatchSec} {p : Places}

/-- **Each value that is new and has a place is written by the plan.** -/
theorem plan_renews (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames) (numbered : Numbered σ)
    (few : fp.secs.val.length ≤ 2^32) (reads : Reads pb cached.patch_file_off steps p) :
    Renews p (before pb) (after pb fp steps) cached.patch_file_off.val (writes f) := by
  -- Both hashes of a section that is not left alone.
  have fresh {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (busy : ¬ Alone s = true) : PlanRecord.Fresh pb cached.patch_file_off (hashes f.secs.val) s := by
    cases h : s.planned with
    | Nothing => simp [Alone,h] at busy
    | Unplaced => exact step_fresh built at_ (.inl h)
    | Kept => exact step_fresh built at_ (.inr (.inl h))
    | Grown t r => exact step_fresh built at_ (.inr (.inr (.inl ⟨t,r,h⟩)))
    | Defer kind =>
      cases kind with
      | Relocations => exact step_fresh built at_ (.inr (.inr (.inr h)))
      | Symbols => exact table_fresh built numbered few at_ (.inl h)
      | Frames => exact table_fresh built numbered few at_ (.inr h)
  -- A hash that is current has its value or is written.
  have put {o : Std.Usize} {a b : Std.U64} (h : Current (hashes f.secs.val) cached.patch_file_off o a b) (room : cached.patch_file_off.val + o.val < UScalar.size .Usize) :
      a = b ∨ (cached.patch_file_off.val + o.val,le8 b) ∈ writes f := by
    refine h.imp id fun ⟨at_,m,v⟩ => List.mem_append_right _ (List.mem_map.mpr ⟨_,m,?_⟩)
    rw [v,Nat.mod_eq_of_lt room]
  constructor
  · intro k o a b place was now
    obtain ⟨s,at_,now⟩ := Option.bind_eq_some_iff.mp now
    have i : s.i.val = k := (built.sound k s at_).i
    split at now
    · exact .inl (Option.some.inj (was.symm.trans now))
    · rename_i busy
      obtain rfl := Option.some.inj now
      obtain ⟨fields,has,e,_⟩ := reads.hash s (List.mem_of_getElem? at_)
      have room := reads.room k o (.inl place)
      rw [i,place] at e
      obtain ⟨o',is,rfl⟩ := Option.map_eq_some_iff.mp e.symm
      exact put ((fresh at_ busy).hash fields o' a has is (indexed (by rw [i]; exact was))) room
  · intro k o a b place was now
    obtain ⟨s,at_,now⟩ := Option.bind_eq_some_iff.mp now
    have i : s.i.val = k := (built.sound k s at_).i
    split at now
    · exact .inl (Option.some.inj (was.symm.trans now))
    · rename_i busy
      obtain rfl := Option.some.inj now
      obtain ⟨fields,has,_,e⟩ := reads.hash s (List.mem_of_getElem? at_)
      have room := reads.room k o (.inr (.inl place))
      rw [i,place] at e
      obtain ⟨o',is,rfl⟩ := Option.map_eq_some_iff.mp e.symm
      exact put ((fresh at_ busy).windows fields o' a has is (indexed (by rw [i]; exact was))) room
  · intro k o a b place was now
    obtain ⟨s,at_,now⟩ := Option.bind_eq_some_iff.mp now
    split at now
    · rename_i big
      obtain rfl := Option.some.inj now
      obtain ⟨first,_,has,placed,sizes,_⟩ := built.sizes
      have e := reads.size k s first has at_
      rw [place] at e
      split at e
      · have room := reads.room k o (.inr (.inr (.inl place)))
        obtain rfl := Option.some.inj e
        refine .inr (List.mem_append_left _ (List.mem_map.mpr ⟨⟨s.field,UScalar.cast .U32 s.sec.body.len⟩,?_,?_⟩))
        · rw [sizes]; exact List.mem_append_left _ (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨List.mem_of_getElem? at_,big⟩,rfl⟩)
        · rw [placed k s at_,Nat.add_assoc,Nat.mod_eq_of_lt room]
      · cases e
    · exact .inl (Option.some.inj (was.symm.trans now))
  · intro k o a b place was now
    unfold after at now
    dsimp only at now
    split at now
    · rename_i any
      obtain ⟨s,m,h⟩ := List.any_eq_true.mp any
      have d : s.defers .Symbols := by
        unfold PlanLoop.Step.defers
        cases q : s.planned with
        | Defer kind => cases kind <;> simp [q] at h ⊢
        | _ => simp [q] at h
      rcases symbols_current built ⟨s,m,d⟩ k a b was now with h | ⟨w,mw,i,iv,symbol,field,named,at_,size,v⟩
      · exact .inl h
      · have e := reads.symbol i symbol field named at_
        rw [iv,place] at e
        obtain rfl := Option.some.inj e
        have room := reads.room k _ (.inr (.inr (.inr place)))
        refine .inr (List.mem_append_left _ (List.mem_map.mpr ⟨w,mw,?_⟩))
        rw [v,size,Nat.mod_eq_of_lt room]
    · exact .inl (Option.some.inj (was.symm.trans now))

/-- **A plan writes no other hashes and sizes** than the new ones, to their places. -/
theorem plan_puts (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames) (numbered : Numbered σ)
    (few : fp.secs.val.length ≤ 2^32) (reads : Reads pb cached.patch_file_off steps p) :
    ∀ w ∈ writes f, Puts p (after pb fp steps) cached.patch_file_off.val w := by
  intro w m
  rcases List.mem_append.mp m with m | m <;> obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m
  · rcases no_other_sizes built w mw with ⟨s,ms,big,rfl⟩ | ⟨⟨s,ms,d⟩,i,new,now,symbol,field,named,at_,size,v⟩
    · obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp ms
      have sized : s.sized = true := by
        obtain ⟨old,_,_,was,_,good⟩ := (built.sound k s at_).good
        cases q : s.planned with
        | Grown t r =>
          rw [q] at good
          obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,own⟩ := good
          rw [was.check] at own
          rcases own with e | e <;> simp [PlanLoop.Step.sized,e]
        | _ => simp [PlanLoop.Step.resized,q] at big
      obtain ⟨first,_,has,placed,_⟩ := built.sizes
      have e := reads.size k s first has at_
      rw [ite_eq_left sized] at e
      have room := reads.room k _ (.inr (.inr (.inl e)))
      have := Puts.size (new := after pb fp steps) (blob := cached.patch_file_off.val) (v := UScalar.cast .U32 s.sec.body.len) e (by simp [after,at_,big])
      rwa [← Nat.mod_eq_of_lt room,← Nat.add_assoc,← placed k s at_] at this
    · have e := reads.symbol i symbol field named at_
      have room := reads.room _ _ (.inr (.inr (.inr e)))
      have any : steps.any (fun s => match s.planned with | .Defer .Symbols => true | _ => false) = true := List.any_eq_true.mpr ⟨s,ms,by
        rw [show s.planned = .Defer .Symbols from d]⟩
      have := Puts.symbol (new := after pb fp steps) (blob := cached.patch_file_off.val) (v := new) e (by simp only [after,any,ite_true]; exact now)
      rwa [← Nat.mod_eq_of_lt room,← v,← size] at this
  · obtain ⟨s,ms,busy,fields,o,has,v,which⟩ := no_others built numbered few w mw
    obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp ms
    have i : s.i.val = k := (built.sound k s at_).i
    have busy : Alone s = false := by
      cases q : s.planned with
      | Nothing => exact absurd q busy
      | _ => simp [Alone,q]
    obtain ⟨fields',has',e1,e2⟩ := reads.hash s ms
    obtain rfl := Option.some.inj (ok_injective (has.symm.trans has'))
    rw [i] at e1 e2
    rcases which with ⟨is,value⟩ | ⟨is,value⟩
    · rw [is] at e1
      have room := reads.room k _ (.inl e1)
      have := Puts.hash (new := after pb fp steps) (blob := cached.patch_file_off.val) (v := s.sec.sechash) e1 (by simp [after,at_,busy])
      rwa [← Nat.mod_eq_of_lt room,← v,← value] at this
    · rw [is] at e2
      have room := reads.room k _ (.inr (.inl e2))
      have := Puts.windows (new := after pb fp steps) (blob := cached.patch_file_off.val) (v := s.sec.winhash) e2 (by simp [after,at_,busy])
      rwa [← Nat.mod_eq_of_lt room,← v,← value] at this

#print axioms plan_renews
#print axioms plan_puts
end PlanWrites
