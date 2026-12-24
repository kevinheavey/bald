import ScanLists
import AllPaths
/-! The end of the scan of a file: the notes of the parts of a large file are joined in order, and the result keeps every note, at its first use. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_loop bald_reloc_scan_loop.bald_reloc_scan
set_option linter.unusedSimpArgs false
namespace ScanRepeats
variable {σ : Type} [Foreign σ]
open FirstUses AllPaths
open bald_got_key (GotEntry GotTarget)
open demands (Demands)

/-- The members of a list that may be there. -/
def members {T : Type} (o : Option (alloc.vec.Vec T)) : List T := (o.map (·.val)).getD []

/-- Joining two notes puts the lists of the second after those of the first. -/
structure Joined (a b c : Demands (σ := σ)) : Prop where
  got : c.got.val = a.got.val ++ b.got.val
  imports : c.imports.val = a.imports.val ++ b.imports.val
  ifuncs : c.ifunc_targets.val = a.ifunc_targets.val ++ b.ifunc_targets.val
  canonical : members c.canonical_ifuncs = members a.canonical_ifuncs ++ members b.canonical_ifuncs
  relaxed : c.relaxed_imports.val = a.relaxed_imports.val ++ b.relaxed_imports.val
  relaxedGot : members c.gnu_relaxed_got = members a.gnu_relaxed_got ++ members b.gnu_relaxed_got
  hidden : members c.gnu_hidden_calls = members a.gnu_hidden_calls ++ members b.gnu_hidden_calls
  sites : c.absolute.val = a.absolute.val ++ b.absolute.val
  consumed : members c.consumed_deferred = members a.consumed_deferred ++ members b.consumed_deferred
  flags : (c.relaxable_got,c.narrow_got,c.has_auth_data,c.has_pc_relative_imports,c.notoc_plt,c.toc_base) =
    (a.relaxable_got || b.relaxable_got,a.narrow_got || b.narrow_got,a.has_auth_data || b.has_auth_data,
      a.has_pc_relative_imports || b.has_pc_relative_imports,a.notoc_plt || b.notoc_plt,a.toc_base || b.toc_base)

/-- A half of the address space holds the list. -/
def Half {T : Type} (l : List T) : Prop := 2*l.length ≤ Std.Usize.max

private theorem appended {T : Type} {v w : alloc.vec.Vec T} (a : Half v.val) (b : Half w.val) :
    Every (alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v w) fun x => x.val = v.val ++ w.val := by
  unfold Half at a b
  have size : (v.val ++ w.val).length ≤ Std.Usize.max := by rw [List.length_append]; omega
  rw [alloc.vec.Vec.extend_vec v w size]
  exact Every.value (alloc.vec.Vec.from_val _ _)

/-- Each list of these notes takes at most half of the address space. -/
structure Halves (a : Demands (σ := σ)) : Prop where
  got : Half a.got.val
  imports : Half a.imports.val
  ifuncs : Half a.ifunc_targets.val
  canonical : Half (members a.canonical_ifuncs)
  relaxed : Half a.relaxed_imports.val
  relaxedGot : Half (members a.gnu_relaxed_got)
  hidden : Half (members a.gnu_hidden_calls)
  sites : Half a.absolute.val
  consumed : Half (members a.consumed_deferred)

/-- What `extend` does with a list that may be there. -/
private theorem optional {T : Type} {o : Option (alloc.vec.Vec T)} {w : alloc.vec.Vec T} (a : Half (members o)) (b : Half w.val) : Every (do
      let (v,back) ← core.option.Option.get_or_insert_with (P.Insts.CoreOpsFunctionFnOnceTupleBox (alloc.vec.Vec.Insts.CoreDefaultDefault T)) o
        (Box.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault T))
      let v2 ← alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v w
      ok (back v2)) fun x => members x = members o ++ w.val := by
  cases o with
  | none =>
    simp only [core.option.Option.get_or_insert_with,Box.Insts.CoreDefaultDefault.default,P.Insts.CoreOpsFunctionFnOnceTupleBox.call_once,
      alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok]
    refine Every.step fun x run => Every.value ?_
    simpa [members] using appended (v := alloc.vec.Vec.new T) (by simp [Half]) b x run
  | some v =>
    simp only [core.option.Option.get_or_insert_with,bind_ok]
    exact Every.step fun x run => Every.value (appended (by simpa [members] using a) b x run)

theorem extended {a b : Demands (σ := σ)} (x : Halves a) (y : Halves b) : Every (Demands.extend a b) (Joined a b) := by
  unfold Demands.extend
  refine Every.step fun got h1 => Every.step fun relaxedGot h2 => Every.step fun ifuncs h3 => Every.step fun canonical h4 => Every.step fun imports h5 =>
    Every.step fun sites h6 => Every.step fun relaxed h7 => Every.step fun consumed h8 => ?_
  have h1 := appended x.got y.got _ h1
  have h2 : members relaxedGot = members a.gnu_relaxed_got ++ members b.gnu_relaxed_got := by
    have small := y.relaxedGot
    cases e : b.gnu_relaxed_got with
    | none => rw [e] at h2; simp only [ok.injEq] at h2; simp [h2,members]
    | some w => rw [e] at h2 small; exact optional x.relaxedGot small _ h2
  have h3 := appended x.ifuncs y.ifuncs _ h3
  have h4 : members canonical = members a.canonical_ifuncs ++ members b.canonical_ifuncs := by
    have small := y.canonical
    cases e : b.canonical_ifuncs with
    | none => rw [e] at h4; simp only [ok.injEq] at h4; simp [h4,members]
    | some w => rw [e] at h4 small; exact optional x.canonical small _ h4
  have h5 := appended x.imports y.imports _ h5
  have h6 := appended x.sites y.sites _ h6
  have h7 := appended x.relaxed y.relaxed _ h7
  have h8 : members consumed = members a.consumed_deferred ++ members b.consumed_deferred := by
    have small := y.consumed
    cases e : b.consumed_deferred with
    | none => rw [e] at h8; simp only [ok.injEq] at h8; simp [h8,members]
    | some w => rw [e] at h8 small; exact optional x.consumed small _ h8
  have small := y.hidden
  cases e : b.gnu_hidden_calls with
  | none => exact Every.value ⟨h1,h5,h3,h4,h7,h2,by simp [e,members],h6,h8,rfl⟩
  | some calls =>
    rw [e] at small
    simp only
    refine Every.step fun r go => ?_
    obtain ⟨v,back⟩ := r
    refine Every.step fun v2 go2 => Every.value ⟨h1,h5,h3,h4,h7,h2,?_,h6,h8,rfl⟩
    rw [e]
    exact optional x.hidden small (back v2) (by rw [go]; simp only [bind_ok,uncurry,go2])
/-- The result of a file has every note, in the order of first use. If `deferred` is set, all words of the GOT are ordinary addresses of globals. -/
structure Ended (d : Demands (σ := σ)) (globals : Nat) (s : ScanResult) : Prop where
  got : Same s.got.val d.got.val
  imports : Same s.imports.val d.imports.val
  ifuncs : Same s.ifunc_targets.val d.ifunc_targets.val
  canonical : Alike s.canonical_ifuncs d.canonical_ifuncs
  relaxed : Same s.relaxed_imports.val d.relaxed_imports.val
  relaxedGot : Alike s.gnu_relaxed_got d.gnu_relaxed_got
  hidden : Alike s.gnu_hidden_calls d.gnu_hidden_calls
  sites : s.absolute_sites = d.absolute
  consumed : s.consumed_deferred = d.consumed_deferred
  flags : (s.relaxable_got,s.narrow_got,s.has_auth_data,s.has_pc_relative_imports,s.notoc_plt,s.toc_base) =
    (d.relaxable_got,d.narrow_got,d.has_auth_data,d.has_pc_relative_imports,d.notoc_plt,d.toc_base)
  ordinary : s.deferred_global_addresses = true → ∀ e ∈ s.got.val, ∃ g : bald_input_types.GlobalId, e = .Addr (.Global g) ∧ g.val < globals

theorem finished (d : Demands (σ := σ)) (few : Half d.got.val) (n : Nat) : ∃ s, Demands.finish d = ok s ∧ Ended d n s ∧ s.deferred_global_addresses = false := by
  obtain ⟨s,run,h⟩ := deduped_same (r := ⟨d.gnu_hidden_calls,d.got,d.gnu_relaxed_got,false,d.relaxable_got,d.narrow_got,d.ifunc_targets,d.canonical_ifuncs,d.imports,d.absolute,
    d.has_auth_data,d.has_pc_relative_imports,0#u8,d.notoc_plt,d.toc_base,d.relaxed_imports,d.consumed_deferred⟩) few
  exact ⟨s,run,⟨h.got,h.imports,h.ifuncs,h.canonical,h.relaxed,h.relaxedGot,h.hidden,h.sites,h.consumed,h.flags,fun x => by rw [h.settled] at x; cases x⟩,h.settled⟩

/-- The key is an ordinary address of a global that exists. -/
private def simple (globals : Std.Usize) : GotEntry → Bool
  | .Addr (.Global g) => decide (g.val < globals.val)
  | _ => false

/-- The same if the repeats among ordinary addresses are left to the table of all files. -/
theorem finished_for_merge [ForeignCalls σ] (d : Demands (σ := σ)) (few : Half d.got.val) (globals : Std.Usize) :
    Every (Demands.finish_for_got_merge d globals) (Ended d globals.val) := by
  unfold Demands.finish_for_got_merge
  refine Every.step fun _ _ => Every.step fun later all_ => ?_
  have ordinary : later = true → ∀ e ∈ d.got.val, ∃ g : bald_input_types.GlobalId, e = .Addr (.Global g) ∧ g.val < globals.val := by
    rintro rfl e mem
    have test (e : GotEntry) : demands.Demands.finish_for_got_merge.closure.Insts.CoreOpsFunctionFnMutTupleShared0GotEntryBool.call_mut globals e = ok (simple globals e,globals) := by
      have wide (a : Std.U32) : (UScalar.cast .Usize a : Std.Usize).val = a.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by have := a.hBounds; have : a.val < 2^32 := this; scalar_tac)
      rcases e with (g|_)|_|_|_|_|_|_|_|_|_|_|_ <;>
        simp only [demands.Demands.finish_for_got_merge.closure.Insts.CoreOpsFunctionFnMutTupleShared0GotEntryBool.call_mut,simple]
      simp only [bald_input_types.GlobalId.index,lift,bind_ok,UScalar.lt_equiv,wide]
      by_cases a : g.val < globals.val <;> simp [a]
    split at all_
    · have every := core.slice.iter.IteratorSliceIter.all_eq demands.Demands.finish_for_got_merge.closure.Insts.CoreOpsFunctionFnMutTupleShared0GotEntryBool globals
        (simple globals) test (alloc.vec.Vec.deref d.got) 0
      simp only [core.slice.Slice.iter,bind_ok] at all_
      erw [every] at all_
      simp only [bind_ok,uncurry,ok.injEq,List.drop_zero] at all_
      have := List.all_eq_true.1 all_ e (by simpa [alloc.vec.Vec.deref] using mem)
      unfold simple at this
      split at this
      · exact ⟨_,rfl,by simpa using this⟩
      · cases this
    · simp at all_
  cases later with
  | false =>
    simp only [Bool.false_eq_true,ite_false,bind_ok,uncurry]
    obtain ⟨s,run,h,_⟩ := finished d few globals.val
    exact Every.known run (Every.value h)
  | true =>
    simp only [ite_true,core.mem.take,alloc.vec.Vec.Insts.CoreDefaultDefault,alloc.vec.Vec.Insts.CoreDefaultDefault.default,bind_ok,uncurry]
    obtain ⟨s,run,h,_⟩ := finished {d with got := alloc.vec.Vec.new GotEntry} (by simp [Half]) globals.val
    exact Every.known run (Every.value ⟨.refl _,h.imports,h.ifuncs,h.canonical,h.relaxed,h.relaxedGot,h.hidden,h.sites,h.consumed,h.flags,fun _ => ordinary rfl⟩)

#print axioms extended
#print axioms finished
#print axioms finished_for_merge
end ScanRepeats
