import MutWalk
import LoopRounds
import MachoKnown

/-! Bald fills in its tables of known addresses with the truth. -/
open Aeneas Aeneas.Std Result bald_macho_reloc bald_macho_reloc_target
open bald_macho_known_addresses (KnownAddresses moved_to find_moves find_address find_moves_loop UNKNOWN)
namespace MachoKnownTables
open MachoTargets MachoKnown
set_option linter.unusedSimpArgs false

abbrev Place := bald_macho_core.Placement
abbrev Out := bald_macho_core.OutSec

/-- `m` is how far the section `s` moves to `p`. -/
def Moves (outs : List Out) (s : Sect) (p : Place) (m : Std.U64) : Prop :=
  ∃ out a, outs[p.out_sec.val]? = some out ∧ a.val = out.addr.val + p.offset.val ∧ a.val < 2^62 ∧ m = core.num.U64.wrapping_sub a s.addr

/-- Each place lies in the output. -/
def Room (outs : List Out) (places : List (Option Place)) : Prop :=
  ∀ p, some p ∈ places → ∃ out, outs[p.out_sec.val]? = some out ∧ out.addr.val + p.offset.val < 2^62

/-- A cell of a row afterwards: as it was, or how far its section moved. -/
def Cell (outs : List Out) (row : List Std.U64) (sections : List Sect) (places : List (Option Place)) (i : Nat) (m : Std.U64) : Prop :=
  row[i]? = some m ∨ ∃ s p, sections[i]? = some s ∧ places[i]? = some (some p) ∧ Moves outs s p m

private theorem same {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := ParseRun.same h

theorem loops {outs : Slice Out} {row : Slice Std.U64} {sections : Slice Sect} {places : Slice (Option Place)} (room : Room outs.val places.val) :
    ∀ (n : Nat) (it : core.slice.iter.IterMut Std.U64) back (done : List Std.U64), n = row.val.length - done.length →
      MutWalk.Walk row it back done → (∀ i m, done[i]? = some m → Cell outs.val row.val sections.val places.val i m) → done.length ≤ row.val.length →
      ∃ im, find_moves_loop it back outs ⟨sections,done.length⟩ ⟨places,done.length⟩ = ok im ∧ im.slice.val.length = row.val.length ∧
        ∀ i m, im.slice.val[i]? = some m → Cell outs.val row.val sections.val places.val i m := by
  intro n
  induction n with
  | zero =>
    intro it back done left walk held short
    obtain ⟨o,it',put,next⟩ : ∃ o it' put, core.slice.iter.IteratorIterMut.next it = ok (o,it',put) := by
      unfold core.slice.iter.IteratorIterMut.next; split <;> exact ⟨_,_,_,rfl⟩
    rcases MutWalk.next_ok walk next with ⟨rfl,past,is⟩ | ⟨x,_,at_,_⟩
    · refine ⟨back (put it' none),?_,by rw [is]; simp; omega,fun i m h => ?_⟩
      · unfold find_moves_loop
        exact LoopRounds.last (by simp only [bald_macho_known_addresses.find_moves_loop.body,uncurry,next,bind_ok])
      · rw [is,List.drop_eq_nil_of_le past,List.append_nil] at h; exact held i m h
    · have := (List.getElem?_eq_some_iff.mp at_).1; omega
  | succ n ih =>
    intro it back done left walk held short
    obtain ⟨o,it',put,next⟩ : ∃ o it' put, core.slice.iter.IteratorIterMut.next it = ok (o,it',put) := by
      unfold core.slice.iter.IteratorIterMut.next; split <;> exact ⟨_,_,_,rfl⟩
    rcases MutWalk.next_ok walk next with ⟨rfl,past,is⟩ | ⟨x,rfl,at_,on⟩
    · omega
    -- What is left keeps its cells.
    have rest : (back (put it' (some x))).slice.val = done ++ row.val.drop done.length := by
      have tail := (on x).puts it' (by rw [(on x).slice])
      rw [(on x).slice] at tail
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      rw [List.drop_eq_getElem_cons lt,show row.val[done.length] = x from (List.getElem?_eq_some_iff.mp at_).2]
      simpa using tail
    have ends (h : bald_macho_known_addresses.find_moves_loop.body outs it back ⟨sections,done.length⟩ ⟨places,done.length⟩ =
        ok (.done (back (put it' (some x))))) : ∃ im, find_moves_loop it back outs ⟨sections,done.length⟩ ⟨places,done.length⟩ = ok im ∧
        im.slice.val.length = row.val.length ∧ ∀ i m, im.slice.val[i]? = some m → Cell outs.val row.val sections.val places.val i m := by
      refine ⟨_,LoopRounds.last h,by rw [rest]; simp; omega,fun i m h => ?_⟩
      rw [rest] at h
      by_cases before : i < done.length
      · exact held i m (by rwa [List.getElem?_append_left before] at h)
      · rw [List.getElem?_append_right (by omega),List.getElem?_drop] at h
        exact .inl (by rwa [show done.length + (i - done.length) = i by omega] at h)
    have goes {m : Std.U64} (cell : Cell outs.val row.val sections.val places.val done.length m)
        (h : bald_macho_known_addresses.find_moves_loop.body outs it back ⟨sections,done.length⟩ ⟨places,done.length⟩ =
          ok (.cont (it',fun im => back (put im (some m)),⟨sections,done.length+1⟩,⟨places,done.length+1⟩))) :
        ∃ im, find_moves_loop it back outs ⟨sections,done.length⟩ ⟨places,done.length⟩ = ok im ∧ im.slice.val.length = row.val.length ∧
          ∀ i m, im.slice.val[i]? = some m → Cell outs.val row.val sections.val places.val i m := by
      have lt := (List.getElem?_eq_some_iff.mp at_).1
      have := ih it' _ (done ++ [m]) (by simp; omega) (on m) (fun i z h => by
        by_cases before : i < done.length
        · exact held i z (by rwa [List.getElem?_append_left before] at h)
        · have : i = done.length := by
            have := (List.getElem?_eq_some_iff.mp h).1
            simp at this; omega
          subst this
          simp at h; subst h; exact cell) (by simp; omega)
      simp only [List.length_append,List.length_singleton] at this
      obtain ⟨im,run,rest⟩ := this
      refine ⟨im,?_,rest⟩
      unfold find_moves_loop at run ⊢
      rw [LoopRounds.more h]; exact run
    cases a : sections.val.drop done.length with
    | nil => exact ends (by simp only [bald_macho_known_addresses.find_moves_loop.body,uncurry,next,LoopRounds.noItem _ _ a,bind_ok])
    | cons s _ =>
      have sect : sections.val[done.length]? = some s := by rw [← Nat.add_zero done.length,← List.getElem?_drop,a]; rfl
      cases b : places.val.drop done.length with
      | nil => exact ends (by simp only [bald_macho_known_addresses.find_moves_loop.body,uncurry,next,(LoopRounds.item _ _ _ _ a).1,LoopRounds.noItem _ _ b,bind_ok])
      | cons p _ =>
        have place : places.val[done.length]? = some p := by rw [← Nat.add_zero done.length,← List.getElem?_drop,b]; rfl
        obtain ⟨items,_,mem⟩ := LoopRounds.item _ _ _ _ b
        cases p with
        | none =>
          exact goes (.inl at_) (by simp only [bald_macho_known_addresses.find_moves_loop.body,uncurry,next,(LoopRounds.item _ _ _ _ a).1,items,bind_ok])
        | some p =>
          obtain ⟨t,kind⟩ : ∃ t, bald_macho_input.MachoSection.sect_type s = ok t := by
            simp only [bald_macho_input.MachoSection.sect_type]; exact ⟨_,rfl⟩
          by_cases local_ : (t != bald_macho_types.S_THREAD_LOCAL_VARIABLES) = true
          · obtain ⟨out,there,fits⟩ := room p mem
            obtain ⟨z,sum,sum',vz⟩ := Straight.plus64 out.addr p.offset (by
              have : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,U64.numBits]
              omega)
            refine goes (.inr ⟨s,p,sect,place,out,z,there,vz,by omega,rfl⟩) ?_
            simp only [bald_macho_known_addresses.find_moves_loop.body,uncurry,next,(LoopRounds.item _ _ _ _ a).1,items,bind_ok,kind,local_,ite_true,
              bald_macho_ids.OutputSectionId.index,at_slice (i := UScalar.cast .Usize p.out_sec) (by rw [wide]; exact there),sum,sum',lift]
          · exact goes (.inl at_) (by simp only [bald_macho_known_addresses.find_moves_loop.body,uncurry,next,(LoopRounds.item _ _ _ _ a).1,items,bind_ok,kind,
              local_,Bool.false_eq_true,ite_false])

/-- Bald writes how far the sections of an object moved, and nothing else. -/
theorem moves_are {outs : Slice Out} {row : Slice Std.U64} {sections : Slice Sect} {places : Slice (Option Place)} (room : Room outs.val places.val) :
    ∃ r, find_moves row sections places outs = ok r ∧ r.val.length = row.val.length ∧
      ∀ i m, r.val[i]? = some m → Cell outs.val row.val sections.val places.val i m := by
  obtain ⟨im,run,rest⟩ := loops (sections := sections) room _ ⟨row,0⟩ (fun im => im) [] rfl (MutWalk.starts row) (by simp) (Nat.zero_le _)
  refine ⟨im.slice,?_,rest⟩
  simp only [find_moves,core.slice.Slice.iter_mut,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.slice.Slice.iter,bind_ok]
  simp only [List.length_nil] at run
  simp only [uncurry,run,bind_ok]

/-- What Bald's threads leave: a row for each object, and a cell for each name, by the two functions. A cell without either does not know. -/
structure Filled (K : KnownAddresses) (T : RelocTargetContext) (locals : Slice (core.ops.range.Range Std.U64)) : Prop where
  row : ∀ (o : bald_macho_ids.ObjectId) x, T.objects.val[o.val]? = some x → ∃ (new r : Slice Std.U64) (places : Slice (Option Place)),
    (∀ m ∈ new.val, m = UNKNOWN) ∧ bald_ragged_table.RaggedTable.get T.placements.entries (UScalar.cast .Usize o) = ok (some places) ∧
      find_moves new (alloc.vec.Vec.deref x.sections) places T.out_secs = ok r ∧
      bald_ragged_table.RaggedTable.get K.atoms (UScalar.cast .Usize o) = ok (some r)
  past : ∀ o : bald_macho_ids.ObjectId, T.objects.val[o.val]? = none → bald_ragged_table.RaggedTable.get K.atoms (UScalar.cast .Usize o) = ok none
  tag : ∀ (id : bald_macho_names.NameId) (a : Std.U64), (K.names.val : List Std.U64)[id.val]? = some a → a ≠ UNKNOWN →
    ∃ d, lookup T id = some d ∧ find_address K.atoms locals d = ok a

/-- What the rows rely on: each place lies in the output, and a definition lies in its section. -/
structure Lies (T : RelocTargetContext) : Prop where
  room : ∀ (o : bald_macho_ids.ObjectId) places, bald_ragged_table.RaggedTable.get T.placements.entries (UScalar.cast .Usize o) = ok (some places) →
    Room T.out_secs.val places.val
  home : ∀ id o k v, lookup T id = some (.Section o k v) → ∃ s, Has T o.val k.val s ∧ s.addr.val ≤ v.val ∧ v.val < 2^62

variable {K : KnownAddresses} {T : RelocTargetContext} {locals : Slice (core.ops.range.Range Std.U64)}

theorem unknown_is : UNKNOWN = core.num.U64.MAX := by unfold UNKNOWN; rfl

theorem moved_total (filled : Filled K T locals) (o k v) : ∃ a, moved_to K.atoms o k v = ok a := by
  cases x : T.objects.val[o.val]? with
  | none =>
    simp only [moved_to,bald_macho_ids.ObjectId.index,bind_ok,filled.past o x,core.option.Try.branch]
    exact ⟨_,rfl⟩
  | some y =>
    obtain ⟨new,r,places,_,_,_,got⟩ := filled.row o y x
    simp only [moved_to,bald_macho_ids.ObjectId.index,bind_ok,got,core.option.Try.branch,bald_macho_ids.InputSectionId.index,
      core.slice.Slice.get,core.slice.index.Usize.get]
    cases r[(UScalar.cast .Usize k : Std.Usize)]? with
    | none => simp only [bind_ok]; exact ⟨_,rfl⟩
    | some m => simp only [bind_ok,lift]; split <;> exact ⟨_,rfl⟩

theorem moved_is (filled : Filled K T locals) (lies : Lies T) {o k s v u} (has : Has T o.val k.val s) (low : s.addr.val ≤ v.val) (small : v.val < 2^62)
    (run : moved_to K.atoms o k v = ok (some u)) : Put T (.Section o k v) u.val := by
  obtain ⟨x,obj,sect⟩ := has
  obtain ⟨new,r,places,blank,there,made,got⟩ := filled.row o x obj
  obtain ⟨r',made',_,cells⟩ := moves_are (row := new) (sections := alloc.vec.Vec.deref x.sections) (lies.room o places there)
  obtain rfl := same (made.symm.trans made')
  simp only [moved_to,bald_macho_ids.ObjectId.index,bind_ok,got,core.option.Try.branch,bald_macho_ids.InputSectionId.index,
    core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,wide] at run
  cases cell : r.val[k.val]? with
  | none => rw [cell] at run; simp [core.option.FromResidual.from_residual] at run
  | some m =>
    rw [cell] at run
    simp only [bind_ok] at run
    split at run
    · simp at run
    · rename_i known
      have is : core.num.U64.wrapping_add m v = u := by simpa [lift] using run
      rcases cells k.val m cell with old | ⟨s',p,sect',place,out,a,at_,va,fits,moves⟩
      · exact absurd (blank m (List.mem_of_getElem? old)) known
      · obtain rfl : s' = s := by
          rw [show (alloc.vec.Vec.deref x.sections).val = x.sections.val by simp [alloc.vec.Vec.deref],sect] at sect'
          exact (Option.some.inj sect').symm
        refine ⟨s',a.val,⟨x,obj,sect⟩,⟨p,out,?_,at_,va,fits⟩,low,small,?_⟩
        · simp only [bald_macho_core.MachoPlacements.get,bald_macho_ids.AtomId.impl.object,bald_macho_ids.AtomId.impl.section,
            bald_macho_ids.ObjectId.index,bald_macho_ids.InputSectionId.index,bind_ok,there,core.option.Try.branch,core.slice.Slice.get,
            core.slice.index.Usize.get,Slice.getElem?_Usize_eq,wide,place,core.option.Option.copied,core.option.OptionOption.flatten]
          rfl
        · rw [← is,moves]
          have one := UScalar.wrapping_add_val_eq (core.num.U64.wrapping_sub a s'.addr) v
          have two := UScalar.wrapping_sub_val_eq a s'.addr
          simp only [UScalar.size_def] at one two
          change (core.num.U64.wrapping_add _ _).val = _
          rw [show (core.num.U64.wrapping_add (core.num.U64.wrapping_sub a s'.addr) v).val = _ from one,
            show (core.num.U64.wrapping_sub a s'.addr).val = _ from two]
          change (_ % 2^64 + _) % 2^64 = _
          have : s'.addr.val < 2^64 := s'.addr.bv.isLt
          change ((a.val + (2^64 - s'.addr.val)) % 2^64 + v.val) % 2^64 = _
          omega

/-- So the tables tell the truth. -/
theorem tells (filled : Filled K T locals) (lies : Lies T) : Tells K T where
  moved _ _ _ _ _ has low small run := moved_is filled lies has low small run
  moves := moved_total filled
  named id := by
    simp only [KnownAddresses.name,bald_macho_names.NameId.index,bind_ok,core.slice.Slice.get,core.slice.index.Usize.get]
    cases (alloc.vec.Vec.deref K.names)[(UScalar.cast .Usize id : Std.Usize)]? with
    | none => simp only [core.option.Option.map,core.option.Option.filter,bind_ok]; exact ⟨_,rfl⟩
    | some a =>
      simp only [bind_ok,core.option.Option.map,core.option.Option.filter,core.sync.atomic.AtomicU64Align8U64.load,
        bald_macho_known_addresses.KnownAddresses.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1AtomicU64Align8U64U64.call_once,
        bald_macho_known_addresses.KnownAddresses.name.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once]
      exact ⟨if ((a : Std.U64) != UNKNOWN) = true then some a else none,by simp⟩
  names id u run := by
    have cell : (K.names.val : List Std.U64)[id.val]? = some u ∧ u ≠ UNKNOWN := by
      simp only [KnownAddresses.name,bald_macho_names.NameId.index,bind_ok,core.slice.Slice.get,core.slice.index.Usize.get,
        Slice.getElem?_Usize_eq,wide,show (alloc.vec.Vec.deref K.names).val = K.names.val by simp [alloc.vec.Vec.deref]] at run
      cases at_ : K.names.val[id.val]? with
      | none => rw [at_] at run; simp [core.option.Option.map,core.option.Option.filter] at run
      | some a =>
        rw [at_] at run
        simp only [bind_ok,core.option.Option.map,core.option.Option.filter,core.sync.atomic.AtomicU64Align8U64.load,
          bald_macho_known_addresses.KnownAddresses.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1AtomicU64Align8U64U64.call_once,
          bald_macho_known_addresses.KnownAddresses.name.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared1U64Bool.call_once] at run
        by_cases no : a = UNKNOWN
        · simp [no] at run
        · have : a = u := (by simpa using run : _ ∧ a = u).2
          exact ⟨by rw [this],this ▸ no⟩
    obtain ⟨d,found,run⟩ := filled.tag id u cell.1 cell.2
    refine ⟨d,found,?_⟩
    cases d with
    | «Section» o k v =>
      obtain ⟨s,has,low,small⟩ := lies.home id o k v found
      obtain ⟨a,moved⟩ := moved_total filled o k v
      simp only [find_address,moved,bind_ok] at run
      cases a with
      | none => exact absurd (by simpa [core.option.Option.unwrap_or] using (same run).symm) cell.2
      | some a =>
        have : a = u := by simpa [core.option.Option.unwrap_or] using run
        exact moved_is filled lies has low small (this ▸ moved)
    | Common a =>
      simp only [find_address,core.slice.Slice.iter,bind_ok] at run
      obtain ⟨⟨b,_⟩,_,run⟩ := ParseRun.bind_ok.mp run
      cases b with
      | true => exact absurd (by simpa using (same run).symm) cell.2
      | false => exact congrArg UScalar.val (by simpa using (same run).symm)
    | Absolute a => exact congrArg UScalar.val (by simpa [find_address] using run.symm)

#print axioms moves_are
#print axioms tells

end MachoKnownTables
