import ElfReplacePlan
import ParseRun
import RangeSteps
import ReplacedRooms
import ScanOn
import YieldLoop

/-! The places of the sections of an object that a patch lays out again: `place_all` gives them one after the other. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_plan
open PartialLoop (Gives)
open ReplacedRooms (Span Apart Within Land State Claims Lays)
namespace ObjectPlaces
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]
abbrev Taken (σ : Type) [Foreign σ] := bald_elf_replace_spans.Taken (σ := σ)
abbrev Own (σ : Type) [Foreign σ] := bald_elf_replace_spans.Own (σ := σ)
abbrev Pin := bald_elf_replace_copies.entry.Pinned
abbrev Cursor := bald_elf_replace_spans.cursor.Cursor
abbrev Sec := bald_elf_replace_elf.Section
abbrev Relaid (σ : Type) [Foreign σ] := bald_elf_replace_arrays.Relaid (σ := σ)
abbrev Map := std.collections.hash.map.HashMap Std.Usize Std.U64

/-- The section is thread-local data. The template has its place. -/
def ThreadLocal (c : Sec) : Prop := c.flags &&& 1024#u64 ≠ 0#u64

/-- What is known of section `i` once it was looked at. -/
def Known (site : Site (σ := σ)) (claimed : Sec → Std.U64 → Prop) (d : Placed) (i : Nat) : Prop :=
  ∀ c, site.object.elf.sections.val[i]? = some c → d.live.val[i]? = some true → ∃ a, d.address.val[i]? = some (some a) ∧
    ((∃ n ∈ d.verify.val, n.val = i) ∨ ThreadLocal c ∨ claimed c a)

/-- Only the row of section `i` changed. -/
structure Else (i : Nat) (d e : Placed) : Prop where
  live : ∀ j, j ≠ i → e.live.val[j]? = d.live.val[j]?
  address : ∀ j, j ≠ i → e.address.val[j]? = d.address.val[j]?
  verify : ∀ n ∈ d.verify.val, n ∈ e.verify.val

theorem Else.refl (i : Nat) (d : Placed) : Else i d d := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ h => h⟩

theorem got_slice {α : Type} {v : Slice α} {i : Std.Usize} : Gives (Slice.index_usize v i) fun x => v.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    obtain rfl := ParseRun.same ran
    simpa using eq

theorem set_here {α : Type} {l : List α} {i : Nat} {x : α} (y : α) (h : l[i]? = some x) : (l.set i y)[i]? = some y := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  simp [lt]
theorem set_there {α : Type} (l : List α) {i j : Nat} (y : α) (h : j ≠ i) : (l.set i y)[j]? = l[j]? := by
  simp [List.getElem?_set,h.symm]

/-- The arrays and the results for earlier objects are the same. -/
def Keeps (after before : Plan (σ := σ)) : Prop := after.arrays = before.arrays ∧ after.objects = before.objects

theorem given_known (par : bald_par.Par) (i : Std.Usize) (site : Site (σ := σ)) (d : Placed) (plan : Plan (σ := σ)) :
    Gives (given par i site d plan) fun r => ∀ b, r.1 = .Ok b → Keeps r.2.2 plan ∧ Else i.val d r.2.1 ∧
      match b with
      | true => Known site (fun _ _ => False) r.2.1 i.val
      | false => r.2.1 = d ∧ d.live.val[i.val]? = some true := by
  unfold given
  refine Gives.step fun o _ => Gives.step fun o1 _ => ?_
  cases o1 with
  | some at_ =>
    refine Gives.step fun a _ => Gives.step fun ⟨x,back⟩ h => Gives.step fun ⟨y,back1⟩ h1 => Gives.ret ?_
    obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
    obtain ⟨here1,set1⟩ := PartialLoop.got_mut _ h1
    rintro b ⟨rfl⟩
    refine ⟨⟨rfl,rfl⟩,⟨fun j ne => ?_,fun j ne => ?_,fun _ h => h⟩,fun c _ live => ?_⟩
    · simp only [set1]; exact set_there _ _ ne
    · simp only [set]; exact set_there _ _ ne
    · simp only [set1] at live here1; rw [set_here _ here1] at live; cases live
  | none =>
  refine Gives.step fun o2 _ => Gives.step fun o3 _ => ?_
  cases o3 with
  | some at_ =>
    refine Gives.step fun ⟨x,back⟩ h => Gives.step fun ⟨y,back1⟩ h1 => Gives.step fun v push => Gives.ret ?_
    obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
    obtain ⟨here1,set1⟩ := PartialLoop.got_mut _ h1
    have push := PartialLoop.pushed _ push
    rintro b ⟨rfl⟩
    refine ⟨⟨rfl,rfl⟩,⟨fun j ne => ?_,fun j ne => ?_,fun n h => by simp only [push]; exact List.mem_append_left _ h⟩,fun c _ live => ?_⟩
    · simp only [set1]; exact set_there _ _ ne
    · simp only [set]; exact set_there _ _ ne
    · exact ⟨at_,by simp only [set]; exact set_here _ here,.inl ⟨i,by simp [push],rfl⟩⟩
  | none =>
  refine Gives.step fun live h => ?_
  have here := PartialLoop.got _ h
  cases live with
  | false =>
    refine Gives.ret ?_
    rintro b ⟨rfl⟩
    exact ⟨⟨rfl,rfl⟩,.refl _ _,fun c _ live => by rw [here] at live; cases live⟩
  | true =>
  refine Gives.step fun b1 _ => ?_
  cases b1 with
  | true =>
    refine Gives.step fun ⟨x,back⟩ h => Gives.ret ?_
    obtain ⟨here1,set⟩ := PartialLoop.got_mut _ h
    rintro b ⟨rfl⟩
    refine ⟨⟨rfl,rfl⟩,⟨fun j ne => ?_,fun _ _ => rfl,fun _ h => h⟩,fun c _ live => ?_⟩
    · simp only [set]; exact set_there _ _ ne
    · simp only [set] at live; rw [set_here _ here1] at live; cases live
  | false =>
  refine Gives.step fun c h => Gives.step fun flag tls => Gives.step fun i2 h2 => ?_
  have section_ := PartialLoop.got _ h
  obtain rfl : 1024#u64 = flag := ParseRun.same (by rw [← tls]; unfold bald_elf_types.SHF_TLS; rfl)
  obtain rfl := ParseRun.same h2
  show Gives (if (c.flags &&& 1024#u64 != 0#u64) = true then _ else _) _
  split
  · rename_i tls
    dsimp only
    split
    · exact Gives.step fun _ _ => Gives.ret (by rintro b ⟨⟩)
    · refine Gives.step fun placed _ => Gives.step fun i3 _ => Gives.step fun ⟨x,back⟩ h => Gives.ret ?_
      obtain ⟨here1,set⟩ := PartialLoop.got_mut _ h
      rintro b ⟨rfl⟩
      refine ⟨⟨rfl,rfl⟩,⟨fun _ _ => rfl,fun j ne => ?_,fun _ h => h⟩,fun c' is _ => ?_⟩
      · simp only [set]; exact set_there _ _ ne
      · obtain rfl : c = c' := by rw [section_] at is; simpa using is
        exact ⟨i3,by simp only [set]; exact set_here _ here1,.inr (.inl (by simpa [ThreadLocal] using tls))⟩
  · refine Gives.ret ?_
    rintro b ⟨rfl⟩
    exact ⟨⟨rfl,rfl⟩,.refl _ _,rfl,here⟩

/-- The place `a` means something to section `i`: the array it is in was laid out again and gives it that place, it is unchanged and
was there, or it is one of an array's entries, in turn. -/
def Goes (site : Site (σ := σ)) (arrays : Slice (Relaid σ)) (i : Std.Usize) (a : Std.U64) : Prop :=
  bald_elf_replace_arrays.placed arrays site.k i = ok (some a) ∨
    (∃ was : Map, site.old.was = some was ∧ std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket _) core.cmp.EqUsize was i = ok (some a)) ∨
      (a,i) ∈ site.arrays.val

def span (a n : Std.U64) : Span := ⟨a.val,a.val + n.val⟩

/-- All bytes of section `i` at `a` are claimed, and `a` is at its alignment if the patch chose it. -/
def Claimed (site : Site (σ := σ)) (arrays : Slice (Relaid σ)) (claimed : List Span) (i : Nat) (c : Sec) (a : Std.U64) : Prop :=
  span a c.size ∈ claimed ∧ (max c.align.val 1 ∣ a.val ∨ ∃ n : Std.Usize, n.val = i ∧ Goes site arrays n a)

theorem ordered_known (i : Std.Usize) (c : Sec) (called : Slice Std.U8) (site : Site (σ := σ)) (d : Placed) (plan : Plan (σ := σ))
    (taken : Taken σ) : Gives (ordered (i,c,called) site d plan taken) fun r => ∀ b, r.1 = .Ok b →
      match b with
      | true => ∃ a x, r.2.1.live = d.live ∧ d.address.val[i.val]? = some x ∧ r.2.1.address.val = d.address.val.set i.val (some a) ∧
          ((Goes site (alloc.vec.Vec.deref plan.arrays) i a ∧ bald_elf_replace_spans.Taken.push taken (a,c.size) = ok r.2.2 ∧ r.2.1.verify = d.verify) ∨
            (r.2.2 = taken ∧ i ∈ r.2.1.verify.val ∧ ∀ n ∈ d.verify.val, n ∈ r.2.1.verify.val))
      | false => r.2.1 = d ∧ r.2.2 = taken := by
  unfold ordered
  refine Gives.step fun pi _ => ?_
  dsimp only
  split
  split
  · exact Gives.step fun _ _ => Gives.ret (by rintro b ⟨⟩)
  all_goals
    refine Gives.step fun identifier _ => Gives.step fun arrayed _ => Gives.step fun o as_ => Gives.step fun o1 looked =>
      Gives.step fun was copied => Gives.step fun _ _ => Gives.step fun stays _ => ?_
    obtain rfl := ParseRun.same as_
    obtain rfl := ParseRun.same copied
    cases stays with
    | some a =>
      -- The place is also that of the sections that were folded into this one.
      refine Gives.step fun ⟨x,back⟩ h => Gives.step fun v push => Gives.ret ?_
      obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
      have push := PartialLoop.pushed _ push
      rintro b ⟨rfl⟩
      exact ⟨a,x,rfl,here,by simp only; exact set _,.inr ⟨rfl,by simp [push],fun n h => by simp only [push]; exact List.mem_append_left _ h⟩⟩
    | none =>
    refine Gives.step fun named _ => Gives.step fun relaid again => Gives.step fun o2 kept => Gives.step fun o3 either => ?_
    obtain rfl := ParseRun.same either
    cases found : relaid.or o2 with
    | some a =>
      refine Gives.step fun ⟨x,back⟩ h => Gives.step fun t push => Gives.ret ?_
      obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
      have goes : Goes site (alloc.vec.Vec.deref plan.arrays) i a := by
        cases relaid with
        | some w => obtain rfl : w = a := by simpa using found
                    exact .inl again
        | none =>
          obtain rfl : o2 = some a := by simpa using found
          cases is : site.old.was with
          | none => 
            rw [is] at looked
            obtain rfl := ParseRun.same looked
            cases ParseRun.same kept
          | some was =>
            rw [is] at looked
            cases o1 with
            | none => cases ParseRun.same kept
            | some w =>
              obtain ⟨keep,_,h⟩ := PartialLoop.bound kept
              have h := ParseRun.same h
              cases keep <;> simp at h
              obtain rfl := h
              exact .inr (.inl ⟨was,is,looked⟩)
      rintro b ⟨rfl⟩
      exact ⟨a,x,rfl,here,by simp only; exact set _,.inl ⟨goes,push,rfl⟩⟩
    | none =>
      refine Gives.step fun it start => Gives.step fun ⟨o4,_⟩ find => ?_
      obtain rfl := ParseRun.same start
      obtain ⟨j,known⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter _)
        ordered.closure_4.Insts.CoreOpsFunctionFnMutTupleShared10Shared8PairU64UsizeBool i (fun p => decide (p.2 = i))
        (IteratorStream.slice site.arrays) (fun _ _ => rfl)
      obtain ⟨rfl,_⟩ := Prod.mk.inj (ParseRun.same (find.symm.trans known))
      cases is : site.arrays.val.find? fun p => decide (p.2 = i) with
      | some p =>
        obtain ⟨a,n⟩ := p
        obtain rfl : n = i := by simpa using List.find?_some is
        refine Gives.step fun ⟨x,back⟩ h => Gives.step fun t push => Gives.ret ?_
        obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
        rintro b ⟨rfl⟩
        exact ⟨a,x,rfl,here,by simp only; exact set _,.inl ⟨.inr (.inr (List.mem_of_find?_eq_some is)),push,rfl⟩⟩
      | none =>
        refine Gives.step fun b _ => ?_
        split
        · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by rintro b ⟨⟩)
        split
        · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by rintro b ⟨⟩)
        refine Gives.step fun _ _ => Gives.step fun _ _ => ?_
        split
        · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ _ => Gives.ret (by rintro b ⟨⟩)
        · exact Gives.ret (by rintro b ⟨rfl⟩; exact ⟨rfl,rfl⟩)

/-- The unused end of a segment. -/
def rest (c : Cursor) : Span := ⟨c.next.val,c.end.val⟩

variable {F H : Type} (once : core.ops.function.FnOnce F Unit (Own σ)) (inst : core.ops.function.Fn H (Std.U64 × Std.U64) Bool)

/-- What the functions called here promise, for some meaning of what they keep: the ranges in a `Taken`, and the free places in an `Own`.
Each is proved of the shipped Rust, with that meaning (`TakenSpans.Good`, `Settled.Good`), in the theorem named with it. That a
`LazyCell` gives what its function returns is assumed. -/
structure Rests (held : H) (land : Land) where
  has : Taken σ → List (Std.U64 × Std.U64) → Prop
  rooms : Own σ → List Span → Prop
  cell : core.cell.lazy.LazyCell (Own σ) F → List Span → Prop
  /-- `Settled.pushed`. -/
  push {t l} (h : has t l) (r : Std.U64 × Std.U64) : Gives (bald_elf_replace_spans.Taken.push t r) fun t' => has t' (l ++ [r])
  /-- `StaysPut.stays_known` and `TakenSpans.meets_exact`. -/
  stays {t l} (h : has t l) (pins : Slice (Std.U64 × Pin)) (c : Sec) (segments : Slice bald_elf_replace_elf.Segment) :
    Gives (bald_elf_replace_own.stays (core.ops.function.FnShared inst) pins c segments held t) fun o => ∀ b, o = some b →
      (∃ p ∈ pins.val, b.val ≤ p.2.address.val ∧ p.2.address.val ≤ b.val + c.size.val) ∧ max c.align.val 1 ∣ b.val ∧
        inst.call held (b,c.size) = ok true ∧ ∀ r ∈ l, Apart (span b c.size) (span r.1 r.2)
  /-- `LeftJumps.jumps_known` and `TakenSpans.meets_exact`. -/
  jumps {t l} (h : has t l) {M : Type} (test : core.ops.function.Fn M (Std.U64 × Pin) Bool) (pins : Slice (Std.U64 × Pin))
      (base size : Std.U64) (may : M) (some_ : 0 < size.val) :
    Gives (bald_elf_replace_own.jumps test pins (base,size) may t) fun r =>
      (∀ j ∈ r.1.val, (∃ p ∈ pins.val, j.1 = p.2.address ∧ size.val ≤ p.2.room.val) ∧ ∀ r ∈ l, Apart (span j.1 size) (span r.1 r.2)) ∧
        r.1.val.Pairwise fun a b => Apart (span a.1 size) (span b.1 size)
  /-- `Settled.settled`. -/
  settle {own : Own σ} {t l} {s : State} (h : has t l) (free : rooms own s.free) (kinds : Slice Std.Usize) (size align : Std.U64)
      (end_ : Cursor) (valid : end_.next ≤ end_.end) (before after : List Span) (unused : s.unused = before ++ rest end_ :: after) :
    Gives (bald_elf_replace_spans.Own.settle own kinds (size,align) end_ t) fun r => ∀ p, r.1 = .Ok p → max align.val 1 ∣ p.val ∧
      ∃ s' : State, Claims land s (span p size) s' ∧ s'.object = s.object ∧ s'.next = s.next ∧ s'.claimed = span p size :: s.claimed ∧
        rooms r.2.1 s'.free ∧ s'.unused = before ++ rest r.2.2.1 :: after ∧ r.2.2.1.next ≤ r.2.2.1.end ∧
        (has r.2.2.2 (l ++ [(p,size)]) ∨ has r.2.2.2 l ∧ ∃ x ∈ s.unused, Within (span p size) x)
  lazy {c free} (h : cell c free) : Gives (core.cell.lazy.LazyCell.Insts.CoreOpsDerefDerefMut.deref_mut once c) fun r =>
    rooms r.1 free ∧ ∀ o free', rooms o free' → cell (r.2 o) free'

/-- What the places of one object need of `land`, which says where everything is. -/
structure Fits (land : Land) (site : Site (σ := σ)) (held : H) (arrays : Slice (Relaid σ)) : Prop where
  /-- An old range that has a name's address and all of the bytes asked about is among those with names. -/
  named : ∀ (i : Nat) (pins : alloc.vec.Vec (Std.U64 × Pin)), site.pinned_in.val[i]? = some pins → ∀ p ∈ pins.val, ∀ a n : Std.U64, inst.call held (a,n) = ok true →
    a.val ≤ p.2.address.val → p.2.address.val ≤ a.val + n.val → ∃ r ∈ land.named, Within (span a n) r
  /-- So are the bytes for a jump at the address of a name that is alone there. -/
  room : ∀ (i : Nat) (pins : alloc.vec.Vec (Std.U64 × Pin)), site.pinned_in.val[i]? = some pins → ∀ p ∈ pins.val, p.2.shared = false →
    site.thunk.val ≤ p.2.room.val → ∃ r ∈ land.named, Within (span p.2.address site.thunk) r
  /-- The places that mean something are the fixed ones. -/
  fixed : ∀ (i : Std.Usize) c a, site.object.elf.sections.val[i.val]? = some c → Goes site arrays i a →
    land.fixed site.k.val i.val = some (span a c.size)
  /-- A jump has bytes. -/
  jump : 0 < site.thunk.val

theorem keep_known {held : H} {land : Land} (R : Rests once inst held land) (i : Std.Usize) (shared : Bool) (c : Sec) (site : Site (σ := σ))
    (d : Placed) {t : Taken σ} {l} (has : R.has t l) (pins : alloc.vec.Vec (Std.U64 × Pin)) (are : site.pinned_in.val[i.val]? = some pins) :
    Gives (keep inst (i,shared) c site d t held) fun r => r.2.1.live = d.live ∧
      match r.1 with
      | true => ∃ a x, d.address.val[i.val]? = some x ∧ r.2.1.address.val = d.address.val.set i.val (some a) ∧ (∀ n ∈ d.verify.val, n ∈ r.2.1.verify.val) ∧
          (i ∈ r.2.1.verify.val ∧ r.2.2 = t ∨ R.has r.2.2 (l ++ [(a,c.size)]) ∧ max c.align.val 1 ∣ a.val ∧
            (∃ p ∈ pins.val, a.val ≤ p.2.address.val ∧ p.2.address.val ≤ a.val + c.size.val) ∧ inst.call held (a,c.size) = ok true ∧
              ∀ r ∈ l, Apart (span a c.size) (span r.1 r.2))
      | false => r.2.1 = d ∧ r.2.2 = t := by
  unfold keep
  refine Gives.step fun pins' got => ?_
  obtain rfl : pins = pins' := by simpa [are] using got_slice _ got
  split
  · refine Gives.step fun o _ => ?_
    cases o with
    | none => exact Gives.ret ⟨rfl,rfl,rfl⟩
    | some p1 =>
    refine Gives.step fun base _ => Gives.step fun _ _ => Gives.step fun ⟨consistent,_⟩ _ => ?_
    cases consistent with
    | false => exact Gives.ret ⟨rfl,rfl,rfl⟩
    | true =>
      refine Gives.step fun b _ => ?_
      cases b with
      | true => exact Gives.ret ⟨rfl,rfl,rfl⟩
      | false =>
      show Gives (if c.kind = _ then _ else _) _
      split
      · exact Gives.ret ⟨rfl,rfl,rfl⟩
      · refine Gives.step fun ⟨x,back⟩ h => Gives.step fun v push => Gives.ret ?_
        obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
        have push := PartialLoop.pushed _ push
        exact ⟨rfl,base,x,here,set _,fun n h => by simp only [push]; exact List.mem_append_left _ h,.inl ⟨by simp [push],rfl⟩⟩
  · refine Gives.step fun o stays => ?_
    cases o with
    | none => exact Gives.ret ⟨rfl,rfl,rfl⟩
    | some a =>
    refine Gives.step fun b _ => ?_
    split
    · refine Gives.step fun ⟨x,back⟩ h => Gives.step fun t' push => Gives.ret ?_
      obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
      obtain ⟨pin,align,all,clear⟩ := R.stays has _ _ _ _ stays a rfl
      exact ⟨rfl,a,x,here,set _,fun _ h => h,.inr ⟨R.push has _ _ push,align,by simpa [alloc.vec.Vec.deref] using pin,all,clear⟩⟩
    · exact Gives.ret ⟨rfl,rfl,rfl⟩

/-- The rows of `d` that the proofs read are those of `e`. -/
def Same (d e : Placed) : Prop := e.live = d.live ∧ e.address = d.address ∧ e.verify = d.verify

private theorem noted (i : Std.Usize) (it) (d : Placed) : Gives (leave_loop0 it d i) (Same d) := by
  unfold leave_loop0
  refine Gives.loops (fun x : core.slice.iter.Iter (Std.U64 × Pin) × Placed => Same d x.2) ?_ ⟨rfl,rfl,rfl⟩
  rintro ⟨it,e⟩ same
  unfold leave_loop0.body
  refine Gives.step fun ⟨o,it'⟩ _ => ?_
  cases o with
  | none => exact Gives.ret same
  | some p => exact Gives.step fun _ _ => Gives.ret same

private theorem noted_goes (i : Std.Usize) (it) (d : Placed) : Gives (leave_loop4 it d i) (Same d) := by
  unfold leave_loop4
  refine Gives.loops (fun x : alloc.vec.into_iter.IntoIter Std.U64 × Placed => Same d x.2) ?_ ⟨rfl,rfl,rfl⟩
  rintro ⟨it,e⟩ same
  unfold leave_loop4.body
  refine Gives.step fun ⟨o,it'⟩ _ => ?_
  cases o with
  | none => exact Gives.ret same
  | some p => exact Gives.step fun _ _ => Gives.ret same

/-- What the jumps of a section are. -/
def Jumps (thunk : Std.U64) (pins : List (Std.U64 × Pin)) (l : List (Std.U64 × Std.U64)) (js : List (Std.U64 × Std.U64)) : Prop :=
  (∀ j ∈ js, (∃ p ∈ pins, j.1 = p.2.address ∧ thunk.val ≤ p.2.room.val) ∧ ∀ r ∈ l, Apart (span j.1 thunk) (span r.1 r.2)) ∧
    js.Pairwise fun a b => Apart (span a.1 thunk) (span b.1 thunk)

theorem leave_known {held : H} {land : Land} (R : Rests once inst held land) (par : bald_par.Par) (i : Std.Usize) (at_ : Std.U64) (shared : Bool)
    (c : Sec) (site : Site (σ := σ)) (d : Placed) (plan : Plan (σ := σ)) {t : Taken σ} {l} (has : R.has t l)
    (pins : alloc.vec.Vec (Std.U64 × Pin)) (are : site.pinned_in.val[i.val]? = some pins) (jump : 0 < site.thunk.val) :
    Gives (leave par (i,at_,shared) c site d plan t) fun r => Same d r.1 ∧ Keeps r.2.1 plan ∧
      ∃ js, (shared = true → js = []) ∧ Jumps site.thunk pins.val l js ∧ R.has r.2.2 (l ++ js.map fun j => (j.1,site.thunk)) := by
  have none_ : ∃ js, (shared = true → js = []) ∧ Jumps site.thunk pins.val l js ∧ R.has t (l ++ js.map fun j => (j.1,site.thunk)) :=
    ⟨[],fun _ => rfl,⟨by simp,.nil⟩,by simpa using has⟩
  unfold leave
  cases shared with
  | true => exact Gives.step fun _ _ => Gives.ret ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,none_⟩
  | false =>
  refine Gives.step fun b _ => ?_
  cases b with
  | true => exact Gives.step fun _ _ => Gives.ret ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl⟩,none_⟩
  | false =>
  refine Gives.step fun i1 _ => Gives.step fun i2 _ => ?_
  show Gives (if i2 = 0#u64 then _ else if site.options.interior = true then _ else _) _
  split
  · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ ran => Gives.ret ⟨noted _ _ _ _ ran,⟨rfl,rfl⟩,none_⟩
  split
  · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ ran => Gives.ret ⟨noted _ _ _ _ ran,⟨rfl,rfl⟩,none_⟩
  show Gives (if core.option.Option.is_some site.old.gc_live = true then _ else _) _
  split
  · exact Gives.step fun _ _ => Gives.step fun _ _ => Gives.step fun _ ran => Gives.ret ⟨noted _ _ _ _ ran,⟨rfl,rfl⟩,none_⟩
  refine Gives.step fun pins' got => ?_
  obtain rfl : pins = pins' := by simpa [are] using got_slice _ got
  refine Gives.step fun ⟨js,goes⟩ ran => Gives.step fun it start => Gives.step fun ⟨plan',t'⟩ all => Gives.step fun _ _ =>
    Gives.step fun d' last => ?_
  obtain rfl := ParseRun.same start
  obtain ⟨each,apart⟩ := R.jumps has _ _ _ _ _ jump _ ran
  have done_ : Keeps plan' plan ∧ R.has t' (l ++ js.val.map fun j => (j.1,site.thunk)) := by
    refine (?_ : Gives (leave_loop3 _ site.thunk plan t) fun r => Keeps r.1 plan ∧ R.has r.2 (l ++ js.val.map fun j => (j.1,site.thunk))) _ all
    unfold leave_loop3
    refine YieldLoop.ordered (core.iter.traits.iterator.Iterator.Yields.ofVec js) (fun i s => (i,s.1,s.2))
      (fun before s => Keeps s.1 plan ∧ R.has s.2 (l ++ before.map fun j => (j.1,site.thunk))) (a := (plan,t)) ?_ ?_ ⟨⟨rfl,rfl⟩,by simpa using has⟩
    · rintro i j ⟨a,b⟩ ⟨p,t⟩ before rest step _ ⟨same,has⟩
      refine Gives.step fun r got => ?_
      obtain rfl := ParseRun.same (step.symm.trans got)
      refine Gives.step fun t' push => Gives.step fun v _ => Gives.ret ⟨(_,t'),rfl,same,?_⟩
      have := R.push has _ _ push
      simpa using this
    · rintro i j ⟨p,t⟩ step ⟨same,has⟩
      refine Gives.step fun r got => ?_
      obtain rfl := ParseRun.same (step.symm.trans got)
      exact Gives.ret ⟨same,has⟩
  exact Gives.ret ⟨noted_goes _ _ _ _ last,done_.1,js.val,by simp,⟨by simpa [alloc.vec.Vec.deref] using each,apart⟩,done_.2⟩

/-! ## The claims -/

/-- `l` has all claims but those in a segment's own room. -/
structure Core (land : Land) (k : Nat) (l : List (Std.U64 × Std.U64)) (s : State) : Prop where
  lays : Lays land s
  object : s.object = k
  known : ∀ u ∈ s.claimed, (∃ r ∈ l, u = span r.1 r.2) ∨ ∃ x ∈ land.spare, Within u x

theorem Core.stays {land : Land} {k l s} (h : Core land k l s) {a n : Std.U64} {r : Span} (named : r ∈ land.named) (within : Within (span a n) r)
    (clear : ∀ x ∈ l, Apart (span a n) (span x.1 x.2)) : Core land k (l ++ [(a,n)]) { s with claimed := span a n :: s.claimed } := by
  refine ⟨.claim h.lays (.stays _ _ r named within fun u hu => ?_),h.object,fun u hu => ?_⟩
  · rcases h.known u hu with ⟨x,hx,rfl⟩ | ⟨x,hx,w⟩
    · exact clear x hx
    · exact ((land.beyond x hx).1 r named).within within w
  · rcases List.mem_cons.mp hu with rfl | hu
    · exact .inl ⟨(a,n),by simp,rfl⟩
    · exact (h.known u hu).imp (fun ⟨x,hx,e⟩ => ⟨x,List.mem_append_left _ hx,e⟩) id

theorem Core.jumps {land : Land} {k : Nat} {n : Std.U64} {pins : List (Std.U64 × Pin)}
    (room : ∀ p ∈ pins, n.val ≤ p.2.room.val → ∃ r ∈ land.named, Within (span p.2.address n) r) : ∀ (js : List (Std.U64 × Std.U64)) {l s}, Core land k l s →
    Jumps n pins l js → ∃ claimed, Core land k (l ++ js.map fun j => (j.1,n)) { s with claimed := claimed } ∧ ∀ u ∈ s.claimed, u ∈ claimed
  | [], l, s, h, _ => ⟨s.claimed,by simpa using h,fun _ h => h⟩
  | j :: js, l, s, h, ⟨each,apart⟩ => by
    obtain ⟨⟨p,hp,at_,fits⟩,clear⟩ := each j (by simp)
    obtain ⟨r,hr,within⟩ := room p hp fits
    have apart := List.pairwise_cons.mp apart
    obtain ⟨claimed,core,more⟩ := Core.jumps room js (h.stays (n := n) hr (at_ ▸ within) clear)
      ⟨fun j' h' => ⟨(each j' (by simp [h'])).1,fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact (each j' (by simp [h'])).2 x hx
        · obtain rfl := List.mem_singleton.mp hx
          exact (apart.1 j' h').symm⟩,apart.2⟩
    exact ⟨claimed,by simpa using core,fun u hu => more u (List.mem_cons_of_mem _ hu)⟩

/-- The unused ends of the segments. -/
def ends (a : Areas) : List Span := [rest a.code,rest a.rodata,rest a.data,rest a.relro]
def Valid (a : Areas) : Prop := a.code.next ≤ a.code.end ∧ a.rodata.next ≤ a.rodata.end ∧ a.data.next ≤ a.data.end ∧ a.relro.next ≤ a.relro.end

theorem of_known (a : Areas) (executable written : Bool) (called : Slice Std.U8) (valid : Valid a) :
    Gives (Areas.of a executable written called) fun r => r.1.next ≤ r.1.end ∧ ∃ before after, ends a = before ++ rest r.1 :: after ∧
      ∀ c : Cursor, ends (r.2 c) = before ++ rest c :: after ∧ (c.next ≤ c.end → Valid (r.2 c)) := by
  obtain ⟨v1,v2,v3,v4⟩ := valid
  unfold Areas.of
  cases executable with
  | true => exact Gives.ret ⟨v1,[],_,rfl,fun c => ⟨rfl,fun v => ⟨v,v2,v3,v4⟩⟩⟩
  | false =>
  cases written with
  | false => exact Gives.ret ⟨v2,[rest a.code],_,rfl,fun c => ⟨rfl,fun v => ⟨v1,v,v3,v4⟩⟩⟩
  | true =>
  refine Gives.step fun i _ => ?_
  have data : Gives (ok (a.data,fun c => { a with data := c })) fun r : Cursor × (Cursor → Areas) => r.1.next ≤ r.1.end ∧ ∃ before after,
      ends a = before ++ rest r.1 :: after ∧ ∀ c : Cursor, ends (r.2 c) = before ++ rest c :: after ∧ (c.next ≤ c.end → Valid (r.2 c)) :=
    Gives.ret ⟨v3,[rest a.code,rest a.rodata],_,rfl,fun c => ⟨rfl,fun v => ⟨v1,v2,v,v4⟩⟩⟩
  show Gives (if (i != 0#u64) = true then _ else _) _
  split
  · refine Gives.step fun s _ => Gives.step fun b _ => ?_
    cases b with
    | true => exact Gives.ret ⟨v4,[rest a.code,rest a.rodata,rest a.data],_,rfl,fun c => ⟨rfl,fun v => ⟨v1,v2,v3,v⟩⟩⟩
    | false => exact data
  · exact data

/-- **The right permissions.** New room is where the patch's segments have the permissions: code goes to the area for code, constants to
the one for constants, and what is written to the one for data or to the part that the loader protects later. -/
theorem of_exact (a : Areas) (executable written : Bool) (called : Slice Std.U8) : Gives (Areas.of a executable written called) fun r =>
    (executable = true → r.1 = a.code) ∧ (executable = false → written = false → r.1 = a.rodata) ∧
      (executable = false → written = true → r.1 = a.data ∨ r.1 = a.relro) := by
  unfold Areas.of
  cases executable with
  | true => exact Gives.ret ⟨fun _ => rfl,fun h => (by cases h),fun h => (by cases h)⟩
  | false =>
  cases written with
  | false => exact Gives.ret ⟨fun h => (by cases h),fun _ _ => rfl,fun _ h => (by cases h)⟩
  | true =>
  refine Gives.step fun i _ => ?_
  show Gives (if (i != 0#u64) = true then _ else _) _
  split
  · refine Gives.step fun s _ => Gives.step fun b _ => ?_
    cases b with
    | true => exact Gives.ret ⟨fun h => (by cases h),fun _ h => (by cases h),fun _ _ => .inr rfl⟩
    | false => exact Gives.ret ⟨fun h => (by cases h),fun _ h => (by cases h),fun _ _ => .inl rfl⟩
  · exact Gives.ret ⟨fun h => (by cases h),fun _ h => (by cases h),fun _ _ => .inl rfl⟩

/-! ## One section, and all of them -/

/-- What is known between two sections. -/
structure Now {held : H} {land : Land} (R : Rests once inst held land) (site : Site (σ := σ)) (arrays : Slice (Relaid σ))
    (l : List (Std.U64 × Std.U64)) (s : State) (areas : Areas) (plan : Plan (σ := σ)) (taken : Taken σ)
    (own : core.cell.lazy.LazyCell (Own σ) F) : Prop where
  core : Core land site.k.val l s
  has : R.has taken l
  free : R.cell own s.free
  unused : s.unused = ends areas
  valid : Valid areas
  arrays : alloc.vec.Vec.deref plan.arrays = arrays
  /-- The object's number is that of the next result. -/
  count : plan.objects.val.length = site.k.val

omit [Calls σ] in
theorem Known.same {site : Site (σ := σ)} {p q : Sec → Std.U64 → Prop} {d e : Placed} {i : Nat} (h : Known site p d i) (live : e.live = d.live)
    (address : e.address = d.address) (verify : e.verify = d.verify) (more : ∀ c a, p c a → q c a) : Known site q e i := by
  intro c is on
  rw [live] at on
  obtain ⟨a,at_,why⟩ := h c is on
  exact ⟨a,by rw [address]; exact at_,by rw [verify]; exact why.imp id (Or.imp id (more _ _))⟩

private theorem fails {e : String} (into : core.convert.From String String) :
    ¬core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit into (.Err e) = ok (.Ok ()) := by
  intro h
  obtain ⟨_,_,h⟩ := PartialLoop.bound h
  cases ParseRun.same h

theorem place_known {held : H} {land : Land} (R : Rests once inst held land) (par : bald_par.Par) (i : Std.Usize) (site : Site (σ := σ))
    {arrays : Slice (Relaid σ)} (fits : Fits inst land site held arrays) (d : Placed) (areas : Areas) (plan : Plan (σ := σ)) (taken : Taken σ)
    (own : core.cell.lazy.LazyCell (Own σ) F) {l s} (now : Now once inst R site arrays l s areas plan taken own) (order : s.next ≤ i.val) :
    Gives (place once inst par i site d areas plan taken (own,held)) fun (r,d',areas',plan',taken',own') => r = .Ok () →
      ∃ l' s', Now once inst R site arrays l' s' areas' plan' taken' own' ∧ s'.next ≤ i.val + 1 ∧ (∀ u ∈ s.claimed, u ∈ s'.claimed) ∧
        Else i.val d d' ∧ Known site (Claimed site arrays s'.claimed i.val) d' i.val := by
  unfold place
  refine Gives.step fun ⟨r,d1,plan1⟩ first => Gives.step fun cf b => ?_
  have first := given_known _ _ _ _ _ _ first
  cases r with
  | Err e =>
    obtain rfl := ParseRun.same b
    exact Gives.step fun r1 h => Gives.ret fun is => (fails (e := e) _ ((show r1 = core.result.Result.Ok () from is) ▸ h)).elim
  | Ok v =>
  obtain rfl := ParseRun.same b
  obtain ⟨arrays1,else1,first⟩ := first _ rfl
  have now1 : Now once inst R site arrays l s areas plan1 taken own := ⟨now.core,now.has,now.free,now.unused,now.valid,by rw [arrays1.1]; exact now.arrays,by rw [arrays1.2]; exact now.count⟩
  cases v with
  | true => exact Gives.ret fun _ => ⟨l,s,now1,by omega,fun _ h => h,else1,first.same rfl rfl rfl fun _ _ h => h.elim⟩
  | false =>
  obtain ⟨rfl,live⟩ := first
  refine Gives.step fun c h => Gives.step fun called _ => Gives.step fun ⟨r,d2,taken2⟩ second => Gives.step fun cf b => ?_
  have section_ := PartialLoop.got _ h
  have second := ordered_known _ _ _ _ _ _ _ _ second
  cases r with
  | Err e =>
    obtain rfl := ParseRun.same b
    exact Gives.step fun r1 h => Gives.ret fun is => (fails (e := e) _ ((show r1 = core.result.Result.Ok () from is) ▸ h)).elim
  | Ok v =>
  obtain rfl := ParseRun.same b
  have second := second _ rfl
  -- A section with a claimed place is known.
  have known_ {e : Placed} {a : Std.U64} {x} {claimed : List Span} (here : d1.address.val[i.val]? = some x) (addr : e.address.val = d1.address.val.set i.val (some a))
      (mem : span a c.size ∈ claimed) (why : max c.align.val 1 ∣ a.val ∨ Goes site arrays i a) : Known site (Claimed site arrays claimed i.val) e i.val := by
    intro c' is _
    obtain rfl : c = c' := by rw [section_] at is; simpa using is
    exact ⟨a,by rw [addr]; exact set_here _ here,.inr (.inr ⟨mem,why.imp id fun h => ⟨i,rfl,h⟩⟩)⟩
  have else_ {e : Placed} {a : Std.U64} (live_ : e.live = d1.live) (addr : e.address.val = d1.address.val.set i.val (some a))
      (verify : ∀ n ∈ d1.verify.val, n ∈ e.verify.val) : Else i.val d1 e :=
    ⟨fun _ _ => by rw [live_],fun _ ne => by rw [addr]; exact set_there _ _ ne,verify⟩
  cases v with
  | true =>
    obtain ⟨a,x,live2,here,addr,⟨goes,push,verify2⟩ | ⟨rfl,mem,verify2⟩⟩ := second
    case inr =>
      exact Gives.ret fun _ => ⟨l,s,now1,by omega,fun _ h => h,else_ live2 addr verify2,
        fun _ _ _ => ⟨a,by rw [addr]; exact set_here _ here,.inl ⟨i,mem,rfl⟩⟩⟩
    refine Gives.ret fun _ => ⟨l ++ [(a,c.size)],{ s with claimed := span a c.size :: s.claimed, next := i.val + 1 },?_,Nat.le_refl _,
      fun _ h => List.mem_cons_of_mem _ h,else_ live2 addr (by simp only at verify2; rw [verify2]; exact fun _ h => h),known_ here addr (by simp) (.inr (by rw [← now1.arrays]; exact goes))⟩
    refine ⟨⟨.claim now.core.lays (.fixed s _ i.val ?_ order),now.core.object,fun u hu => ?_⟩,R.push now.has _ _ push,now.free,now.unused,now.valid,now1.arrays,now1.count⟩
    · rw [now.core.object]; exact fits.fixed i c a section_ (by rw [← now1.arrays]; exact goes)
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl ⟨(a,c.size),by simp,rfl⟩
      · exact (now.core.known u hu).imp (fun ⟨x,hx,e⟩ => ⟨x,List.mem_append_left _ hx,e⟩) id
  | false =>
  obtain ⟨rfl,rfl⟩ := second
  refine Gives.step fun r _ => Gives.step fun cf b => ?_
  cases r with
  | Err e =>
    obtain rfl := ParseRun.same b
    exact Gives.step fun r1 h => Gives.ret fun is => (fails (e := e) _ ((show r1 = core.result.Result.Ok () from is) ▸ h)).elim
  | Ok zeroed =>
  obtain rfl := ParseRun.same b
  refine Gives.step fun pins got => Gives.step fun it start => Gives.step fun ⟨shared,_⟩ any => Gives.step fun ⟨kept,d3,taken3⟩ third => ?_
  have are := got_slice _ got
  obtain rfl := ParseRun.same start
  have alone : shared = false → ∀ p ∈ pins.val, p.2.shared = false := by
    obtain ⟨j,known⟩ := ScanOn.any (place.closure.Insts.CoreOpsFunctionFnMutTupleShared10PairU64PinnedBool once inst) () (fun p : Std.U64 × Pin => p.2.shared)
      (alloc.vec.Vec.deref pins) (fun _ _ => rfl)
    obtain ⟨rfl,_⟩ := Prod.mk.inj (ParseRun.same (any.symm.trans known))
    intro no p hp
    simpa using List.any_eq_false.mp no p (by simpa [alloc.vec.Vec.deref] using hp)
  obtain ⟨live3,third⟩ := keep_known once inst R i shared c site d2 now.has pins are _ third
  dsimp only at live3 third ⊢
  cases kept with
  | true =>
    obtain ⟨a,x,here,addr,verify3,why⟩ := third
    refine Gives.ret fun _ => ?_
    rcases why with ⟨mem,rfl⟩ | ⟨has3,dvd,⟨p,hp,low,high⟩,all,clear⟩
    · exact ⟨l,s,now1,by omega,fun _ h => h,else_ live3 addr verify3,fun _ _ _ => ⟨a,by rw [addr]; exact set_here _ here,.inl ⟨i,mem,rfl⟩⟩⟩
    · obtain ⟨r,hr,within⟩ := fits.named _ _ are p hp a c.size all low high
      exact ⟨_,_,⟨now.core.stays hr within clear,has3,now.free,now.unused,now.valid,now1.arrays,now1.count⟩,by simp only; omega,
        fun _ h => List.mem_cons_of_mem _ h,else_ live3 addr verify3,known_ here addr (by simp) (.inl dvd)⟩
  | false =>
  obtain ⟨rfl,rfl⟩ := third
  refine Gives.step fun room _ => Gives.step fun kinds _ => Gives.step fun i2 _ => Gives.step fun i3 _ => Gives.step fun i4 _ =>
    Gives.step fun i5 _ => Gives.step fun ⟨area,back⟩ of_ => Gives.step fun ⟨o,put⟩ forced => Gives.step fun ⟨r,o1,area1,taken4⟩ settle => Gives.step fun cf b => ?_
  obtain ⟨valid,before,after,unused,back_⟩ := of_known _ _ _ _ now.valid _ of_
  obtain ⟨free,put_⟩ := R.lazy now.free _ forced
  cases r with
  | Err e =>
    obtain rfl := ParseRun.same b
    exact Gives.step fun r1 h => Gives.ret fun is => (fails (e := e) _ ((show r1 = core.result.Result.Ok () from is) ▸ h)).elim
  | Ok a =>
  obtain rfl := ParseRun.same b
  refine Gives.step fun ⟨x,set⟩ h => Gives.step fun ⟨d5,plan2,taken5⟩ last => Gives.ret fun _ => ?_
  obtain ⟨here,set⟩ := PartialLoop.got_mut _ h
  obtain ⟨dvd,t,claims,object,next,claimed,free4,unused4,valid4,has4⟩ := R.settle now.has free kinds c.size c.align area valid before after
    (now.unused.trans unused) _ settle a rfl
  dsimp only at free4 unused4 valid4 has4 last ⊢
  obtain ⟨l4,has4,core4⟩ : ∃ l4, R.has taken4 l4 ∧ Core land site.k.val l4 t := by
    have lays := now.core.lays.claim claims
    rcases has4 with has4 | ⟨has4,x,hx,within⟩
    · refine ⟨_,has4,lays,object.trans now.core.object,fun u hu => ?_⟩
      rw [claimed] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl ⟨(a,c.size),by simp,rfl⟩
      · exact (now.core.known u hu).imp (fun ⟨x,hx,e⟩ => ⟨x,List.mem_append_left _ hx,e⟩) id
    · refine ⟨_,has4,lays,object.trans now.core.object,fun u hu => ?_⟩
      rw [claimed] at hu
      rcases List.mem_cons.mp hu with rfl | hu
      · obtain ⟨y,hy,w⟩ := now.core.lays.tidy.spare x hx
        exact .inr ⟨y,hy,within.trans w⟩
      · exact now.core.known u hu
  obtain ⟨⟨live5,address5,verify5⟩,arrays5,js,quiet,jumps,has5⟩ := leave_known once inst R par i a shared c site _ plan1 has4 pins are fits.jump _ last
  dsimp only at live5 address5 verify5 arrays5 has5
  obtain ⟨all,core5,more⟩ : ∃ all, Core land site.k.val (l4 ++ js.map fun j => (j.1,site.thunk)) { t with claimed := all } ∧ ∀ u ∈ t.claimed, u ∈ all := by
    cases shared with
    | true => obtain rfl := quiet rfl; exact ⟨t.claimed,by simpa using core4,fun _ h => h⟩
    | false => exact Core.jumps (fun p hp => fits.room _ _ are p hp (alone rfl p hp)) js core4 jumps
  have addr : d5.address.val = d3.address.val.set i.val (some a) := by rw [address5]; exact set _
  refine ⟨_,_,⟨core5,has5,put_ _ _ free4,?_,(back_ area1).2 valid4,by rw [arrays5.1]; exact now1.arrays,by rw [arrays5.2]; exact now1.count⟩,by simp only [next]; omega,
    fun u hu => more u (by rw [claimed]; exact List.mem_cons_of_mem _ hu),
    else_ live5 addr (by rw [verify5]; exact fun _ h => h),known_ here addr (more _ (by rw [claimed]; simp)) (.inl dvd)⟩
  exact unused4.trans (back_ area1).1.symm

/-- **Every section of an object has its place, and every claim is free.** If all places are given, the claims of the objects before
and of this one are made one after the other as `ReplacedRooms` says, so that no byte has two owners (`ReplacedRooms.claimed_free`).
Each section that is laid out has an address, at its alignment if the patch chose it, and all of its bytes there are claimed, unless nothing is written there: the patch then
has the bytes checked to be the image's (`verify`), or they are in the thread-local template. -/
theorem place_all_known {held : H} {land : Land} (R : Rests once inst held land) (par : bald_par.Par) (site : Site (σ := σ))
    (d : Placed) (areas : Areas) (plan : Plan (σ := σ)) (taken : Taken σ) (own : core.cell.lazy.LazyCell (Own σ) F)
    (fits : Fits inst land site held (alloc.vec.Vec.deref plan.arrays)) {l s}
    (now : Now once inst R site (alloc.vec.Vec.deref plan.arrays) l s areas plan taken own) (new : s.next = 0) :
    Gives (place_all once inst par site d areas plan taken (own,held)) fun (r,d',areas',plan',taken',own') => r = .Ok () →
      ∃ l' s', Now once inst R site (alloc.vec.Vec.deref plan.arrays) l' s' areas' plan' taken' own' ∧ (∀ u ∈ s.claimed, u ∈ s'.claimed) ∧
        ∀ i < site.object.elf.sections.val.length, Known site (Claimed site (alloc.vec.Vec.deref plan.arrays) s'.claimed i) d' i := by
  unfold place_all place_all_loop
  dsimp only
  generalize alloc.vec.Vec.deref plan.arrays = arrays at fits now ⊢
  refine Gives.loops (fun (it,d',areas',plan',taken',own') => it.end.val = site.object.elf.sections.val.length ∧ it.start.val ≤ it.end.val ∧
    ∃ l' s', Now once inst R site arrays l' s' areas' plan' taken' own' ∧ s'.next ≤ it.start.val ∧ (∀ u ∈ s.claimed, u ∈ s'.claimed) ∧
      ∀ i < it.start.val, Known site (Claimed site arrays s'.claimed i) d' i) ?_ ⟨by simp,by simp,l,s,now,by simp [new],fun _ h => h,by simp⟩
  rintro ⟨it,d',areas',plan',taken',own'⟩ ⟨stop,low,l',s',now',next,more,each⟩
  dsimp only at stop low next each ⊢
  unfold place_all_loop.body
  refine Gives.step fun ⟨o,it'⟩ step => ?_
  obtain ⟨lo,hi⟩ := it
  dsimp only at stop low next each step
  by_cases lt : lo.val < hi.val
  · obtain ⟨j,j_,run⟩ := RangeSteps.advance lo hi lt
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same (step.symm.trans run))
    refine Gives.step fun ⟨r,d2,areas2,plan2,taken2,own2⟩ one => Gives.step fun cf b => ?_
    cases r with
    | Err e =>
      obtain rfl := ParseRun.same b
      exact Gives.step fun r1 h => Gives.ret fun is => (fails (e := e) _ ((show r1 = core.result.Result.Ok () from is) ▸ h)).elim
    | Ok v =>
    obtain rfl := ParseRun.same b
    obtain ⟨l2,s2,now2,next2,more2,else_,here⟩ := place_known once inst R par lo site fits d' areas' plan' taken' own' now' next _ one rfl
    refine Gives.ret ⟨stop,by simp only; omega,l2,s2,now2,by simp only; omega,fun u h => more2 u (more u h),fun i hi => ?_⟩
    by_cases same : i = lo.val
    · exact same ▸ here
    · intro c is live
      obtain ⟨a,at_,why⟩ := each i (by simp only at hi; omega) c is (by rw [← else_.live i same]; exact live)
      exact ⟨a,by rw [else_.address i same]; exact at_,
        why.imp (fun ⟨n,h,e⟩ => ⟨n,else_.verify n h,e⟩) (Or.imp id fun h => ⟨more2 _ h.1,h.2⟩)⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same (step.symm.trans (RangeSteps.stop lo hi lt)))
    exact Gives.ret fun _ => ⟨l',s',now',more,fun i h => each i (by omega)⟩

#print axioms of_exact
#print axioms place_all_known

end ObjectPlaces
