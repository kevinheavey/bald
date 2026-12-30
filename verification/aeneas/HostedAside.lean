import LayoutBinHosted
import PartialLoop
import SliceParts
import SameBytes
import Straight
import SectionCourse

/-! **The inputs that wait** while the linker sizes its own bytes in their sections, such as copies of variables in `.bss`. `set_aside` empties those sections and notes what they
held (`SectionCourse.Aside`). It finds them by the names of the linker's own sections, a table that is arbitrary here, and in GNU mode by `.bss`. -/
open Aeneas Aeneas.Std Result ControlFlow
open core.iter.traits.iterator (Iterator)
namespace HostedAside
open bald_layout_bin_hosted PartialLoop SliceParts
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSection OutputSectionId)
open SectionCourse (Sec Hosted Aside)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The plain view of a section. -/
def sec (s : OutputSection) : Sec := ⟨s.name.val.map (·.val),s.size.val,s.align.val,s.flags.val,s.sh_type.val⟩
def secs (o : OutSecs) : List Sec := o.secs.val.map sec
def wait (h : bald_layout_bin_types.HostedInputs) : Hosted := ⟨h.section.val,h.size.val,h.align.val⟩

def bound (out : OutSecs) (n : Slice Std.U8) : Option OutputSectionId := (out.by_name.find? (·.1 = n)).map (·.2)

theorem looked {V : Type} (m : List (Slice Std.U8 × V)) (q : Slice Std.U8) : hashbrown_1.map.HashMap.get (Box.Insts.CoreCmpEq alloc.alloc.Global (Slice.Insts.CoreCmpEq core.cmp.EqU8))
    (Box.Insts.CoreHashHash alloc.alloc.Global (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)
    (equivalent.Equivalent.Blanket (Slice.Insts.CoreCmpEq core.cmp.EqU8) (Box.Insts.CoreBorrowBorrow (Slice Std.U8) alloc.alloc.Global)) m q = ok ((m.find? (·.1 = q)).map (·.2)) := by
  have same (a b : Slice Std.U8) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok (decide (b = a)) := by
    rw [core.slice.cmp.PartialEqSlice.eq_u8]
    congr 1
    rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_iff]
    exact ⟨fun h => ((Slice.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun x y e => UScalar.eq_of_val_eq e) h)).symm,fun h => by rw [h]⟩
  unfold hashbrown_1.map.HashMap.get
  induction m with
  | nil => rfl
  | cons e m ih =>
    obtain ⟨k,v⟩ := e
    rw [List.foldr_cons,ih,List.find?_cons]
    simp only [equivalent.Equivalent.Blanket.equivalent,Box.Insts.CoreBorrowBorrow.borrow,bind_ok,same]
    by_cases e : k = q <;> simp [e]

/-- Whether the inputs of a section with this name wait: not those of `.data.rel.ro` in GNU mode or with a script, since read-only copies follow them there. -/
def waits (gnu scripted : Bool) (n : Slice Std.U8) : Bool := !(gnu || scripted) || decide (n.val ≠ [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8])

theorem tested (gnu scripted : Bool) (n : Slice Std.U8) :
    set_aside.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SliceU8Bool.call_mut (gnu,scripted) n = ok (waits gnu scripted n,(gnu,scripted)) := by
  have test : core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqArray 12#usize core.cmp.PartialEqU8) n
      (Array.make 12#usize [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]) =
      ok (decide (n.val ≠ [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8])) := by
    unfold core.cmp.impls.PartialEqShared.ne
    simp only [core.array.equality.SliceArray.ne,SameBytes.same]
    simp [Array.make]
  unfold set_aside.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SliceU8Bool.call_mut
  simp only [test,bind_ok]
  cases gnu <;> cases scripted <;> simp [waits] <;> rfl

/-- A linker script places this section. -/
def Placed (s : OutputSection) : Prop := ∃ i, bald_layout_merge_types.OutputSection.script_index s = ok (some i)

/-- What holds after some of the names. `seen` are these names. -/
structure Now (a b : OutSecs) (h : List bald_layout_bin_types.HostedInputs) (seen : List (Slice Std.U8)) : Prop where
  names : b.by_name = a.by_name
  aside : Aside (secs a) (secs b) (h.map wait)
  empty : ∀ n ∈ seen, ∀ k, bound a n = some k → ∀ s, b.secs.val[k.val]? = some s → s.size.val = 0 ∨ Placed s

/-- Nothing changes for a name without a section, or with an empty or a placed one. -/
theorem Now.stay {a b : OutSecs} {h seen} (N : Now a b h seen) {n : Slice Std.U8} (why : ∀ k, bound a n = some k → ∀ s, b.secs.val[k.val]? = some s → s.size.val = 0 ∨ Placed s) :
    Now a b h (seen++[n]) :=
  ⟨N.names,N.aside,fun m mm => by
    rcases List.mem_append.mp mm with mm|mm
    · exact N.empty m mm
    · rw [List.mem_singleton.mp mm]; exact why⟩

theorem secs_at {o : OutSecs} {k : Nat} : (secs o)[k]? = (o.secs.val[k]?).map sec := by simp [secs]

/-- The inputs of one more section wait. -/
theorem Now.next {a b c : OutSecs} {h seen} (N : Now a b h seen) {n : Slice Std.U8} {k : OutputSectionId} {s : OutputSection} (is : bound a n = some k) (at_ : b.secs.val[k.val]? = some s)
    (full : s.size.val ≠ 0) (set_ : c.secs.val = b.secs.val.set k.val {s with size := 0#u64}) (same : c.by_name = b.by_name) {x : bald_layout_bin_types.HostedInputs}
    (sec_ : x.section = k) (size : x.size = s.size) (align : x.align.val = max s.align.val 1) : Now a c (h++[x]) (seen++[n]) := by
  have low := (List.getElem?_eq_some_iff.mp at_).1
  have out : ∀ y ∈ h.map wait, y.at_ ≠ k.val := by
    intro y m e
    obtain ⟨t,-,-,-,now⟩ := N.aside.held y m
    rw [e,secs_at,at_] at now
    exact full (congrArg Sec.size (Option.some.inj now))
  have here : (secs a)[k.val]? = some (sec s) := by rw [← N.aside.other k.val out,secs_at,at_]; rfl
  have after (j : Nat) : (secs c)[j]? = if j = k.val then some {sec s with size := 0} else (secs b)[j]? := by
    rw [secs_at,set_,List.getElem?_set]
    by_cases e : j = k.val
    · subst e; simp [low,sec]
    · rw [ite_eq_right (Ne.symm e),ite_eq_right e,secs_at]
  refine ⟨same.trans N.names,⟨?_,fun y m => ?_,fun j o => ?_⟩,fun m mm j bj t there => ?_⟩
  · rw [← N.aside.length]; simp [secs,set_]
  · rw [List.map_append,List.mem_append] at m
    rcases m with m|m
    · obtain ⟨t,x1,x2,x3,x4⟩ := N.aside.held y m
      exact ⟨t,x1,x2,x3,by rw [after,ite_eq_right (out y m)]; exact x4⟩
    · obtain rfl := List.mem_singleton.mp m
      have e : (wait x).at_ = k.val := congrArg (·.val) sec_
      refine ⟨sec s,by rw [e]; exact here,congrArg (·.val) size,align,by rw [after,e,ite_eq_left rfl]⟩
  · have o1 := o (wait x) (by simp)
    rw [after,ite_eq_right (fun e => o1 (by rw [e]; exact congrArg (·.val) sec_))]
    exact N.aside.other j fun y m => o y (by simp only [List.map_append,List.mem_append]; exact .inl m)
  · rw [set_,List.getElem?_set] at there
    by_cases e : k.val = j.val
    · rw [ite_eq_left e,ite_eq_left low] at there
      cases there; exact .inl rfl
    · rw [ite_eq_right e] at there
      rcases List.mem_append.mp mm with mm|mm
      · exact N.empty m mm j bj t there
      · rw [List.mem_singleton.mp mm,is] at bj
        exact absurd (congrArg (·.val) (Option.some.inj bj)) e

/-- One name after the other. -/
theorem walk {I : Type} {it : Iterator I (Slice Std.U8)} {a : OutSecs} {body : I × OutSecs × alloc.vec.Vec bald_layout_bin_types.HostedInputs → Result (ControlFlow _ _)}
    (one : ∀ i b h seen, Now a b h.val seen → Gives (body (i,b,h)) fun r => ∃ o j, it.next i = ok (o,j) ∧ match o with
      | none => r = done (h,b)
      | some n => ∃ c g, r = cont (j,c,g) ∧ Now a c g.val (seen++[n])) :
    ∀ {xs i}, it.Yields i xs → ∀ {b h seen}, Now a b h.val seen → Gives (loop body (i,b,h)) fun r => Now a r.2 r.1.val (seen++xs) := by
  intro xs i y
  induction y with
  | @nil i j stop =>
    intro b h seen N r run
    rw [loop.eq_def] at run
    obtain ⟨c,first,run⟩ := PartialLoop.bound run
    obtain ⟨o,j',is,m⟩ := one i b h seen N c first
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_same (is.symm.trans stop))
    dsimp only at m; subst m
    obtain rfl := ok_same (show ok (h,b) = ok r from run)
    simpa using N
  | @cons i j n xs step _ ih =>
    intro b h seen N r run
    rw [loop.eq_def] at run
    obtain ⟨c,first,run⟩ := PartialLoop.bound run
    obtain ⟨o,j',is,m⟩ := one i b h seen N c first
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_same (is.symm.trans step))
    obtain ⟨c',g,rfl,N'⟩ := m
    have := ih N' r run
    simpa using this

theorem Now.start (a : OutSecs) : Now a a [] [] := ⟨rfl,⟨rfl,by simp,fun _ _ => rfl⟩,by simp⟩

/-- The names that the loop goes through. -/
abbrev looks := core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorChain
  (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter (Slice Std.U8 × Std.U64)) set_aside.closure.Insts.CoreOpsFunctionFnMutTupleShared1PairShared2SliceU8U64Shared3SliceU8)
  (core.iter.traits.iterator.IteratorIntoIterOption (Slice Std.U8))) set_aside.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SliceU8Bool

private theorem set_same {α : Type} {l : List α} {k : Nat} {x : α} (h : l[k]? = some x) : l.set k x = l := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_set]
  split
  · next e => subst e; rw [h,ite_eq_left (List.getElem?_eq_some_iff.mp h).1]
  · rfl

theorem step (iter) (b : OutSecs) (h : alloc.vec.Vec bald_layout_bin_types.HostedInputs) {a : OutSecs} {seen} (N : Now a b h.val seen) : Gives (set_aside_loop.body iter b h) fun r => ∃ o j,
    looks.next iter = ok (o,j) ∧ match o with
      | none => r = done (h,b)
      | some n => ∃ c g, r = cont (j,c,g) ∧ Now a c g.val (seen++[n]) := by
  unfold set_aside_loop.body
  refine Gives.step fun ⟨o,j⟩ is => ?_
  cases o with
  | none => exact Gives.ret ⟨none,j,is,rfl⟩
  | some n =>
  refine Gives.step fun o1 found => ?_
  rw [looked] at found
  have found := (ok_same found).symm
  rw [show (b.by_name.find? (·.1 = n)).map (·.2) = bound a n by unfold bound; rw [N.names]] at found
  cases o1 with
  | none => exact Gives.ret ⟨_,j,is,b,h,rfl,N.stay fun k e => by rw [← found] at e; cases e⟩
  | some k =>
  refine Gives.step fun ⟨osec,back⟩ got_ => ?_
  obtain ⟨at_,set_⟩ : b.secs.val[k.val]? = some osec ∧ ∀ y, (back y).val = b.secs.val.set k.val y := by
    obtain ⟨i,ix,run⟩ := PartialLoop.bound (show (bald_layout_merge_types.OutputSectionId.index k >>= fun i => alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) b.secs i) = _ from got_)
    obtain rfl := ok_same (show ok (UScalar.cast .Usize k) = ok i from ix)
    simpa using got_mut _ run
  have same : ({b with secs := back osec} : OutSecs) = b := by
    have : back osec = b.secs := by
      refine (alloc.vec.Vec.eq_iff _ _).mpr ?_
      rw [set_]; exact set_same at_
    rw [this]
  show Gives (if osec.size = 0#u64 then _ else _) _
  split
  · next z =>
    refine Gives.ret ⟨_,j,is,_,h,rfl,?_⟩
    rw [same]
    refine N.stay fun k' e s f => ?_
    obtain rfl := Option.some.inj (found.trans e)
    obtain rfl := Option.some.inj (at_.symm.trans f)
    left; rw [z]; rfl
  next full =>
  refine Gives.step fun o2 placed => ?_
  cases o2 with
  | some i =>
    refine Gives.ret ⟨_,j,is,_,h,rfl,?_⟩
    rw [same]
    refine N.stay fun k' e s f => ?_
    obtain rfl := Option.some.inj (found.trans e)
    obtain rfl := Option.some.inj (at_.symm.trans f)
    exact .inr ⟨i,placed⟩
  | none =>
    refine Gives.step fun i most => Gives.step fun g push => Gives.ret ⟨_,j,is,_,g,rfl,?_⟩
    rw [pushed _ push]
    have most := ok_same most
    refine N.next (c := {b with secs := back {osec with size := 0#u64}}) (x := ⟨k,osec.size,i,0#u64⟩) found.symm at_ (fun z => full (UScalar.eq_of_val_eq z)) (set_ _) rfl rfl rfl ?_
    show i.val = _
    rw [← most]
    unfold core.cmp.impls.OrdU64.max
    split <;> scalar_tac

/-- The names that Bald looks for: those of the linker's own sections and, in GNU mode, `.bss`. -/
def asked (made : Slice (Slice Std.U8 × Std.U64)) (gnu scripted : Bool) : List (Slice Std.U8) :=
  (made.val.map (·.1) ++ if gnu && !scripted then [Array.to_slice (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8])] else []).filter (waits gnu scripted)

/-- **`set_aside` empties the sections that also hold bytes of the linker's own**, and notes what their inputs take. The other sections stay as they were. Afterwards each section
with one of these names is empty, unless a linker script places it. -/
theorem set_aside_ok (a : OutSecs) (gnu scripted : Bool) :
    Gives (set_aside a gnu scripted) fun r => ∃ made, bald_script_linker_made.LINKER_MADE = ok made ∧ Now a r.2 r.1.val (asked made gnu scripted) := by
  unfold set_aside
  refine Gives.step fun made is => Gives.step fun i h1 => Gives.step fun m h2 => Gives.step fun b h3 => Gives.step fun s1 h4 => Gives.step fun o h5 => Gives.step fun c h6 => Gives.step fun it h7 => ?_
  obtain rfl := ok_same (show ok (⟨made,0⟩ : core.slice.iter.Iter _) = ok i from h1)
  obtain rfl := ok_same h2
  obtain rfl := ok_same h4
  obtain rfl := ok_same h7
  have b_ : b = (gnu && !scripted) := by cases gnu <;> cases scripted <;> simpa using (ok_same h3).symm
  subst b_
  have o_ : o.toList = if gnu && !scripted then [Array.to_slice (Array.make 4#usize [46#u8,98#u8,115#u8,115#u8])] else [] := by
    rw [← ok_same (show ok (if (gnu && !scripted) = true then some _ else none) = ok o from h5)]
    split <;> rfl
  obtain ⟨into,h8,h9⟩ := PartialLoop.bound h6
  obtain rfl := ok_same (show ok (⟨o⟩ : core.option.IntoIter _) = ok into from h8)
  obtain rfl := ok_same h9
  have ys : looks.Yields ⟨⟨some ⟨⟨made,0⟩,()⟩,⟨o⟩⟩,(gnu,scripted)⟩ (asked made gnu scripted) := by
    unfold asked
    rw [← o_]
    refine Iterator.Yields.filter (Iterator.Yields.chain (Iterator.Yields.map _ _ (fun p : Slice Std.U8 × Std.U64 => p.1) ?_ fun _ _ => rfl) (Iterator.Yields.ofOption o))
      set_aside.closure_1.Insts.CoreOpsFunctionFnMutTupleShared4Shared1SliceU8Bool (gnu,scripted) (waits gnu scripted) fun n _ => tested gnu scripted n
    simpa using Iterator.Yields.ofSlice made 0
  refine (walk (it := looks) (fun i b h seen N => step i b h N) ys (h := alloc.vec.Vec.new _) (Now.start a)).imp fun r N => ⟨made,is,?_⟩
  simpa using N

#print axioms set_aside_ok
end HostedAside
