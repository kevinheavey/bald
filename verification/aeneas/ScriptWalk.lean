import ScriptGather
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! `bald_library_script::gather` goes through a library script and the scripts that it includes as the reference does.
Bald's reader (`bald-input-library-script`) receives the parts, so `Keeps` states what it does with one part and
with the name of one INCLUDE. -/
open Aeneas Aeneas.Std Result
open bald_library_script
open LinkReference.ScriptSource hiding Item gather
open LinkReference ScriptLists ScriptWords ScriptGather
open LinkReference.LibraryScript (Token Name Command commands spell)
open CoreLink (Files Snapshot Disk)
namespace ScriptWalk
variable {files : Files} {base : String} {closed : Bool} {start : List String} {G N : Type}

/-- The names of this part are UTF-8. -/
def spelled : Shown → Prop
  | .file n _ => n.isSome = true
  | .format (some (b,l)) => b.isSome = true ∧ l.isSome = true
  | .dir p | .include p => p.isSome = true
  | _ => True

/-- The directories that scripts added and the parts so far, after one more part. With `-nostdlib` a SEARCH_DIR adds nothing. -/
def after (base : String) (closed : Bool) (x : Shown) (st : List String × List Shown) : List String × List Shown :=
  match x with
  | .dir (some p) => (st.1 ++ if closed then [] else [rooted base p],st.2)
  | x => (st.1,st.2 ++ [x])

/-- What the reader does. `state` gives the directories that scripts added behind `start`, and the parts so far. -/
structure Keeps (files : Files) (base : String) (closed : Bool) (start : List String) (inst : Gather G N)
    (state : G → List String × List Shown) : Prop where
  /-- It starts a script without parts. -/
  fresh : ∀ more, ∃ g, state g = (more,[])
  takes : ∀ g src text item, spelled (view text item) → (∀ w, item ≠ .Include w) →
    ∃ g', inst.take g src text item = ok (some (),g') ∧ state g' = after base closed (view text item) (state g)
  /-- For an INCLUDE it reads the first file with this name in the working directory and the directories so far. -/
  includes : ∀ g text w n q b, spell (bytes text w) = some n →
    (locate (fun _ => pure true) (start ++ (state g).1) n false : Snapshot _).run files = .ok q → files.read q = some b → b.size ≤ Usize.max →
    ∃ g' v s, inst.include g text w = ok (some (v,s),g') ∧ raw v.val = b.data.toList ∧ state g' = state g

private theorem taken (k : Std.Usize) (h : 0 < k.val) : ∃ j : Std.Usize, k - 1#usize = ok j ∧ k.wrapping_sub 1#usize = j ∧ j.val = k.val - 1 := by
  have one : (1#usize : Std.Usize).val = 1 := rfl
  obtain ⟨j,run,is⟩ := Straight.result (Usize.sub_spec (x := k) (y := 1#usize) (by scalar_tac))
  have is : j.val = k.val - 1 := by scalar_tac
  refine ⟨j,run,UScalar.eq_of_val_eq ?_,is⟩
  have small := k.hBounds
  have big : UScalar.size .Usize = 2 ^ UScalarTy.Usize.numBits := UScalar.size_def _
  refine (UScalar.wrapping_sub_val_eq k 1#usize).trans ?_
  rw [one,show k.val + (UScalar.size .Usize - 1) = (k.val - 1) + UScalar.size .Usize by omega,Nat.add_mod_right,is]
  exact Nat.mod_eq_of_lt (by omega)

open Classical in
/-- A reader can do all of this. -/
theorem keeps_possible (files : Files) (base : String) (closed : Bool) (start : List String) :
    ∃ inst : Gather (List String × List Shown) Unit, Keeps files base closed start inst id := by
  let wants (g : List String × List Shown) (text : Slice Std.U8) (w : Word) (v : alloc.vec.Vec Std.U8) : Prop := ∃ n q b, spell (bytes text w) = some n ∧
    (locate (fun _ => pure true) (start ++ g.1) n false : Snapshot _).run files = .ok q ∧ files.read q = some b ∧ raw v.val = b.data.toList
  refine ⟨{
    take := fun g _ text item => ok (some (),after base closed (view text item) g)
    «include» := fun g text w => ok (if h : ∃ v, wants g text w v then some (h.choose,()) else none,g)},fun more => ⟨(more,[]),rfl⟩,
    fun g _ text item _ _ => ⟨_,rfl,rfl⟩,?_⟩
  intro g text w n q b called found read size
  have h : ∃ v, wants g text w v := by
    let bs : List Std.U8 := b.data.toList.map fun x => ⟨x.toBitVec⟩
    have len : bs.length = b.size := by simp only [bs,List.length_map,Array.length_toList]; rfl
    refine ⟨alloc.vec.Vec.from bs (by scalar_tac),n,q,b,called,found,read,?_⟩
    rw [show (alloc.vec.Vec.from bs _).val = bs from Slice.from_val _ _]
    unfold raw
    rw [List.map_map]
    exact (List.map_congr_left fun x _ => UInt8.ofNat_toNat).trans (List.map_id _)
  obtain ⟨n',q',b',called',found',read',same⟩ := h.choose_spec
  cases called.symm.trans called'
  cases found.symm.trans found'
  cases read.symm.trans read'
  exact ⟨g,h.choose,(),by change ok (dite _ _ _,g) = _; rw [dite_eq_left h],same,rfl⟩

private theorem next {text : Slice Std.U8} {items : Slice Item} {k : Std.Usize} {x : Shown} {xs : List Shown}
    (h : (items.val.drop k.val).map (view text) = x :: xs) :
    ∃ (item : Item) (j : Std.Usize), k.val < items.val.length ∧ Slice.index_usize items k = ok item ∧ view text item = x ∧
      k + 1#usize = ok j ∧ k.wrapping_add 1#usize = j ∧ j.val = k.val + 1 ∧ (items.val.drop j.val).map (view text) = xs := by
  have lt : k.val < items.val.length := by
    by_contra no
    rw [List.drop_eq_nil_of_le (by omega)] at h
    cases h
  rw [List.drop_eq_getElem_cons lt,List.map_cons,List.cons.injEq] at h
  obtain ⟨item,run,is⟩ := Straight.result (Slice.index_usize_spec items k (by simpa using lt))
  obtain ⟨j,step,step',plus⟩ := Straight.plusSize k 1#usize (by have := items.property; scalar_tac)
  refine ⟨item,j,lt,run,?_,step,step',plus,?_⟩
  · rw [is]; simpa using h.1
  · rw [plus]; exact h.2

/-- Another part than an INCLUDE. -/
private theorem step {inst : Gather G N} {g g' : G} {src : Option N} {text : Slice Std.U8} {items : Slice Item} {k j depth left : Std.Usize}
    {item : Item} (lt : k.val < items.val.length) (at_ : Slice.index_usize items k = ok item) (no : ∀ w, item ≠ .Include w)
    (take : inst.take g src text item = ok (some (),g')) (plus : k + 1#usize = ok j) (plus' : k.wrapping_add 1#usize = j) :
    gather_from inst g src text items k depth left = gather_from inst g' src text items j depth left := by
  have same : take_until_include_loop inst g src text items k = take_until_include_loop inst g' src text items j := by
    have inside : k < Slice.len items := by scalar_tac
    have body : take_until_include_loop.body inst src text items g k = ok (.cont (g',j)) := by
      unfold take_until_include_loop.body
      simp only [inside,ite_true,at_,Std.bind_ok,Std.bind_tc_ok]
      cases item with
      | Include w => exact absurd rfl (no w)
      | _ =>
        simp only [Std.bind_ok,Std.bind_tc_ok,Bool.false_eq_true,ite_false,take,uncurry,core.option.Try.branch,lift,plus,plus']
    conv => lhs; unfold take_until_include_loop; rw [loop.eq_def]
    simp only [body,Std.bind_ok,Std.bind_tc_ok]
    rfl
  rw [gather_from.eq_def,gather_from.eq_def inst g']
  simp only [take_until_include,same]

/-- Parts that are neither SEARCH_DIR nor INCLUDE. -/
private def plain (x : Shown) : Prop := spelled x ∧ (∀ p, x ≠ .dir p) ∧ ∀ p, x ≠ .include p

private theorem many {inst : Gather G N} {state : G → List String × List Shown} (keeps : Keeps files base closed start inst state)
    {src : Option N} {text : Slice Std.U8} {items : Slice Item} {depth left : Std.Usize} {more : List String} (xs : List Shown) {ys acc : List Shown}
    (all : ∀ x ∈ xs, plain x) {g : G} {k : Std.Usize} (parts : (items.val.drop k.val).map (view text) = xs ++ ys) (has : state g = (more,acc)) :
    ∃ g' j, gather_from inst g src text items k depth left = gather_from inst g' src text items j depth left ∧
      (items.val.drop j.val).map (view text) = ys ∧ state g' = (more,acc ++ xs) := by
  induction xs generalizing g k acc with
  | nil => exact ⟨g,k,rfl,parts,by simpa using has⟩
  | cons x xs ih =>
    obtain ⟨item,j,lt,at_,is,plus,plus',_,rest⟩ := next parts
    obtain ⟨good,dir,inc⟩ := all x (by simp)
    have no : ∀ w, item ≠ .Include w := by rintro w rfl; exact inc _ is.symm
    obtain ⟨g₁,take,has₁⟩ := keeps.takes g src text item (is ▸ good) no
    have has₁ : state g₁ = (more,acc ++ [x]) := by
      rw [has₁,is,has]
      cases x with
      | dir p => exact absurd rfl (dir p)
      | _ => rfl
    obtain ⟨g₂,k₂,same,rest,has₂⟩ := ih (fun y m => all y (by simp [m])) rest has₁
    exact ⟨g₂,k₂,(step lt at_ no take plus plus').trans same,rest,by simpa using has₂⟩

private theorem plain_saying {c : Command} (h : flat c) : ∀ x ∈ saying c, plain x := by
  intro x m
  cases c with
  | dir | «include» => cases h
  | files g ns =>
    have : x = .group ∨ ∃ n, x = .file (some n) g := by
      cases g <;> simp [saying,numbered] at m <;> aesop
    rcases this with rfl | ⟨n,rfl⟩ <;> simp [plain,spelled]
  | format ns =>
    obtain rfl := List.mem_singleton.mp m
    refine ⟨?_,by simp,by simp⟩
    unfold others
    split <;> simp [spelled]
  | arch | target => obtain rfl := List.mem_singleton.mp m; simp [plain,spelled]
  | assert => cases m

theorem walk {inst : Gather G N} {state : G → List String × List Shown} (keeps : Keeps files base closed start inst state)
    (small : ∀ p b, files.read p = some b → b.size ≤ Usize.max) {d n : Nat} {more last : List String} {cs out : List Command}
    (h : Gathers files base closed start d n more cs last out) (all : ∀ c ∈ out, known c = true)
    {src : Option N} {text : Slice Std.U8} {items : Slice Item} {g : G} {k depth left : Std.Usize} {acc : List Shown}
    (parts : (items.val.drop k.val).map (view text) = cs.flatMap saying) (has : state g = (more,acc)) (deep : d ≤ depth.val) (few : n ≤ left.val) :
    ∃ g' rest, gather_from inst g src text items k depth left = ok (some rest,g') ∧ rest.val + n = left.val ∧
      state g' = (last,acc ++ out.flatMap saying) := by
  induction h generalizing src text items g k depth left acc with
  | nil =>
    have past : items.val.length ≤ k.val := by simpa using parts
    refine ⟨g,left,?_,rfl,by simpa using has⟩
    have stop : ¬ k < Slice.len items := by scalar_tac
    have ends : k ≥ Slice.len items := by scalar_tac
    have loops : take_until_include_loop inst g src text items k = ok (some k,g) := by
      unfold take_until_include_loop
      rw [loop.eq_def]
      simp only [take_until_include_loop.body,stop,ite_false,Std.bind_ok,Std.bind_tc_ok]
    rw [gather_from.eq_def]
    simp only [take_until_include,loops,Std.bind_ok,Std.bind_tc_ok,uncurry,core.option.Try.branch,ends,ite_true]
  | @dir _ _ more p cs _ _ _ ih =>
    obtain ⟨item,j,lt,at_,is,plus,plus',_,rest⟩ := next (x := .dir (some p)) (xs := cs.flatMap saying) parts
    have no : ∀ w, item ≠ .Include w := by rintro w rfl; cases is
    obtain ⟨g₁,take,has₁⟩ := keeps.takes g src text item (by rw [is]; rfl) no
    rw [is,has] at has₁
    rw [step lt at_ no take plus plus']
    exact ih all rest has₁ deep few
  | @other _ _ _ c cs _ _ no _ ih =>
    obtain ⟨g₁,j,same,rest,has₁⟩ := many keeps (src := src) (depth := depth) (left := left) (saying c) (plain_saying no) parts has
    rw [same]
    obtain ⟨g₂,r,run,count,has₂⟩ := ih (fun c m => all c (by simp [m])) rest has₁ deep few
    exact ⟨g₂,r,run,count,by simpa using has₂⟩
  | @«include» d i j more called q source ts inner cs mid last x y found read_ words_ commands_ one two ih ih' =>
    obtain ⟨item,k',lt,at_,is,plus,plus',_,rest⟩ := next (x := .include (some called)) (xs := cs.flatMap saying) parts
    obtain ⟨w,rfl,word⟩ : ∃ w, item = .Include w ∧ spell (bytes text w) = some called := by
      cases item with
      | Include w => exact ⟨w,rfl,by simpa [view] using is⟩
      | _ => cases is
    have file := text_read read_
    have size := small _ _ file
    obtain ⟨g₁,v,s,run,same,has₁⟩ := keeps.includes g text w called q _ word (by rw [has]; exact found) file size
    have knows : ∀ c ∈ x, known c = true := fun c m => all c (by simp [m])
    obtain ⟨text',items',bytes',reads,views⟩ := source_run size words_ commands_ (one.all_known knows)
    have whole : alloc.vec.Vec.deref v = text' := by
      apply Slice.ext
      apply raw_injective
      rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val _ _,same,bytes']
    have vals : (alloc.vec.Vec.deref items').val = items'.val := Slice.from_val _ _
    obtain ⟨depth',minus,wraps,below⟩ := taken depth (by scalar_tac)
    obtain ⟨left',minus',wraps',below'⟩ := taken left (by scalar_tac)
    obtain ⟨g₂,r,run₂,count,has₂⟩ := ih knows (src := some s) (text := text') (items := alloc.vec.Vec.deref items') (k := 0#usize) (depth := depth') (left := left')
      (by rw [vals]; simpa using views) (has₁.trans has) (by scalar_tac) (by scalar_tac)
    obtain ⟨g₃,r',run₃,count',has₃⟩ := ih' (fun c m => all c (by simp [m])) (src := src) (depth := depth) (left := r) rest has₂ deep (by scalar_tac)
    refine ⟨g₃,r',?_,by scalar_tac,by simpa using has₃⟩
    have inside : k < Slice.len items := by scalar_tac
    have ends : ¬ k ≥ Slice.len items := by scalar_tac
    have some_ : ¬ depth = 0#usize := by scalar_tac
    have some' : ¬ left = 0#usize := by scalar_tac
    have loops : take_until_include_loop inst g src text items k = ok (some k,g) := by
      unfold take_until_include_loop
      rw [loop.eq_def]
      simp only [take_until_include_loop.body,inside,ite_true,at_,Std.bind_ok,Std.bind_tc_ok]
    rw [gather_from.eq_def]
    simp only [take_until_include,loops,Std.bind_ok,Std.bind_tc_ok,uncurry,core.option.Try.branch,ends,some_,some',at_,ite_false,run,whole,reads,lift,minus,wraps,minus',wraps',run₂,plus,plus',run₃]

/-- **All commands of a script.** Bald's reader comes to the same directories as the reference, and gets the same commands in the same order. -/
theorem gather_run {inst : Gather G N} {state : G → List String × List Shown} (keeps : Keeps files base closed start inst state)
    (small : ∀ p b, files.read p = some b → b.size ≤ Usize.max) {n : Nat} {more last : List String} {cs out : List Command}
    (h : Gathers files base closed start 64 n more cs last out) (few : n ≤ 1000) (all : ∀ c ∈ out, known c = true)
    {text : Slice Std.U8} {items : alloc.vec.Vec Item} (reads : read text = ok (some items)) (parts : items.val.map (view text) = cs.flatMap saying)
    {g : G} (has : state g = (more,[])) :
    ∃ g', gather inst g text = ok (some (),g') ∧ state g' = (last,out.flatMap saying) := by
  have vals : (alloc.vec.Vec.deref items).val = items.val := Slice.from_val _ _
  obtain ⟨g',r,run,_,has⟩ := walk keeps small h all (src := none) (text := text) (items := alloc.vec.Vec.deref items) (k := 0#usize) (depth := DEPTH) (left := FILES)
    (by rw [vals]; simpa using parts) has (by simp [DEPTH]) (by simpa [FILES] using few)
  refine ⟨g',?_,by simpa using has⟩
  unfold gather
  rw [reads]
  simp only [Std.bind_ok,Std.bind_tc_ok,uncurry,core.option.Try.branch,run]

#print axioms keeps_possible
#print axioms gather_run
end ScriptWalk
