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
variable {files : Files} {base : String} {closed : Bool} {start : List String} {G N T : Type}

/-- The names of this part are UTF-8. -/
def spelled : Shown → Prop
  | .file n _ => n.isSome = true
  | .format (some (b,l)) => b.isSome = true ∧ l.isSome = true
  | .dir p | .include p => p.isSome = true
  | _ => True

/-- The directories that scripts added and what was made of the parts so far, after one more part. With `-nostdlib` a SEARCH_DIR adds
nothing. -/
def after {T : Type} (add : Shown → T → T) (base : String) (closed : Bool) (x : Shown) (st : List String × T) : List String × T :=
  match x with
  | .dir (some p) => (st.1 ++ if closed then [] else [rooted base p],st.2)
  | x => (st.1,add x st.2)

/-- What the reader makes of several parts. -/
def all {T : Type} (add : Shown → T → T) (xs : List Shown) (t : T) : T := xs.foldl (fun t x => add x t) t

/-- What the reader does. `state` gives the directories that scripts added behind `start`, and what it made of the parts so far, which begins
with `zero`. It can take `room` more parts and scripts, and starts with room for `most`. -/
structure Keeps {T : Type} (files : Files) (base : String) (closed : Bool) (start : List String) (inst : Gather G N)
    (state : G → List String × T) (zero : T) (add : Shown → T → T) (room : G → Nat) (most : Nat) : Prop where
  /-- It starts a script without parts. -/
  fresh : ∀ more : List String, more.length ≤ most → ∃ g, state g = (more,zero) ∧ most ≤ room g
  takes : ∀ g src text item, spelled (view text item) → (∀ w, item ≠ .Include w) → 0 < room g →
    ∃ g', inst.take g src text item = ok (.Ok (),g') ∧ state g' = after add base closed (view text item) (state g) ∧ room g ≤ room g' + 1
  /-- For an INCLUDE it reads the first file with this name in the working directory and the directories so far. -/
  includes : ∀ g text w n q b, textOf text w = some n → 0 < room g →
    (locate (fun _ => pure true) (start ++ (state g).1) n false : Snapshot _).run files = .ok q → files.read q = some b → b.size ≤ Usize.max →
    ∃ g' v s, inst.include g text w = ok (some (v,s),g') ∧ raw v.val = b.data.toList ∧ state g' = state g ∧ room g ≤ room g' + 1

/-- No library script has more than `most` bytes. -/
def Short (files : Files) (most : Nat) : Prop :=
  ∀ q (src : String), files.read q = some src.toByteArray → (LinkReference.ScriptSource.libraryWords src).isSome → src.utf8ByteSize ≤ most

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
    (take : inst.take g src text item = ok (.Ok (),g')) (plus : k + 1#usize = ok j) (plus' : k.wrapping_add 1#usize = j) :
    gather_from inst g src text items k depth left = gather_from inst g' src text items j depth left := by
  have same : take_until_include_loop inst g src text items k = take_until_include_loop inst g' src text items j := by
    have inside : k < Slice.len items := by scalar_tac
    have body : take_until_include_loop.body inst src text items g k = ok (.cont (g',j)) := by
      unfold take_until_include_loop.body
      simp only [inside,ite_true,at_,Std.bind_ok,Std.bind_tc_ok]
      cases item with
      | Include w => exact absurd rfl (no w)
      | _ =>
        simp only [Std.bind_ok,Std.bind_tc_ok,Bool.false_eq_true,ite_false,take,uncurry,core.result.Result.ok,core.option.Try.branch,lift,plus,plus']
    conv => lhs; unfold take_until_include_loop; rw [loop.eq_def]
    simp only [body,Std.bind_ok,Std.bind_tc_ok]
    rfl
  rw [gather_from.eq_def,gather_from.eq_def inst g']
  simp only [take_until_include,same]

variable {inst : Gather G N} {state : G → List String × T} {zero : T} {add : Shown → T → T} {room : G → Nat} {most : Nat}

/-- Parts that are neither SEARCH_DIR nor INCLUDE. -/
private def plain (x : Shown) : Prop := spelled x ∧ (∀ p, x ≠ .dir p) ∧ ∀ p, x ≠ .include p

private theorem many (keeps : Keeps files base closed start inst state zero add room most)
    {src : Option N} {text : Slice Std.U8} {items : Slice Item} {depth left : Std.Usize} {more : List String} {acc : T} (xs : List Shown) {ys : List Shown}
    (each : ∀ x ∈ xs, plain x) {g : G} {k : Std.Usize} (parts : (items.val.drop k.val).map (view text) = xs ++ ys) (has : state g = (more,acc))
    (enough : xs.length ≤ room g) :
    ∃ g' j, gather_from inst g src text items k depth left = gather_from inst g' src text items j depth left ∧
      (items.val.drop j.val).map (view text) = ys ∧ state g' = (more,all add xs acc) ∧ j.val = k.val + xs.length ∧ k.val + xs.length ≤ max k.val items.val.length ∧
      room g ≤ room g' + xs.length := by
  induction xs generalizing g k acc with
  | nil => exact ⟨g,k,rfl,parts,has,rfl,by simp,by simp⟩
  | cons x xs ih =>
    simp only [List.length_cons] at enough
    obtain ⟨item,j,lt,at_,is,plus,plus',jv,rest⟩ := next parts
    obtain ⟨good,dir,inc⟩ := each x (by simp)
    have no : ∀ w, item ≠ .Include w := by rintro w rfl; exact inc _ is.symm
    obtain ⟨g₁,take,has₁,room₁⟩ := keeps.takes g src text item (is ▸ good) no (by omega)
    have has₁ : state g₁ = (more,add x acc) := by
      rw [has₁,is,has]
      cases x with
      | dir p => exact absurd rfl (dir p)
      | _ => rfl
    obtain ⟨g₂,k₂,same,rest,has₂,k₂v,inside,room₂⟩ := ih (fun y m => each y (by simp [m])) rest has₁ (by omega)
    exact ⟨g₂,k₂,(step lt at_ no take plus plus').trans same,rest,has₂,by simp only [List.length_cons]; omega,
      by simp only [List.length_cons]; omega,by simp only [List.length_cons]; omega⟩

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

/-- A script with `n` more scripts in it, from the part `k` on. No script has more than `long` bytes. -/
theorem walk (keeps : Keeps files base closed start inst state zero add room most)
    (small : ∀ p b, files.read p = some b → b.size ≤ Usize.max) {long : Nat} (short : Short files long) {d n : Nat} {more last : List String}
    {cs out : List Command} (h : Gathers files base closed start d n more cs last out) (known_ : ∀ c ∈ out, known c = true)
    {src : Option N} {text : Slice Std.U8} {items : Slice Item} {g : G} {k depth left : Std.Usize} {acc : T}
    (parts : (items.val.drop k.val).map (view text) = cs.flatMap saying) (has : state g = (more,acc)) (deep : d ≤ depth.val) (few : n ≤ left.val)
    (enough : items.val.length - k.val + n * (long+1) ≤ room g) :
    ∃ g' rest, gather_from inst g src text items k depth left = ok (some rest,g') ∧ rest.val + n = left.val ∧
      state g' = (last,all add (out.flatMap saying) acc) ∧ room g ≤ room g' + (items.val.length - k.val + n * (long+1)) := by
  induction h generalizing src text items g k depth left acc with
  | nil =>
    have past : items.val.length ≤ k.val := by simpa using parts
    refine ⟨g,left,?_,rfl,has,by omega⟩
    have stop : ¬ k < Slice.len items := by scalar_tac
    have ends : k ≥ Slice.len items := by scalar_tac
    have loops : take_until_include_loop inst g src text items k = ok (some k,g) := by
      unfold take_until_include_loop
      rw [loop.eq_def]
      simp only [take_until_include_loop.body,stop,ite_false,Std.bind_ok,Std.bind_tc_ok]
    rw [gather_from.eq_def]
    simp only [take_until_include,loops,Std.bind_ok,Std.bind_tc_ok,uncurry,core.option.Try.branch,ends,ite_true]
  | @dir _ _ more p cs _ _ _ ih =>
    obtain ⟨item,j,lt,at_,is,plus,plus',jv,rest⟩ := next (x := .dir (some p)) (xs := cs.flatMap saying) parts
    have no : ∀ w, item ≠ .Include w := by rintro w rfl; cases is
    obtain ⟨g₁,take,has₁,room₁⟩ := keeps.takes g src text item (by rw [is]; rfl) no (by omega)
    rw [is,has] at has₁
    rw [step lt at_ no take plus plus']
    obtain ⟨g₂,r,run,count,has₂,room₂⟩ := ih known_ rest has₁ deep few (by omega)
    exact ⟨g₂,r,run,count,has₂,by omega⟩
  | @other _ _ _ c cs _ _ no _ ih =>
    have count_ : (saying c).length ≤ items.val.length - k.val := by
      have := congrArg List.length parts
      simp only [List.length_map,List.length_drop,List.flatMap_cons,List.length_append] at this
      omega
    obtain ⟨g₁,j,same,rest,has₁,jv,_,room₁⟩ := many keeps (src := src) (depth := depth) (left := left) (saying c) (plain_saying no) parts has (by omega)
    rw [same]
    obtain ⟨g₂,r,run,count,has₂,room₂⟩ := ih (fun c m => known_ c (by simp [m])) rest has₁ deep few (by omega)
    exact ⟨g₂,r,run,count,by rw [has₂]; simp [all],by omega⟩
  | @«include» d i j more called q source ts inner cs mid last x y found read_ words_ commands_ one two ih ih' =>
    have split_ : (1+i+j) * (long+1) = (long+1) + i * (long+1) + j * (long+1) := by ring
    rw [split_] at enough ⊢
    obtain ⟨item,k',lt,at_,is,plus,plus',kv,rest⟩ := next (x := .include (some called)) (xs := cs.flatMap saying) parts
    obtain ⟨w,rfl,word⟩ : ∃ w, item = .Include w ∧ textOf text w = some called := by
      cases item with
      | Include w => exact ⟨w,rfl,by simpa [view] using is⟩
      | _ => cases is
    have file := text_read read_
    have size := small _ _ file
    obtain ⟨g₁,v,s,run,same,has₁,room₁⟩ := keeps.includes g text w called q _ word (by omega) (by rw [has]; exact found) file size
    have knows : ∀ c ∈ x, known c = true := fun c m => known_ c (by simp [m])
    have brief := short q _ file (by rw [words_]; rfl)
    obtain ⟨text',items',bytes',reads,count_,views⟩ := source_run size words_ commands_ (one.all_known knows)
    have whole : alloc.vec.Vec.deref v = text' := by
      apply Slice.ext
      apply raw_injective
      rw [show (alloc.vec.Vec.deref v).val = v.val from Slice.from_val _ _,same,bytes']
    have vals : (alloc.vec.Vec.deref items').val = items'.val := Slice.from_val _ _
    obtain ⟨depth',minus,wraps,below⟩ := taken depth (by scalar_tac)
    obtain ⟨left',minus',wraps',below'⟩ := taken left (by scalar_tac)
    obtain ⟨g₂,r,run₂,count,has₂,room₂⟩ := ih knows (src := some s) (text := text') (items := alloc.vec.Vec.deref items') (k := 0#usize) (depth := depth') (left := left')
      (by rw [vals]; simpa using views) (has₁.trans has) (by scalar_tac) (by scalar_tac)
      (by rw [vals]; simp only [UScalar.ofNatCore_val_eq]; omega)
    rw [vals] at room₂
    simp only [UScalar.ofNatCore_val_eq] at room₂
    obtain ⟨g₃,r',run₃,count',has₃,room₃⟩ := ih' (fun c m => known_ c (by simp [m])) (src := src) (depth := depth) (left := r) rest has₂ deep (by scalar_tac)
      (by omega)
    refine ⟨g₃,r',?_,by scalar_tac,by rw [has₃]; simp [all],by omega⟩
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

/-- How many directories the scripts add at most. -/
theorem few_dirs (small : ∀ p b, files.read p = some b → b.size ≤ Usize.max) {long : Nat} (short : Short files long) {d n : Nat}
    {more last : List String} {cs out : List Command} (h : Gathers files base closed start d n more cs last out) (known_ : ∀ c ∈ out, known c = true) :
    last.length ≤ more.length + (cs.flatMap saying).length + n * (long+1) := by
  induction h with
  | nil => simp
  | @dir _ _ more p cs _ _ _ ih =>
    have := ih known_
    simp only [List.length_append,List.flatMap_cons] at this ⊢
    have one : (if closed then [] else [rooted base p]).length ≤ 1 := by split <;> simp
    have two : (saying (.dir p)).length = 1 := rfl
    omega
  | other _ _ ih =>
    have := ih fun c m => known_ c (by simp [m])
    simp only [List.length_append,List.flatMap_cons] at this ⊢
    omega
  | @«include» d i j more called q source ts inner cs mid last x y found read_ words_ commands_ one two ih ih' =>
    have knows : ∀ c ∈ x, known c = true := fun c m => known_ c (by simp [m])
    have a := ih knows
    have b := ih' fun c m => known_ c (by simp [m])
    have file := text_read read_
    have brief := short q _ file (by rw [words_]; rfl)
    obtain ⟨_,items,_,_,count_,views⟩ := source_run (small _ _ file) words_ commands_ (one.all_known knows)
    have same := congrArg List.length views
    simp only [List.length_map] at same
    have split_ : (1+i+j) * (long+1) = (long+1) + i * (long+1) + j * (long+1) := by ring
    simp only [List.length_append,List.flatMap_cons] at b ⊢
    rw [split_]
    omega

/-- **All commands of a script.** Bald's reader comes to the same directories as the reference, and gets the same commands in the same order. -/
theorem gather_run (keeps : Keeps files base closed start inst state zero add room most)
    (small : ∀ p b, files.read p = some b → b.size ≤ Usize.max) {long : Nat} (short : Short files long) {n : Nat} {more last : List String}
    {cs out : List Command} (h : Gathers files base closed start 64 n more cs last out) (few : n ≤ 1000) (known_ : ∀ c ∈ out, known c = true)
    {text : Slice Std.U8} {items : alloc.vec.Vec Item} (reads : read text = ok (some items)) (count_ : items.val.length ≤ long)
    (parts : items.val.map (view text) = cs.flatMap saying) {g : G} (has : state g = (more,zero)) (enough : 1001 * (long+1) ≤ room g) :
    ∃ g', gather inst g text = ok (.Ok (),g') ∧ state g' = (last,all add (out.flatMap saying) zero) := by
  have vals : (alloc.vec.Vec.deref items).val = items.val := Slice.from_val _ _
  have total : n * (long+1) ≤ 1000 * (long+1) := Nat.mul_le_mul_right _ few
  obtain ⟨g',r,run,_,has,_⟩ := walk keeps small short h known_ (src := none) (text := text) (items := alloc.vec.Vec.deref items) (k := 0#usize) (depth := DEPTH) (left := FILES)
    (by rw [vals]; simpa using parts) has (by simp [DEPTH]) (by simpa [FILES] using few) (by rw [vals]; omega)
  refine ⟨g',?_,has⟩
  unfold gather
  rw [reads]
  simp only [Std.bind_ok,Std.bind_tc_ok,uncurry,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,run]

#print axioms gather_run
#print axioms few_dirs
end ScriptWalk
