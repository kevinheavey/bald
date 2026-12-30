import WasmCustomGather
import PartialLoop

/-! Which custom sections of the inputs go into the output. `rows` lists them as the claim does (`Link.contributions`), if Bald's objects have the
custom sections of their files. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_customs WasmLink.Meaning WasmCustomNames WasmCustomParts
namespace WasmCustomRows
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false

variable {σ : Type} [Foreign σ] [Calls σ]
local notation "Object" => bald_wasm_object.object.Object
local notation "Custom" => bald_wasm_object.object.Custom
abbrev Walk (T : Type) := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter T)

theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {r : β} (h : (m >>= f) = ok r) : ∃ x, m = ok x ∧ f x = ok r := by
  cases m using Result.cases <;> simp_all
theorem equal {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

theorem plus {x y : Std.Usize} (h : x + 1#usize = ok y ∨ lift (Std.Usize.wrapping_add x 1#usize) = ok y) (room : x.val + 1 ≤ Std.Usize.max) : y.val = x.val+1 := by
  obtain ⟨z,run,same,is⟩ := Straight.plusSize x 1#usize (by simpa using room)
  rcases h with h | h
  · rw [← equal (run.symm.trans h)]; simpa using is
  · rw [← equal h,same]; simpa using is

/-- The next item of a slice, with its place. -/
theorem next_place {T : Type} {s : Slice T} {i : Nat} {n : Std.Usize} (at_ : n.val = i) {o it'}
    (run : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.traits.iterator.IteratorSliceIter T) (⟨⟨s,i⟩,n⟩ : Walk T) = ok (o,it')) :
    match s.val[i]? with
    | some x => o = some (n,x) ∧ ∃ m : Std.Usize, m.val = i+1 ∧ it' = ⟨⟨s,i+1⟩,m⟩
    | none => o = none := by
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at run
  obtain ⟨⟨x,inner⟩,step,run⟩ := unbind run
  have step : core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (x,inner) := step
  unfold core.slice.iter.IteratorSliceIter.next at step
  by_cases lt : i < s.val.length
  · rw [dite_eq_left (show i < s.len.val by simpa using lt)] at step
    rw [List.getElem?_eq_getElem lt]
    have step := equal step
    simp only [Prod.mk.injEq] at step
    obtain ⟨rfl,rfl⟩ := step
    obtain ⟨m,add,run⟩ := unbind run
    have run := equal run
    simp only [Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    refine ⟨rfl,m,?_,rfl⟩
    have := s.property
    rw [plus (by first | exact .inl add | exact .inr add) (by show n.val+1 ≤ _; omega)]; exact congrArg (·+1) at_
  · rw [dite_eq_right (show ¬i < s.len.val by simpa using lt)] at step
    rw [List.getElem?_eq_none (by omega)]
    have step := equal step
    simp only [Prod.mk.injEq] at step
    obtain ⟨rfl,rfl⟩ := step
    exact (congrArg Prod.fst (equal run)).symm

/-- The bytes of a name. -/
noncomputable def text (s : String) : Str := open Classical in
  if h : ∃ b, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok b then h.choose else toStr ""

theorem text_ok {s : String} {b : Str} (h : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok b) : text s = b := by
  have there : ∃ b, alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s = ok b := ⟨b,h⟩
  unfold text
  rw [dite_eq_left there]
  exact equal (there.choose_spec.symm.trans h)

/-- Whether a section stays. -/
noncomputable def Stays (kept : Str → Bool) (c : Custom) : Bool := !c.chunk.discarded && kept (text c.«name»)

/-- The places of what stays in one object, from place `i` on. -/
noncomputable def placesIn (kept : Str → Bool) (owner : Nat) (cs : List Custom) : List (Nat × Nat) :=
  cs.zipIdx.filterMap fun (c,i) => if Stays kept c then some (owner,i) else none

def row (r : Std.Usize × Std.Usize) : Nat × Nat := (r.1.val,r.2.val)

variable {T : Type} {inst : core.ops.function.Fn T Str Bool} {keep : T} {kept : Str → Bool}

theorem object_ok (law : ∀ s b, inst.call keep s = ok b → b = kept s) {owner : Std.Usize} {cs : Slice Custom} {before after : alloc.vec.Vec (Std.Usize × Std.Usize)}
    (run : rows.rows_loop0_loop0 inst ⟨⟨cs,0⟩,0#usize⟩ keep before owner = ok after) :
    after.val.map row = before.val.map row++placesIn kept owner.val cs.val := by
  unfold rows.rows_loop0_loop0 at run
  refine PartialLoop.returns (inv := fun x : Walk Custom × alloc.vec.Vec (Std.Usize × Std.Usize) =>
      ∃ i n, x.1 = ⟨⟨cs,i⟩,n⟩ ∧ n.val = i ∧ x.2.val.map row = before.val.map row++placesIn kept owner.val (cs.val.take i))
    (post := fun v => v.val.map row = before.val.map row++placesIn kept owner.val cs.val) ?_ ⟨0,0#usize,rfl,rfl,by simp [placesIn]⟩ run
  rintro ⟨_,acc⟩ r ⟨i,n,rfl,at_,has⟩ step
  simp only [uncurry] at step
  unfold rows.rows_loop0_loop0.body at step
  obtain ⟨⟨o,it'⟩,hn,step⟩ := unbind step
  have next := next_place at_ hn
  dsimp only at has
  cases here : cs.val[i]? with
  | none =>
    rw [here] at next
    cases next
    cases equal step
    rwa [List.take_of_length_le (List.getElem?_eq_none_iff.mp here)] at has
  | some c =>
    rw [here] at next
    obtain ⟨rfl,m,hm,rfl⟩ := next
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have grown : placesIn kept owner.val (cs.val.take (i+1)) = placesIn kept owner.val (cs.val.take i)++if Stays kept c then [(owner.val,i)] else [] := by
      unfold placesIn
      rw [List.take_succ_eq_append_getElem lt,is,List.zipIdx_append,List.filterMap_append]
      congr 1
      simp only [List.zipIdx_cons,List.zipIdx_nil,List.filterMap_cons,List.filterMap_nil,List.length_take,Nat.min_eq_left (Nat.le_of_lt lt),Nat.zero_add]
      split <;> simp_all
    simp only [uncurry] at step
    have skip : Stays kept c = false → acc.val.map row = before.val.map row++placesIn kept owner.val (cs.val.take (i+1)) := fun no => by
      rw [grown,no]; simpa using has
    split at step
    · next gone =>
      cases equal step
      exact ⟨i+1,m,rfl,hm,skip (by simp [Stays,gone])⟩
    · next there =>
      obtain ⟨s,hs,step⟩ := unbind step
      obtain ⟨b,hb,step⟩ := unbind step
      have stays : Stays kept c = b := by
        have := law _ _ hb
        simp only [Stays,text_ok hs,← this,show c.chunk.discarded = false by simpa using there]; rfl
      split at step
      · next yes =>
        obtain ⟨acc',hp,step⟩ := unbind step
        cases equal step
        refine ⟨i+1,m,rfl,hm,?_⟩
        dsimp only
        rw [(PartialLoop.pushed _ hp : acc'.val = _),List.map_append,has,grown,stays,yes]
        simp [row,at_]
      · next no =>
        cases equal step
        exact ⟨i+1,m,rfl,hm,skip (stays.trans (by simpa using no))⟩

/-- **Every section that stays is listed**, by object and place. -/
theorem rows_ok (law : ∀ s b, inst.call keep s = ok b → b = kept s) {objects : Slice Object} {active : Slice Bool} {out : alloc.vec.Vec (Std.Usize × Std.Usize)}
    (run : rows.rows inst objects active keep = ok out) :
    out.val.map row = objects.val.zipIdx.flatMap fun (o,oi) => if active.val[oi]? = some true then placesIn kept oi o.custom.val else [] := by
  unfold rows.rows at run
  obtain ⟨it,hi,run⟩ := unbind run
  cases equal hi
  obtain ⟨it,hi,run⟩ := unbind run
  cases equal hi
  unfold rows.rows_loop0 at run
  let part (l : List Object) := l.zipIdx.flatMap fun (o,oi) => if active.val[oi]? = some true then placesIn kept oi o.custom.val else []
  refine PartialLoop.returns (inv := fun x : Walk Object × alloc.vec.Vec (Std.Usize × Std.Usize) =>
      ∃ i n, x.1 = ⟨⟨objects,i⟩,n⟩ ∧ n.val = i ∧ x.2.val.map row = part (objects.val.take i))
    (post := fun v => v.val.map row = part objects.val) ?_ ⟨0,0#usize,rfl,rfl,by simp [part,alloc.vec.Vec.new]⟩ run
  rintro ⟨_,acc⟩ r ⟨i,n,rfl,at_,has⟩ step
  simp only [uncurry] at step
  unfold rows.rows_loop0.body at step
  obtain ⟨⟨o,it'⟩,hn,step⟩ := unbind step
  have next := next_place at_ hn
  dsimp only at has
  cases here : objects.val[i]? with
  | none =>
    rw [here] at next
    cases next
    cases equal step
    rwa [List.take_of_length_le (List.getElem?_eq_none_iff.mp here)] at has
  | some c =>
    rw [here] at next
    obtain ⟨rfl,m,hm,rfl⟩ := next
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
    have grown : part (objects.val.take (i+1)) = part (objects.val.take i)++if active.val[i]? = some true then placesIn kept i c.custom.val else [] := by
      simp only [part]
      rw [List.take_succ_eq_append_getElem lt,is,List.zipIdx_append,List.flatMap_append]
      simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]
    simp only [uncurry] at step
    obtain ⟨b,hb,step⟩ := unbind step
    have flag : active.val[i]? = some b := by
      unfold Slice.index_usize at hb
      rw [← at_]
      split at hb
      · simp at hb
      · next h => rw [equal hb] at h; simpa using h
    split at step
    · next yes =>
      obtain ⟨it1,h1,step⟩ := unbind step
      cases equal h1
      obtain ⟨it2,h2,step⟩ := unbind step
      cases equal h2
      obtain ⟨acc',ha,step⟩ := unbind step
      cases equal step
      refine ⟨i+1,m,rfl,hm,?_⟩
      dsimp only
      rw [object_ok law ha,has,grown,flag,yes,at_]
      simp [alloc.vec.Vec.deref]
    · next no =>
      cases equal step
      refine ⟨i+1,m,rfl,hm,?_⟩
      dsimp only
      rw [has,grown,flag,show b = false by simpa using no]
      simp

/-! ## The claim's list -/

/-- What Bald's reader takes out of a file, rather than keep it as a custom section. The rest of `consumed` is up to the options. -/
def taken (n : String) : Bool :=
  ["linking", "name", "producers", "target_features", "dylink.0"].contains n || n.startsWith "reloc."

/-- The custom sections of file `f` that it keeps, with their positions there. -/
def readOf (l : Link) (f : Nat) : List (WasmLink.Custom × Nat) :=
  ((l.files[f]?.map (·.module.customs)).getD #[]).toList.zipIdx.filter fun x => !taken x.1.name

/-- A custom section of Bald's is this one of file `f`. -/
def Same (l : Link) (f : Nat) (c : Custom) (x : WasmLink.Custom × Nat) : Prop :=
  Named x.1.name (text c.«name») ∧ c.chunk.bytes.val.length = x.1.data.size ∧ c.chunk.discarded = !l.keeps f (.custom x.2)

/-- What the reader and the choice of members owe: the active objects are the files of the link, in order, with their custom sections. The object
with the linker's own definitions is no file, and has none. -/
structure Reads (l : Link) (file : Nat → Option Nat) (objects : List Object) (active : List Bool) : Prop where
  order : (objects.zipIdx.filterMap fun (_,oi) => if active[oi]? = some true then file oi else none) = l.listed
  same : ∀ oi o, objects[oi]? = some o → active[oi]? = some true → ∀ f, file oi = some f → List.Forall₂ (Same l f) o.custom.val (readOf l f)
  own : ∀ oi o, objects[oi]? = some o → active[oi]? = some true → file oi = none → o.custom.val = []

/-- What the options say, in terms of the claim. `keep_ok` in [WasmPatchKeep](WasmPatchKeep.lean) proves it of `Options::keep_custom`. -/
def Keeps (strip : WasmLink.Strip) (kept : Str → Bool) : Prop :=
  ∀ n label, Named n label → kept label = !(n == ".llvmbc" || n == ".llvmcmd" || (strip != .nothing && n.startsWith ".debug_"))

private theorem consumed_split (n : String) : consumed n = (taken n || n == ".llvmbc" || n == ".llvmcmd") := by
  unfold consumed taken
  simp only [List.contains_cons,List.contains_nil,Bool.or_false]
  cases n == "linking" <;> cases n == "name" <;> cases n == "producers" <;> cases n == "target_features" <;> cases n == "dylink.0" <;>
    cases n == ".llvmbc" <;> cases n == ".llvmcmd" <;> cases n.startsWith "reloc." <;> rfl

/-- Where the section in a row is in the link: its file, and its position there. -/
def placeOf (l : Link) (file : Nat → Option Nat) (r : Nat × Nat) : Nat × Nat :=
  let f := (file r.1).getD 0
  (f,((readOf l f)[r.2]?.map (·.2)).getD 0)

noncomputable def nameOf (objects : List Object) (r : Nat × Nat) : Str := ((objects[r.1]?.bind (·.custom.val[r.2]?)).map fun c => text c.«name»).getD (toStr "")
def sizeOf (objects : List Object) (r : Nat × Nat) : Nat := ((objects[r.1]?.bind (·.custom.val[r.2]?)).map (·.chunk.bytes.val.length)).getD 0

/-- A row of the claim says the same as one of Bald's. -/
def Row (l : Link) (file : Nat → Option Nat) (objects : List Object) (r : Nat × Nat) (x : Nat × Nat × String × Nat) : Prop :=
  (x.1,x.2.1) = placeOf l file r ∧ Named x.2.2.1 (nameOf objects r) ∧ x.2.2.2 = sizeOf objects r

private theorem file_rows {l : Link} {file : Nat → Option Nat} {objects : List Object} {strip} (keeps : Keeps strip kept) {oi : Nat} {o : Object} (there : objects[oi]? = some o)
    {f : Nat} (is : file oi = some f) (same : List.Forall₂ (Same l f) o.custom.val (readOf l f)) :
    List.Forall₂ (Row l file objects) (placesIn kept oi o.custom.val)
      (((l.files[f]?.map (·.module.customs)).getD #[]).toList.zipIdx.filterMap fun (c,i) =>
        if consumed c.name ∨ (strip ≠ .nothing ∧ c.name.startsWith ".debug_") ∨ !l.keeps f (.custom i) then none else some (f,i,c.name,c.data.size)) := by
  -- First drop what the reader takes.
  have first : (((l.files[f]?.map (·.module.customs)).getD #[]).toList.zipIdx.filterMap fun (c,i) =>
      if consumed c.name ∨ (strip ≠ .nothing ∧ c.name.startsWith ".debug_") ∨ !l.keeps f (.custom i) then none else some (f,i,c.name,c.data.size)) =
      (readOf l f).filterMap fun (c,i) =>
        if (c.name == ".llvmbc" || c.name == ".llvmcmd" || (strip != .nothing && c.name.startsWith ".debug_")) || !l.keeps f (.custom i) then none
        else some (f,i,c.name,c.data.size) := by
    unfold readOf
    rw [List.filterMap_filter]
    refine List.filterMap_congr fun ⟨c,i⟩ _ => ?_
    dsimp only
    rw [consumed_split]
    cases taken c.name <;> cases c.name == ".llvmbc" <;> cases c.name == ".llvmcmd" <;> cases c.name.startsWith ".debug_" <;> cases l.keeps f (.custom i) <;>
      cases strip <;> rfl
  rw [first]
  -- Then go through both lists together, from place `i` on.
  have go : ∀ {cs : List Custom} {xs : List (WasmLink.Custom × Nat)}, List.Forall₂ (Same l f) cs xs → ∀ i, o.custom.val.drop i = cs → (readOf l f).drop i = xs →
      List.Forall₂ (Row l file objects) ((cs.zipIdx i).filterMap fun (c,i) => if Stays kept c then some (oi,i) else none)
        (xs.filterMap fun (c,i) =>
          if (c.name == ".llvmbc" || c.name == ".llvmcmd" || (strip != .nothing && c.name.startsWith ".debug_")) || !l.keeps f (.custom i) then none
          else some (f,i,c.name,c.data.size)) := by
    intro cs xs h
    induction h with
    | nil => intro i _ _; exact .nil
    | @cons c x cs xs one rest ih =>
      intro i h1 h2
      have t1 : o.custom.val[i]? = some c := by rw [← List.head?_drop,h1]; rfl
      have t2 : (readOf l f)[i]? = some x := by rw [← List.head?_drop,h2]; rfl
      have later := ih (i+1) (by rw [← List.tail_drop,h1]; rfl) (by rw [← List.tail_drop,h2]; rfl)
      obtain ⟨named,size,gone⟩ := one
      obtain ⟨m,at_⟩ := x
      have stays : Stays kept c = !((m.name == ".llvmbc" || m.name == ".llvmcmd" || (strip != .nothing && m.name.startsWith ".debug_")) || !l.keeps f (.custom at_)) := by
        unfold Stays
        rw [keeps _ _ named,gone]
        cases l.keeps f (.custom at_) <;> simp
      rw [List.zipIdx_cons,List.filterMap_cons,List.filterMap_cons]
      dsimp only
      rw [stays]
      cases (m.name == ".llvmbc" || m.name == ".llvmcmd" || (strip != .nothing && m.name.startsWith ".debug_")) || !l.keeps f (.custom at_) with
      | true => exact later
      | false =>
        refine .cons ⟨?_,?_,?_⟩ later
        · simp [placeOf,is,t2]
        · simpa [nameOf,there,t1] using named
        · simp [sizeOf,there,t1,size]
  exact go same 0 rfl rfl

/-- **The list is the claim's.** -/
theorem contributions_ok {l : Link} {strip} {file : Nat → Option Nat} {objects : Slice Object} {active : Slice Bool} {out : alloc.vec.Vec (Std.Usize × Std.Usize)}
    (law : ∀ s b, inst.call keep s = ok b → b = kept s) (keeps : Keeps strip kept) (reads : Reads l file objects.val active.val)
    (run : rows.rows inst objects active keep = ok out) :
    List.Forall₂ (Row l file objects.val) (out.val.map row) (l.contributions strip) := by
  rw [rows_ok law run]
  unfold Link.contributions
  rw [← reads.order]
  have go : ∀ (os : List Object) i, objects.val.drop i = os →
      List.Forall₂ (Row l file objects.val) ((os.zipIdx i).flatMap fun (o,oi) => if active.val[oi]? = some true then placesIn kept oi o.custom.val else [])
        (((os.zipIdx i).filterMap fun (_,oi) => if active.val[oi]? = some true then file oi else none).flatMap fun f =>
          ((l.files[f]?.map (·.module.customs)).getD #[]).toList.zipIdx.filterMap fun (c,i) =>
            if consumed c.name ∨ (strip ≠ .nothing ∧ c.name.startsWith ".debug_") ∨ !l.keeps f (.custom i) then none else some (f,i,c.name,c.data.size)) := by
    intro os
    induction os with
    | nil => intro i _; exact .nil
    | cons o os ih =>
      intro i h
      have there : objects.val[i]? = some o := by rw [← List.head?_drop,h]; rfl
      have later := ih (i+1) (by rw [← List.tail_drop,h]; rfl)
      rw [List.zipIdx_cons,List.flatMap_cons,List.filterMap_cons]
      by_cases on : active.val[i]? = some true
      · simp only [on,ite_true]
        cases f : file i with
        | none =>
          rw [reads.own i o there on f]
          exact later
        | some f' =>
          simp only [List.flatMap_cons]
          exact List.rel_append (file_rows keeps there f (reads.same i o there on f' f)) later
      · simp only [on,ite_false,List.nil_append]
        exact later
  exact go objects.val 0 rfl

/-- **Those of one name are what `customs_exact` asks for**, whatever the linker has filled in. -/
theorem named_rows {l : Link} {strip} {file : Nat → Option Nat} {objects : List Object} {rows : List (Nat × Nat)}
    (list : List.Forall₂ (Row l file objects) rows (l.contributions strip)) {n : String} {label : Str} (named : Named n label) {contents : Nat × Nat → Buffer}
    (sizes : ∀ r ∈ rows, (contents r).val.length = sizeOf objects r) :
    (((rows.map fun r => ((placeOf l file r).1,(placeOf l file r).2,nameOf objects r,contents r)).filter (·.2.2.1 = label)).map fun r => (r.1,r.2.1,r.2.2.2.val.length)) =
      rowsOf n (l.contributions strip) := by
  generalize l.contributions strip = xs at list
  unfold rowsOf
  induction list with
  | nil => rfl
  | @cons r x rows xs one rest ih =>
    obtain ⟨at_,called,size⟩ := one
    have ih := ih fun r m => sizes r (List.mem_cons_of_mem _ m)
    have same : nameOf objects r = label ↔ x.2.2.1 = n := by
      constructor
      · intro e; rw [e] at called; exact called.trans named.symm
      · intro e
        rw [e] at called
        have := called.letters.symm.trans named.letters
        exact Slice.ext _ _ ((List.map_inj_right fun _ _ => UScalar.eq_of_val_eq).mp this)
    rw [List.map_cons,List.filter_cons,List.filterMap_cons]
    by_cases e : nameOf objects r = label
    · have e' := same.mp e
      simp only [e,e',decide_true,ite_true,List.map_cons]
      rw [ih,← at_,sizes r List.mem_cons_self,size]
    · have e' := mt same.mpr e
      simp only [e,e',decide_false,Bool.false_eq_true,ite_false]
      exact ih

/-- **The joined sections.** Each name that the claim joins has a section, in which the contents of every input's section are where the claim looks for them.
`patched` has these contents, by the rows of `rows`. Only debug strings are in pools. -/
theorem joins_ok {l : Link} {strip} {file : Nat → Option Nat} {objects : Slice Object} {active : Slice Bool} {out : alloc.vec.Vec (Std.Usize × Std.Usize)}
    (law : ∀ s b, inst.call keep s = ok b → b = kept s) (keeps : Keeps strip kept) (reads : Reads l file objects.val active.val)
    (listed : rows.rows inst objects active keep = ok out)
    {patched : Nat × Nat → Buffer} (sizes : ∀ r ∈ out.val.map row, (patched r).val.length = sizeOf objects.val r)
    {pooled : Nat × Nat → Option Std.U32} (pools : ∀ r n, Named n (nameOf objects.val r) → n.startsWith ".debug_" = false → pooled r = none)
    {I₁ : Type} {it₁ : core.iter.traits.iterator.Iterator I₁ Sized} {i₁}
    (yields₁ : it₁.Yields i₁ ((out.val.map row).map (sized (fun r => ((placeOf l file r).1,(placeOf l file r).2,nameOf objects.val r,patched r)) pooled)))
    {starts : alloc.vec.Vec Std.U32} (placed : parts.places it₁ i₁ = ok (some starts))
    {I₂ : Type} {it₂ : core.iter.traits.iterator.Iterator I₂ Input} {i₂}
    (yields₂ : it₂.Yields i₂ (((out.val.map row).zip starts.val).map (filled (fun r => ((placeOf l file r).1,(placeOf l file r).2,nameOf objects.val r,patched r)) pooled)))
    {v : alloc.vec.Vec Section} (ran : parts.gather it₂ i₂ = ok v) (count : 2*out.val.length < Std.Usize.max)
    {j : Join} (mem : j ∈ l.joins strip) (plain : j.name.startsWith ".debug_" = false) :
    ∃ s ∈ v.val, Named j.name s.«name» ∧ ∀ x ∈ j.parts, ∃ r ∈ out.val.map row, (x.file,x.custom) = placeOf l file r ∧
      ((contents s).drop x.start).take (patched r).val.length = shown (patched r).val := by
  have list := contributions_ok law keeps reads listed
  -- The name of one of its rows.
  obtain ⟨label,named⟩ : ∃ label, Named j.name label := by
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (joins_some mem)
    obtain ⟨x,hx,is⟩ := List.mem_filterMap.mp hy
    have : ∀ {xs : List (Nat × Nat × String × Nat)} {rs}, List.Forall₂ (Row l file objects.val) rs xs → x ∈ xs → ∃ r ∈ rs, Row l file objects.val r x := by
      intro xs rs h
      induction h with
      | nil => exact nofun
      | cons one _ ih =>
        intro m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_,List.mem_cons_self,one⟩
        · obtain ⟨r,mr,h⟩ := ih m; exact ⟨r,List.mem_cons_of_mem _ mr,h⟩
    obtain ⟨r,_,_,called,_⟩ := this list hx
    refine ⟨nameOf objects.val r,?_⟩
    dsimp only at is
    split at is
    · next e => rw [← e]; exact called
    · cases is
  obtain ⟨s,ms,is,parts⟩ := customs_exact mem named (rows := out.val.map row) (by simpa using named_rows list named sizes)
    (fun r _ e => pools r j.name (by have e : nameOf objects.val r = label := e; rw [e]; exact named) plain) yields₁ placed yields₂ ran (by simpa using count)
  refine ⟨s,ms,is ▸ named,fun x hx => ?_⟩
  obtain ⟨r,mr,_,h1,h2,h3⟩ := parts x hx
  exact ⟨r,mr,Prod.ext h1 h2,h3⟩

#print axioms joins_ok
#print axioms object_ok
#print axioms contributions_ok
#print axioms named_rows
#print axioms rows_ok
end WasmCustomRows
