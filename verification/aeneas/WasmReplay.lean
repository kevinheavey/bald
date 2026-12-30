import WasmLoadOrder
import PartialLoop

/-! The replay that finds the order in which wasm-ld loads files (`load_order::order`), as plain steps. Each method of `Replay` is
read backwards: if it returns, what it did is one of a few transitions of `View`, which has what the order depends on.
Files are native objects here, since LTO isn't part of the claim, and no name has several signatures. -/
open Aeneas Aeneas.Std Result bald_wasm_load_order
namespace WasmReplay
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
-- Some steps occur in only one of the overflow modes.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-! The lemmas of `ParseRun` for types that hold a `dyn Fn`, which live in a higher universe. -/

theorem bind_ok {α : Type u} {β : Type v} {m : Result α} {k : α → Result β} {r : β} :
    (Aeneas.Std.bind m k = ok r) ↔ ∃ x, m = ok x ∧ k x = ok r := by
  cases m with
  | ret x => rw [Std.bind_ok]; simp
  | vis i c => rw [Std.bind_vis]; simp
  | div => rw [Std.bind_div]; simp

theorem same {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

theorem tested {α : Type _} {c : Prop} [Decidable c] {a b : Result α} {r} (h : (if c then a else b) = ok r) :
    (c ∧ a = ok r) ∨ (¬c ∧ b = ok r) := by
  split at h
  · exact .inl ⟨‹_›,h⟩
  · exact .inr ⟨‹_›,h⟩

theorem either {α : Type _} {c : Prop} [Decidable c] {x y : α} (h : (if c then ok x else ok x) = ok y) : y = x := by
  split at h <;> exact (same h).symm

deriving instance DecidableEq for load_order.Name, load_order.Member, load_order.Parse

theorem index_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index,Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i y at_
    cases same h
    exact at_

theorem index_mut_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α} {back}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x,back)) :
    v.val[i.val]? = some x ∧ ∀ y, (back y).val = v.val.set i.val y := by
  simp only [alloc.vec.Vec.index_mut,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.index_mut,Slice.index_mut_usize] at h
  obtain ⟨⟨y,put⟩,got,h⟩ := bind_ok.mp h
  obtain ⟨z,at_,got⟩ := bind_ok.mp got
  cases same got
  cases same h
  refine ⟨?_,fun w => Slice.set_val_eq ..⟩
  simp only [Slice.index_usize] at at_
  split at at_
  · simp at at_
  · rename_i seen; cases same at_; exact seen

theorem push_vec {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases same h; simp
  · simp at h

theorem index_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} (h : Slice.index_usize v i = ok x) : v.val[i.val]? = some x := by
  simp only [Slice.index_usize] at h
  split at h
  · simp at h
  · rename_i seen; cases same h; exact seen

theorem size_usize : UScalar.size .Usize = Std.Usize.max + 1 := by
  have := Nat.two_pow_pos System.Platform.numBits
  simp only [UScalar.size,Std.Usize.max,UScalarTy.numBits,Std.Usize.numBits]; omega

theorem set_same {α : Type _} {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) : l.set i x = l := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  exact List.set_getElem_self lt

/-- One more, whether or not the addition checks for overflow. -/
theorem above {x y : Std.Usize} (h : x + 1#usize = ok y ∨ lift (Std.Usize.wrapping_add x 1#usize) = ok y) (room : x.val < Std.Usize.max) :
    y.val = x.val + 1 := by
  rcases h with h | h
  · have := UScalar.add_equiv x 1#usize
    simp only [h] at this
    simpa using this.2.1
  · cases same h
    have : UScalar.size .Usize = Std.Usize.max + 1 := size_usize
    have one : (1#usize : Std.Usize).val = 1 := rfl
    simp only [Std.Usize.wrapping_add_val_eq,one]
    exact Nat.mod_eq_of_lt (by omega)

theorem below {x y : Std.Usize} (h : x - 1#usize = ok y ∨ lift (Std.Usize.wrapping_sub x 1#usize) = ok y) (some_ : 0 < x.val) :
    y.val = x.val - 1 := by
  rcases h with h | h
  · have := UScalar.sub_equiv x 1#usize
    simp only [h] at this
    have := this.2.1
    scalar_tac
  · cases same h
    have : UScalar.size .Usize = Std.Usize.max + 1 := size_usize
    have : x.val ≤ Std.Usize.max := by scalar_tac
    have one : (1#usize : Std.Usize).val = 1 := rfl
    simp only [Std.Usize.wrapping_sub_val_eq,one]
    rw [show x.val + (UScalar.size .Usize - 1) = (x.val - 1) + UScalar.size .Usize by omega,Nat.add_mod_right]
    exact Nat.mod_eq_of_lt (by omega)

/-- Steps for each element of a list, in order. -/
inductive Each {β : Type u} {T : Type v} (step : β → T → β → Prop) : β → List T → β → Prop
  | nil (v : β) : Each step v [] v
  | cons {v v' v'' : β} {x : T} {l : List T} (one : step v x v') (rest : Each step v' l v'') : Each step v (x::l) v''

theorem Each.snoc {β : Type u} {T : Type v} {step : β → T → β → Prop} {a b c : β} {l : List T} {x : T} (h : Each step a l b) (one : step b x c) :
    Each step a (l ++ [x]) c := by
  induction h with
  | nil => exact .cons one (.nil _)
  | cons first _ ih => exact .cons first (ih one)

theorem Each.map {β : Type u} {T : Type v} {S : Type w} {step : β → S → β → Prop} {f : T → S} {a b : β} {l : List T}
    (h : Each (fun a x b => step a (f x) b) a l b) : Each step a (l.map f) b := by
  induction h with
  | nil => exact .nil _
  | cons one _ ih => exact .cons one ih

theorem Each.fold {β : Type u} {T : Type v} {f : β → T → β} {a b : β} {l : List T} (h : Each (fun a x b => b = f a x) a l b) : b = l.foldl f a := by
  induction h with
  | nil => rfl
  | cons one _ ih => rw [List.foldl_cons,← one]; exact ih

/-- What a loop over a slice did. `J` is an invariant, and `out` is how the loop returns its state. -/
theorem walks {σ : Type u} {γ : Type w} {β : Type v} {T : Type} {body : core.slice.iter.Iter T × σ → Result (ControlFlow (core.slice.iter.Iter T × σ) γ)}
    (J : σ → Prop) (look : σ → β) (out : σ → γ) (R : β → T → β → Prop)
    {l : Slice T} (step : ∀ (it : core.slice.iter.Iter T) s r, it.slice = l → J s → body (it,s) = ok r → match it.slice.val[it.i]? with
      | none => r = .done (out s)
      | some y => ∃ t, r = .cont (⟨it.slice,it.i+1⟩,t) ∧ J t ∧ R (look s) y (look t))
    {s : σ} {t : γ} (start : J s) (run : loop body (⟨l,0⟩,s) = ok t) : ∃ u, t = out u ∧ J u ∧ Each R (look s) l.val (look u) := by
  refine PartialLoop.returns_any (fun x : core.slice.iter.Iter T × σ => x.1.slice = l ∧ J x.2 ∧ Each R (look s) (l.val.take x.1.i) (look x.2))
    (fun t => ∃ u, t = out u ∧ J u ∧ Each R (look s) l.val (look u)) ?_
    ⟨rfl,start,by simpa using .nil _⟩ run
  rintro ⟨it,u⟩ r ⟨rfl,good,sofar⟩ one
  have := step it u r rfl good one
  cases at_ : it.slice.val[it.i]? with
  | none =>
    rw [at_] at this
    subst this
    exact ⟨u,rfl,good,by rwa [List.take_of_length_le (List.getElem?_eq_none_iff.mp at_)] at sofar⟩
  | some y =>
    rw [at_] at this
    obtain ⟨t,rfl,good,next⟩ := this
    refine ⟨rfl,good,?_⟩
    simpa only [List.take_add_one,at_,Option.toList_some] using sofar.snoc next

/-- A loop over a slice is a fold, if each round is a step of it. -/
theorem folds {σ : Type u} {β : Type v} {T : Type} {body : core.slice.iter.Iter T × σ → Result (ControlFlow (core.slice.iter.Iter T × σ) σ)}
    (J : σ → Prop) (look : σ → β) (f : β → T → β)
    {l : Slice T} (step : ∀ (it : core.slice.iter.Iter T) s r, it.slice = l → J s → body (it,s) = ok r → match it.slice.val[it.i]? with
      | none => r = .done s
      | some y => ∃ t, r = .cont (⟨it.slice,it.i+1⟩,t) ∧ J t ∧ look t = f (look s) y)
    {s t : σ} (start : J s) (run : loop body (⟨l,0⟩,s) = ok t) : J t ∧ look t = l.val.foldl f (look s) := by
  obtain ⟨u,rfl,good,each⟩ := walks J look id (fun a x b => b = f a x) step start run
  exact ⟨good,each.fold⟩

/-- The next element of a slice. -/
theorem next_slice {T : Type} {it it' : core.slice.iter.Iter T} {o} (h : core.slice.iter.IteratorSliceIter.next it = ok (o,it')) :
    it.slice.val[it.i]? = o ∧ (o ≠ none → it' = ⟨it.slice,it.i+1⟩) := by
  have := PartialLoop.next_element _ h
  cases o with
  | none => exact ⟨by simpa using (this.2.1 rfl).1,by simp⟩
  | some y =>
    obtain ⟨a,b⟩ := this.2.2 y rfl
    refine ⟨a,fun _ => ?_⟩
    cases it'; simp_all

/-! ## What the order depends on -/

/-- What the replay knows of a name. -/
inductive Seen where
  | absent
  | undefined
  /-- A library defines it. -/
  | provided
  /-- The file that defined it first, or first strongly. -/
  | defined (file : Nat) (weak : Bool)
  deriving DecidableEq

def seen : load_order.Name → Seen
  | .Absent => .absent
  | .Undefined => .undefined
  | .Provided => .provided
  | .Defined f w => .defined f.val w

def Seen.done : Seen → Bool
  | .provided | .defined .. => true
  | _ => false

structure Sym where
  id : Nat
  definition : Bool
  weak : Bool
  /-- A definition in a COMDAT group. -/
  grouped : Bool

def sym (s : bald_wasm_load_symbols.Symbol) : Sym := ⟨s.id.val,s.definition,s.weak,s.grouped⟩

/-- The inputs of the replay. -/
structure World where
  objects : Nat
  rows : Nat → List Sym
  /-- The object that an archive member became. -/
  member : Nat → Option Nat
  definitions : Nat → List Nat
  /-- The first member that defines a name. -/
  provider : Nat → Option Nat
  /-- How many objects the command names. They come first. -/
  eager : Nat
  /-- How many objects precede each member. -/
  positions : List Nat
  /-- How many objects and members precede each library, and the names that it defines. -/
  libraries : List ((Nat × Nat) × List Nat)
  /-- The names that options refer to after the inputs. -/
  roots : List Nat

def rows (i : bald_wasm_load_order_types.Input) (f : Nat) : List bald_wasm_load_symbols.Symbol :=
  let r := (i.symbols.ranges.val[f]?).getD (0#u32,0#u32)
  i.symbols.symbols.val.slice r.1.val r.2.val

def world (i : bald_wasm_load_order_types.Input) (p : Nat → Option Nat) : World where
  objects := i.active.val.length
  rows f := (rows i f).map sym
  member m := (i.members.val[m]?).join.map (·.val)
  definitions m := ((i.definitions.val[m]?).map fun s => s.val.map (·.val)).getD []
  provider := p
  eager := i.eager.val
  positions := i.positions.val.map (·.val)
  libraries := i.libraries.val.map fun l => ((l.1.1.val,l.1.2.1.val),l.2.val.map (·.val))
  roots := i.roots.val.map (·.val)

structure View where
  state : List Seen
  members : List load_order.Member
  /-- The open parses, innermost last, with the next symbol of each. -/
  stack : List (Nat × Nat)
  progress : List load_order.Parse
  /-- For each name, a file that had a grouped definition of it left when it began to wait for another. -/
  claimed : Nat → Option Nat
  /-- How many of the outermost open parses `claimed` covers. -/
  claims : Nat
  /-- The objects in the order in which their parses began and ended. -/
  parsed : List Nat
  listed : List Nat
  /-- Names defined again while the object that defined them first was open. -/
  first : List (Nat × Nat)
  /-- Members that a reference needs but the link has not loaded. -/
  unselected : List (Nat × Nat)

def pair (p : Std.Usize × Std.Usize) : Nat × Nat := (p.1.val,p.2.val)

def claimant (v : List Std.U32) (id : Nat) : Option Nat :=
  match v[id]? with
  | some c => if c = core.num.U32.MAX then none else some c.val
  | none => none

def view (r : load_order.Replay) : View where
  state := r.state.val.map seen
  members := r.members.val
  stack := r.stack.val.map pair
  progress := r.progress.val
  claimed := claimant r.claimed.val
  claims := r.claims.val
  parsed := r.order.parse.val.map (·.val)
  listed := r.order.list.val.map (·.val)
  first := r.order.first_definitions.val.map pair
  unselected := r.order.unselected.val.map pair

/-- An input without bitcode, whose objects have numbers that fit. -/
structure Native (i : bald_wasm_load_order_types.Input) : Prop where
  members : ∀ m ∈ i.bitcode_members.val, m = none
  small : i.active.val.length < core.num.U32.MAX.val
  symbols : i.bitcode.ranges.val = []
  files : i.bitcode_positions.val = []
  libraries : ∀ l ∈ i.libraries.val, l.1.2.2.val = 0
  /-- Only LTO makes objects. -/
  generated : i.generated.val = []
  live : ∀ o < i.eager.val, i.active.val[o]? = some true
  /-- Nothing asks for a trace. -/
  trace : i.trace = false
  /-- Each name has one signature. -/
  variants : i.variants.val = []
  met : ∀ b, std.collections.hash.set.HashSet.is_empty i.met_names = ok b → b = true
  /-- Files agree about what their COMDAT groups hold. -/
  groups : i.groups = none

/-- `p` is what the input says about providers. -/
def Provides (i : bald_wasm_load_order_types.Input) (p : Nat → Option Nat) : Prop :=
  ∀ id r, (core.ops.function.Fn.dyn Std.Usize (Option Std.Usize)).call i.provider id = ok r → r.map (·.val) = p id.val

structure Good (r : load_order.Replay) : Prop where
  native : Native r.input
  progress : r.progress.val.length = r.input.active.val.length
  stack : ∀ e ∈ r.stack.val, e.1.val < r.input.active.val.length
  claimed : r.claimed.val.length ≤ r.input.names.val
  quiet : ∀ b, std.collections.hash.map.HashMap.is_empty r.variants = ok b → b = true
  whole : r.split = none

/-- A run that did what `v` says, and kept what no step changes. -/
structure Did (r r' : load_order.Replay) (v : View) : Prop where
  view : view r' = v
  good : Good r'
  input : r'.input = r.input
  variants : r'.variants = r.variants
  met : r'.met = r.met
  turn : r'.turn = r.turn

/-! ## Beginning a parse and loading a member -/

/-- An object's parse begins, unless it has before. -/
def View.begun (v : View) (o : Nat) : View :=
  if v.progress[o]? = some .Unplaced then
    {v with progress := v.progress.set o .Open, parsed := v.parsed ++ [o], stack := v.stack ++ [(o,0)]} else v

theorem unplaced {p : load_order.Parse} {b : Bool} (h : load_order.Parse.Insts.CoreCmpPartialEqParse.eq p .Unplaced = ok b) :
    b = true ↔ p = .Unplaced := by
  cases p <;> cases same h <;> simp [Discriminant.read_discriminant,load_order.Parse.read_discriminant]

theorem begin_exact {m : Bool} {r r' : load_order.Replay} {o : Std.Usize} {b : Bool} (run : load_order.Replay.begin m r o = ok (b,r'))
    (good : Good r) (live : m = true ∨ r.input.active.val[o.val]? = some true) : Did r r' ((view r).begun o.val) := by
  have core : ∀ {x : Result (Bool × load_order.Replay)}, x = ok (b,r') → x = (do
      let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice load_order.Parse) r.progress o
      let b ← load_order.Parse.Insts.CoreCmpPartialEqParse.eq p load_order.Parse.Unplaced
      if b then do
        let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice load_order.Parse) r.progress o
        let (v, split) ←
          match r.split with
          | none => let v1 := index_mut_back load_order.Parse.Open
                    ok (v1, none)
          | some s => do
            let split ← load_order.Split.claim s o
            let v1 := index_mut_back load_order.Parse.Open
            ok (v1, some split)
        let v1 := r.order.parse
        let v2 ← alloc.vec.Vec.push v1 o
        let i ← bald_wasm_load_symbols.Symbols.file_count r.input.bitcode
        let v3 ← if i != 0#usize then alloc.vec.Vec.push r.order.file_parse o else ok r.order.file_parse
        let v4 ←
          if r.input.trace then alloc.vec.Vec.push r.order.trace (bald_wasm_load_order_types.Trace.File o)
          else ok r.order.trace
        let v5 ← alloc.vec.Vec.push r.stack (o, 0#usize)
        ok (true, { r with stack := v5, progress := v, split := split, order := { r.order with trace := v4, parse := v2, file_parse := v3 } })
      else ok (true, r)) → Did r r' ((view r).begun o.val) := by
    intro x run is
    rw [is] at run
    obtain ⟨p,at_,run⟩ := bind_ok.mp run
    obtain ⟨fresh,test,run⟩ := bind_ok.mp run
    have at_ := index_vec at_
    have test := unplaced test
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    · -- Substituting here would reorder the hypotheses called `run`.
      rw [test.mp yes] at at_
      obtain ⟨⟨_,put⟩,set_,run⟩ := bind_ok.mp run
      obtain ⟨⟨progress,split⟩,which,run⟩ := bind_ok.mp run
      rw [good.whole] at which
      obtain ⟨parsed,push1,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨stack,push2,run⟩ := bind_ok.mp run
      have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨_,rfl⟩ := this
      have := same which; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      refine ⟨?_,⟨good.native,?_,?_,good.claimed,good.quiet,rfl⟩,rfl,rfl,rfl,rfl⟩
      · rw [View.begun,ite_eq_left_of_eq_true _ _ (by simp [view,at_])]
        simp [view,(index_mut_vec set_).2,push_vec push1,push_vec push2,pair]
      · simpa [(index_mut_vec set_).2] using good.progress
      · intro e m
        simp only [push_vec push2,List.mem_append,List.mem_singleton] at m
        rcases m with m | rfl
        · exact good.stack e m
        · exact good.progress ▸ (List.getElem?_eq_some_iff.mp at_).1
    · cases same run
      refine ⟨?_,good,rfl,rfl,rfl,rfl⟩
      rw [View.begun,ite_eq_right_of_eq_false]
      simp only [view,at_,Option.some.injEq,eq_iff_iff,iff_false]
      exact fun h => no (test.mpr h)
  unfold load_order.Replay.begin at run
  rcases tested run with ⟨_,run⟩ | ⟨no,run⟩
  · exact core run rfl
  · obtain ⟨on,act,run⟩ := bind_ok.mp run
    have : on = true := by
      have := index_slice act
      rcases live with live | live
      · exact absurd live no
      · simp_all
    subst this
    simp only [ite_true] at run
    exact core run rfl

def provide (state : List Seen) (id : Nat) : List Seen :=
  match state[id]? with
  | some (.defined ..) => state
  | _ => state.set id .provided

/-- A member is loaded, unless it was before: its object's parse begins at once. -/
def View.extracted (w : World) (v : View) (m id : Nat) : View :=
  if v.members[m]? = some .Extracted then v else
    let v := {v with members := v.members.set m .Extracted}
    match w.member m with
    | some o => v.begun o
    | none => {v with unselected := v.unselected ++ [(m,id)], state := (w.definitions m).foldl provide v.state}

theorem extract_member {m m' : load_order.Member} {b : Bool} (h : load_order.Member.extract m = ok (b,m')) :
    m' = .Extracted ∧ (b = true ↔ m ≠ .Extracted) := by
  cases m <;> · simp [load_order.Member.extract,core.mem.replace,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
                  load_order.Member.Insts.CoreCmpPartialEqMember.eq,
                  Discriminant.read_discriminant,load_order.Member.read_discriminant] at h
                simp [← h.1,← h.2]

theorem provide_exact {n n' : load_order.Name} (h : load_order.Name.provide n = ok n') :
    seen n' = match seen n with | .defined f w => .defined f w | _ => .provided := by
  cases n <;> · simp [load_order.Name.provide] at h; subst h; rfl

theorem provided {l : List load_order.Name} {id : Nat} {n n' : load_order.Name} (at_ : l[id]? = some n)
    (h : load_order.Name.provide n = ok n') : (l.set id n').map seen = provide (l.map seen) id := by
  simp only [List.map_set,provide_exact h,provide,List.getElem?_map,at_,Option.map_some]
  cases h : seen n with
  | defined f w =>
    simp only
    rw [← h,← List.map_set]
    congr 1
    exact set_same at_
  | _ => rfl

theorem supplied {s : Slice Std.Usize} {v v' : alloc.vec.Vec load_order.Name}
    (run : load_order.Replay.extract_loop ⟨s,0⟩ v = ok v') :
    v'.val.map seen = (s.val.map (·.val)).foldl provide (v.val.map seen) := by
  rw [List.foldl_map]
  refine (folds (fun _ => True) (fun v : alloc.vec.Vec load_order.Name => v.val.map seen) (fun s (i : Std.Usize) => provide s i.val) ?_ trivial run).2
  intro it v r _ _ one
  simp only [load_order.Replay.extract_loop.body] at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨at_,moved⟩ := next_slice next
  rw [at_]
  cases o with
  | none => exact (same one).symm
  | some id =>
    obtain ⟨⟨n,put⟩,set_,one⟩ := bind_ok.mp one
    obtain ⟨n',gives,one⟩ := bind_ok.mp one
    refine ⟨put n',by rw [← moved (by simp)]; exact (same one).symm,trivial,?_⟩
    simp only [(index_mut_vec set_).2,provided (index_mut_vec set_).1 gives]

/-- Only native objects: loading a member never begins a bitcode file. -/
theorem extract_exact {r r' : load_order.Replay} {m id : Std.Usize} {b : Bool} {p} (run : load_order.Replay.extract r m id = ok (b,r'))
    (good : Good r) : Did r r' ((view r).extracted (world r.input p) m.val id.val) := by
  unfold load_order.Replay.extract at run
  obtain ⟨⟨old,put⟩,set_,run⟩ := bind_ok.mp run
  obtain ⟨⟨now,new⟩,step_,run⟩ := bind_ok.mp run
  have at_ := (index_mut_vec set_).1
  have put_ := (index_mut_vec set_).2
  obtain ⟨rfl,fresh⟩ := extract_member step_
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · have unlike := fresh.mp yes
    have was : ¬(view r).members[m.val]? = some .Extracted := by simpa [view,at_] using unlike
    obtain ⟨last,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨members,stops,pauses⟩,kept,run⟩ := bind_ok.mp run
    obtain ⟨loads,_,run⟩ := bind_ok.mp run
    obtain ⟨object,which,run⟩ := bind_ok.mp run
    have which := index_slice which
    have members_ : members = put .Extracted := by
      cases last with
      | none => have := same kept; simp only [Prod.mk.injEq] at this; exact this.1.symm
      | some e =>
        obtain ⟨file,next⟩ := e
        -- The two overflow modes differ in how many of these steps can fail.
        rcases tested kept with ⟨_,kept⟩ | ⟨_,kept⟩
        · (iterate 5 obtain ⟨_,_,kept⟩ := bind_ok.mp kept); have := same kept; simp only [Prod.mk.injEq] at this; exact this.1.symm
        · first
          | (iterate 7 obtain ⟨_,_,kept⟩ := bind_ok.mp kept); have := same kept; simp only [Prod.mk.injEq] at this; exact this.1.symm
          | (iterate 8 obtain ⟨_,_,kept⟩ := bind_ok.mp kept); have := same kept; simp only [Prod.mk.injEq] at this; exact this.1.symm
    subst members_
    have eq : (world r.input p).member m.val = object.map (·.val) := by simp [world,which]
    cases object with
    | none =>
      obtain ⟨other,where_,run⟩ := bind_ok.mp run
      have := good.native.members _ (List.mem_of_getElem? (index_slice where_))
      subst this
      obtain ⟨missing,push_,run⟩ := bind_ok.mp run
      obtain ⟨ids,defs,run⟩ := bind_ok.mp run
      obtain ⟨it,begin_,run⟩ := bind_ok.mp run
      cases same begin_
      obtain ⟨state,all,run⟩ := bind_ok.mp run
      have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨_,rfl⟩ := this
      refine ⟨?_,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
      rw [View.extracted,ite_eq_right_of_eq_false _ _ (by simpa using was)]
      simp only [eq,Option.map_none]
      simp [view,put_,push_vec push_,pair,supplied all,world,index_slice defs]
    | some o =>
      obtain ⟨⟨_,s⟩,start,run⟩ := bind_ok.mp run
      have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨_,rfl⟩ := this
      have did := begin_exact start ⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩ (.inl rfl)
      refine ⟨?_,did.good,did.input,did.variants,did.met,did.turn⟩
      rw [did.view,View.extracted,ite_eq_right_of_eq_false _ _ (by simpa using was)]
      simp only [eq,Option.map_some]
      simp [view,put_]
  · have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨_,rfl⟩ := this
    have was : old = .Extracted := by by_contra h; exact no (fresh.mpr h)
    subst was
    refine ⟨?_,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
    rw [View.extracted,ite_eq_left_of_eq_true _ _ (by simp [view,at_])]
    simp [view,put_,set_same at_]

/-- A strong reference to a name. -/
def View.referred (w : World) (v : View) (id : Nat) : View :=
  if (v.state[id]?).any Seen.done then v else
    let v := {v with state := v.state.set id .undefined}
    match w.provider id with
    | none => v
    | some m => match v.members[m]? with
      | some .Lazy => v.extracted w m id
      | some .Extracted | none => v
      | _ => {v with members := v.members.set m .Pending}

theorem provider_exact {r : load_order.Replay} {id : Std.Usize} {o} (run : load_order.Replay.provider r id = ok o) (whole : r.split = none) :
    (core.ops.function.Fn.dyn Std.Usize (Option Std.Usize)).call r.input.provider id = ok o := by
  unfold load_order.Replay.provider at run
  rw [whole] at run
  exact run

theorem reference_exact {r r' : load_order.Replay} {id : Std.Usize} {b : Bool} {p} (run : load_order.Replay.reference r id = ok (b,r'))
    (good : Good r) (provides : Provides r.input p) : Did r r' ((view r).referred (world r.input p) id.val) := by
  unfold load_order.Replay.reference at run
  obtain ⟨n,at_,run⟩ := bind_ok.mp run
  obtain ⟨done_,test,run⟩ := bind_ok.mp run
  have at_ := index_vec at_
  have test : done_ = (seen n).done := by cases n <;> exact (same test).symm
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · cases same run
    refine ⟨?_,good,rfl,rfl,rfl,rfl⟩
    rw [View.referred,ite_eq_left_of_eq_true _ _ (by simp [view,at_,← test,yes])]
  · obtain ⟨⟨_,put⟩,set_,run⟩ := bind_ok.mp run
    obtain ⟨o,call,run⟩ := bind_ok.mp run
    have call := provider_exact (r := {r with state := _}) call good.whole
    have who : p id.val = o.map (·.val) := (provides id o call).symm
    rw [View.referred,ite_eq_right_of_eq_false _ _ (by simp [view,at_,← test,no])]
    have put_ := (index_mut_vec set_).2
    cases o with
    | none =>
      cases same run
      refine ⟨?_,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
      simp [view,world,who,put_,seen]
    | some m =>
      obtain ⟨⟨old,put'⟩,set',run⟩ := bind_ok.mp run
      obtain ⟨⟨now,new⟩,step_,run⟩ := bind_ok.mp run
      have old_ := (index_mut_vec set').1
      have put'_ := (index_mut_vec set').2
      cases old <;> (have := same step_; simp only [Prod.mk.injEq] at this; obtain ⟨rfl,rfl⟩ := this)
      case Lazy =>
        obtain ⟨⟨_,s⟩,load,run⟩ := bind_ok.mp run
        have := same run; simp only [Prod.mk.injEq] at this
        obtain ⟨_,rfl⟩ := this
        have did := extract_exact (p := p) load ⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩
        refine ⟨?_,did.good,did.input,did.variants,did.met,did.turn⟩
        rw [did.view]
        simp [view,world,who,put_,put'_,old_,seen,set_same old_]
      all_goals
        cases same run
        refine ⟨?_,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
        simp [view,world,who,put_,put'_,old_,seen,set_same old_]

/-! ## One symbol -/

theorem get_rows {i : bald_wasm_load_order_types.Input} {f : Std.Usize} {s}
    (h : bald_wasm_load_symbols.Symbols.get i.symbols f = ok s) : s.val = rows i f.val := by
  unfold bald_wasm_load_symbols.Symbols.get at h
  obtain ⟨o,at_,h⟩ := bind_ok.mp h
  obtain ⟨o1,copy,h⟩ := bind_ok.mp h
  cases same copy
  have at_ : i.symbols.ranges.val[f.val]? = o := by
    simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,alloc.vec.Vec.deref] using at_
  obtain ⟨⟨from_,until_⟩,both,h⟩ := bind_ok.mp h
  have both : o.getD (0#u32,0#u32) = (from_,until_) := by
    have := same both
    cases o <;> simpa [core.option.Option.unwrap_or] using this
  obtain ⟨a,first,h⟩ := bind_ok.mp h
  obtain ⟨z,last,h⟩ := bind_ok.mp h
  cases same first
  cases same last
  simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · cases same h
    simp [rows,at_,both]
    rfl
  · simp at h

/-- The rank of a name says nothing about the order of the files. -/
theorem note_exact {r r' : load_order.Replay} {id : Std.Usize} {b : Bool} (run : load_order.Replay.note_symbol r id = ok (b,r'))
    (good : Good r) : Did r r' (view r) := by
  unfold load_order.Replay.note_symbol at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · obtain ⟨⟨_,put⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    cases same run
    exact ⟨rfl,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
  · have := same run; simp only [Prod.mk.injEq] at this
    obtain ⟨_,rfl⟩ := this
    exact ⟨rfl,good,rfl,rfl,rfl,rfl⟩

/-- A file has these symbols left when it begins to wait for another. -/
def claim (file : Nat) (c : Nat → Option Nat) (s : Sym) : Nat → Option Nat :=
  if s.grouped = true ∧ c s.id = none then fun id => if id = s.id then some file else c id else c

def View.scanned (w : World) (v : View) : View :=
  let waiting := v.stack.length - 1
  {v with
    claimed := ((v.stack.take waiting).drop (min v.claims waiting)).foldl (fun c e => ((w.rows e.1).drop e.2).foldl (claim e.1) c) v.claimed
    claims := max v.claims waiting}

/-- The innermost parse ends. -/
def View.ended (v : View) (file : Nat) : View :=
  {v with
    stack := v.stack.dropLast, claims := min v.claims (v.stack.length - 1)
    listed := v.listed ++ [file], progress := v.progress.set file .Listed}

/-- A file defines a name that no file defines yet. If it has to drop its copy, it refers to the name instead. -/
def View.defined (w : World) (v : View) (file : Nat) (s : Sym) : View :=
  if s.grouped = true ∧ 1 < v.stack.length then
    let v := v.scanned w
    if (v.claimed s.id).any (· ≠ file) then (if s.weak then v else v.referred w s.id)
    else {v with state := v.state.set s.id (.defined file s.weak)}
  else {v with state := v.state.set s.id (.defined file s.weak)}

/-- A file defines a name that `old` defined before. -/
def View.redefined (v : View) (file : Nat) (s : Sym) (old : Nat) (weak : Bool) : View :=
  {v with
    first := if v.progress[old]? = some .Open then v.first ++ [(s.id,old)] else v.first
    state := if weak = true ∧ s.weak = false then v.state.set s.id (.defined file false) else v.state}

/-- The innermost parse goes on by one symbol, or ends. -/
def View.next (w : World) (v : View) (file next : Nat) : View :=
  match (w.rows file)[next]? with
  | none => v.ended file
  | some s =>
    let v := {v with stack := v.stack.dropLast ++ [(file,next+1)]}
    if s.definition then
      match v.state[s.id]? with
      | some (Seen.defined old weak) => v.redefined file s old weak
      | some Seen.provided => if s.weak then v else v.defined w file s
      | _ => v.defined w file s
    else if s.weak then v else v.referred w s.id

theorem popped {α : Type} {v w : alloc.vec.Vec α} {o} (h : alloc.vec.Vec.pop v = ok (o,w)) : w.val = v.val.dropLast := by
  unfold alloc.vec.Vec.pop at h
  have := same h; simp only [Prod.mk.injEq] at this
  simp [← this.2]

theorem claimant_set {v : List Std.U32} {i : Nat} {x c : Std.U32} (at_ : v[i]? = some c) :
    claimant (v.set i x) = fun id => if id = i then (if x = core.num.U32.MAX then none else some x.val) else claimant v id := by
  funext id
  have := (List.getElem?_eq_some_iff.mp at_).1
  unfold claimant
  by_cases e : id = i
  · subst e; simp [List.getElem?_set,this]
  · simp [List.getElem?_set,Ne.symm e,e]

theorem narrow {x : Std.Usize} (small : x.val < core.num.U32.MAX.val) : (UScalar.cast .U32 x : Std.U32).val = x.val := by
  have top : core.num.U32.MAX.val = 2^32-1 := rfl
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (show x.val < 2^32 by omega)

theorem scan_file {s : Slice bald_wasm_load_symbols.Symbol} {v v' : alloc.vec.Vec Std.U32} {outer : Std.Usize}
    (run : load_order.Replay.claimed_outside_loop0_loop0 ⟨s,0⟩ v outer = ok v') (small : outer.val < core.num.U32.MAX.val) :
    v'.val.length = v.val.length ∧ claimant v'.val = (s.val.map sym).foldl (claim outer.val) (claimant v.val) := by
  rw [List.foldl_map]
  refine folds (fun u : alloc.vec.Vec Std.U32 => u.val.length = v.val.length) (fun u : alloc.vec.Vec Std.U32 => claimant u.val)
    (fun c x => claim outer.val c (sym x)) ?_ rfl run
  intro it u r _ good one
  simp only [load_order.Replay.claimed_outside_loop0_loop0.body] at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨at_,moved⟩ := next_slice next
  rw [at_]
  cases o with
  | none => exact (same one).symm
  | some x =>
    obtain ⟨id,cast_,one⟩ := bind_ok.mp one
    cases same cast_
    have id_ : (UScalar.cast .Usize x.id : Std.Usize).val = x.id.val := by simp
    rw [← moved (by simp)]
    rcases tested one with ⟨grouped,one⟩ | ⟨free,one⟩
    · obtain ⟨old,got,one⟩ := bind_ok.mp one
      have got := index_vec got
      rw [id_] at got
      have old_ : claimant u.val x.id.val = if old = core.num.U32.MAX then none else some old.val := by simp [claimant,got]
      rcases tested one with ⟨none_,one⟩ | ⟨some_,one⟩
      · obtain ⟨⟨_,put⟩,set_,one⟩ := bind_ok.mp one
        obtain ⟨file,cast_,one⟩ := bind_ok.mp one
        cases same cast_
        refine ⟨_,(same one).symm,by simpa [(index_mut_vec set_).2] using good,?_⟩
        have fits := narrow small
        have : (UScalar.cast .U32 outer : Std.U32) ≠ core.num.U32.MAX := fun e => by rw [← fits,e] at small; omega
        rw [(index_mut_vec set_).2,id_]
        refine (claimant_set got).trans ?_
        refine Eq.trans ?_ (ite_eq_left (by simp [sym,grouped,old_,none_])).symm
        funext id
        rw [ite_eq_right this,fits]
        rfl
      · refine ⟨_,(same one).symm,good,?_⟩
        rw [claim,ite_eq_right (by simp [sym,old_,some_])]
    · refine ⟨_,(same one).symm,good,?_⟩
      rw [claim,ite_eq_right (by simp [sym,free])]

#print axioms scan_file

theorem end_exact {r r' : load_order.Replay} {f n : Std.Usize} {b : Bool} (run : load_order.Replay.end r f n = ok (b,r'))
    (good : Good r) (small : f.val < n.val) : Did r r' ((view r).ended f.val) ∧ b = true := by
  unfold load_order.Replay.end at run
  obtain ⟨o,trace,run⟩ := bind_ok.mp run
  obtain ⟨⟨p,ends,stops,list⟩,kind,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,stack⟩,pop,run⟩ := bind_ok.mp run
  obtain ⟨claims,least,run⟩ := bind_ok.mp run
  have := same run; simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  refine ⟨?_,rfl⟩
  have kept : o.parse = r.order.parse ∧ o.list = r.order.list ∧ o.first_definitions = r.order.first_definitions ∧
      o.unselected = r.order.unselected := by
    rcases tested trace with ⟨_,trace⟩ | ⟨_,trace⟩
    · obtain ⟨_,_,trace⟩ := bind_ok.mp trace
      cases same trace; exact ⟨rfl,rfl,rfl,rfl⟩
    · cases same trace; exact ⟨rfl,rfl,rfl,rfl⟩
  rcases tested kind with ⟨_,kind⟩ | ⟨no,_⟩
  · obtain ⟨⟨_,_⟩,_,kind⟩ := bind_ok.mp kind
    obtain ⟨list',push_,kind⟩ := bind_ok.mp kind
    obtain ⟨⟨_,put⟩,set_,kind⟩ := bind_ok.mp kind
    have := same kind; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl,rfl,rfl⟩ := this
    have pop_ : stack.val = r.stack.val.dropLast := popped pop
    cases same least
    refine ⟨?_,⟨good.native,?_,fun e m => good.stack e ?_,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
    · simp [view,View.ended,kept,push_vec push_,(index_mut_vec set_).2,pop_]
    · simpa [(index_mut_vec set_).2] using good.progress
    · exact List.mem_of_mem_dropLast (pop_ ▸ m)
  · exact absurd (by simpa using small) no

theorem under {x y : Std.Usize} (h : x.val < y.val) : Usize.checked_sub x y = none := by
  have := Usize.checked_sub_bv_spec x y
  split at this
  · omega
  · assumption

theorem scan_exact {r : load_order.Replay} {s : Slice (Std.Usize × Std.Usize)} {v v' : alloc.vec.Vec Std.U32} {p}
    (run : load_order.Replay.claimed_outside_loop0 r ⟨s,0⟩ v = ok v') (good : Good r)
    (open_ : ∀ e ∈ s.val, e.1.val < r.input.active.val.length) :
    v'.val.length = v.val.length ∧ claimant v'.val =
      (s.val.map pair).foldl (fun c e => (((world r.input p).rows e.1).drop e.2).foldl (claim e.1) c) (claimant v.val) := by
  rw [List.foldl_map]
  refine folds (fun u : alloc.vec.Vec Std.U32 => u.val.length = v.val.length) (fun u : alloc.vec.Vec Std.U32 => claimant u.val)
    (fun c e => (((world r.input p).rows (pair e).1).drop (pair e).2).foldl (claim (pair e).1) c) ?_ rfl run
  intro it u q whole good' one
  simp only [load_order.Replay.claimed_outside_loop0.body] at one
  obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
  obtain ⟨at_,moved⟩ := next_slice next
  rw [at_]
  cases o with
  | none => exact (same one).symm
  | some e =>
    obtain ⟨outer,after⟩ := e
    have near := open_ _ (List.mem_of_getElem? (whole ▸ at_))
    obtain ⟨o1,sub_,one⟩ := bind_ok.mp one
    rw [under (by simpa using near)] at sub_
    cases same sub_
    obtain ⟨rows_,got,one⟩ := bind_ok.mp one
    have got := get_rows got
    obtain ⟨rest,cut,one⟩ := bind_ok.mp one
    obtain ⟨it2,begin_,one⟩ := bind_ok.mp one
    cases same begin_
    obtain ⟨w,inner,one⟩ := bind_ok.mp one
    have rest_ : rest.val = (rows r.input outer.val).drop after.val := by
      simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice,
        core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut
      split at cut
      · cases same cut; simp [got]
      · simp at cut
    have := scan_file inner (near.trans good.native.small)
    refine ⟨w,by rw [← moved (by simp)]; exact (same one).symm,this.1.trans good',?_⟩
    rw [this.2,rest_,List.map_drop]
    rfl

theorem claimed_exact {r r' : load_order.Replay} {id file : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.claimed_outside r id file = ok (b,r')) (good : Good r) (several : 1 < r.stack.val.length)
    (near : file.val < r.input.active.val.length) :
    Did r r' ((view r).scanned (world r.input p)) ∧ b = ((view r').claimed id.val).any (· ≠ file.val) := by
  unfold load_order.Replay.claimed_outside at run
  obtain ⟨v,wide,run⟩ := bind_ok.mp run
  obtain ⟨waiting,less,run⟩ := bind_ok.mp run
  have less := below (by first | exact .inl less | exact .inr less) (by simp; omega)
  obtain ⟨from_,least,run⟩ := bind_ok.mp run
  cases same least
  obtain ⟨s,cut,run⟩ := bind_ok.mp run
  obtain ⟨it,begin_,run⟩ := bind_ok.mp run
  cases same begin_
  obtain ⟨w,scan,run⟩ := bind_ok.mp run
  obtain ⟨most,most_,run⟩ := bind_ok.mp run
  cases same most_
  obtain ⟨c,at_,run⟩ := bind_ok.mp run
  have wide : v.val = r.claimed.val.resize r.input.names.val core.num.U32.MAX := by
    unfold alloc.vec.Vec.resize at wide
    split at wide
    · cases same wide; exact alloc.vec.Vec.from_val ..
    · obtain ⟨x,copy,wide⟩ := bind_ok.mp wide
      cases same copy
      cases same wide; exact alloc.vec.Vec.from_val ..
  have same_ : claimant v.val = claimant r.claimed.val := by
    funext i
    have := good.claimed
    simp only [wide,List.resize,claimant,ge_iff_le,Nat.zero_le,ite_true]
    rw [List.take_of_length_le this]
    by_cases lt : i < r.claimed.val.length
    · rw [List.getElem?_append_left lt]
    · rw [List.getElem?_append_right (by omega),List.getElem?_replicate,List.getElem?_eq_none (by omega)]
      split
      · rename_i eq
        split at eq
        · cases eq; exact ite_eq_left rfl
        · cases eq
      · rfl
  have s_ : s.val = (r.stack.val.take waiting.val).drop (min r.claims.val waiting.val) := by
    simp only [alloc.vec.Vec.index,core.slice.index.SliceIndexRangeUsizeSlice,core.slice.index.SliceIndexRangeUsizeSlice.index] at cut
    split at cut
    · cases same cut
      simp [List.slice,List.drop_take]
      rfl
    · simp at cut
  obtain ⟨long,scan⟩ := scan_exact (p := p) scan good fun e m => good.stack e
    (List.mem_of_mem_take (List.mem_of_mem_drop (s_ ▸ m)))
  have at_ := index_vec at_
  have fits := narrow (near.trans good.native.small)
  have did : ∀ {t : load_order.Replay}, t = {r with claimed := w, claims := core.cmp.impls.OrdUsize.max r.claims waiting} →
      Did r t ((view r).scanned (world r.input p)) := by
    rintro t rfl
    refine ⟨?_,⟨good.native,good.progress,good.stack,?_,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
    · simp only [view,View.scanned,scan,same_,s_,List.map_drop,List.map_take,List.length_map,less]
      simp [less]
    · simp [long,wide,List.resize_length]
  rcases tested run with ⟨some_,run⟩ | ⟨none_,run⟩
  · obtain ⟨n,cast_,run⟩ := bind_ok.mp run
    cases same cast_
    have := same run; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    refine ⟨did rfl,?_⟩
    have some_ : c ≠ core.num.U32.MAX := bne_iff_ne.mp some_
    simp only [view,claimant,at_,ite_eq_right some_,Option.any_some]
    rw [Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_iff,ne_eq,ne_eq,← fits]
    exact not_congr UScalar.val_eq_imp_iff
  · have := same run; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    refine ⟨did rfl,?_⟩
    have none_ : c = core.num.U32.MAX := by by_contra h; exact none_ (bne_iff_ne.mpr h)
    simp only [view,claimant,at_,ite_eq_left none_,Option.any_none]

/-- What a run did, if another came before it. -/
theorem Did.then {r s t : load_order.Replay} {v w} (one : Did r s v) (two : Did s t w) : Did r t w :=
  ⟨two.view,two.good,two.input.trans one.input,two.variants.trans one.variants,two.met.trans one.met,two.turn.trans one.turn⟩

theorem first_exact {r r' : load_order.Replay} {id file : Std.Usize} {weak grouped b : Bool} {p} {s : Sym}
    (run : load_order.Replay.define_first r id file weak grouped = ok (b,r')) (good : Good r) (provides : Provides r.input p)
    (near : file.val < r.input.active.val.length) (is : s.id = id.val ∧ s.weak = weak ∧ s.grouped = grouped) :
    Did r r' ((view r).defined (world r.input p) file.val s) := by
  obtain ⟨id_,rfl,rfl⟩ := is
  have fits := narrow (near.trans good.native.small)
  have set_ : ∀ {q q' : load_order.Replay} {c : Bool}, Good q → (do
      let i ← lift (UScalar.cast .U32 file)
      let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice load_order.Name) q.state id
      let v := index_mut_back (load_order.Name.Defined i s.weak)
      ok (true, { q with state := v })) = ok (c,q') →
      Did q q' {view q with state := (view q).state.set s.id (.defined file.val s.weak)} := by
    intro q q' c good run
    obtain ⟨n,cast_,run⟩ := bind_ok.mp run
    cases same cast_
    obtain ⟨⟨_,put⟩,at_,run⟩ := bind_ok.mp run
    cases same run
    refine ⟨?_,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
    simp only [view,(index_mut_vec at_).2,List.map_set,seen,fits,id_]
  unfold load_order.Replay.define_first at run
  unfold View.defined
  rcases tested run with ⟨grouped,run⟩ | ⟨free,run⟩
  · rcases tested run with ⟨_,run⟩ | ⟨split,_⟩
    swap
    · exact absurd (by rw [good.whole]; rfl) split
    rcases tested run with ⟨several,run⟩ | ⟨one,run⟩
    · have several : 1 < r.stack.val.length := by simpa using several
      rw [ite_eq_left (by simpa [view,grouped] using several)]
      obtain ⟨⟨outside,q⟩,look,run⟩ := bind_ok.mp run
      obtain ⟨did,which⟩ := claimed_exact (p := p) look good several near
      dsimp only
      rw [← did.view,id_,← which]
      rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
      · simp only [yes,ite_true]
        rcases tested run with ⟨light,run⟩ | ⟨strong,run⟩
        · have := same run; simp only [Prod.mk.injEq] at this
          obtain ⟨_,rfl⟩ := this
          simpa only [light,ite_true,did.view] using did
        · obtain ⟨⟨_,t⟩,refer,run⟩ := bind_ok.mp run
          have := same run; simp only [Prod.mk.injEq] at this
          obtain ⟨_,rfl⟩ := this
          have two := reference_exact refer did.good (did.input ▸ provides)
          rw [did.input] at two
          simpa only [strong,Bool.false_eq_true,ite_false] using did.then two
      · simp only [no,Bool.false_eq_true,ite_false]
        exact id_ ▸ did.then (set_ did.good run)
    · rw [ite_eq_right (by simp [view]; intro _; simpa using one)]
      exact set_ good run
  · rw [ite_eq_right (by simp [free])]
    exact set_ good run

theorem open_exact {p : List load_order.Parse} {i : Nat} {b : Bool}
    (h : core.option.PartialEqOption.eq (core.cmp.PartialEqShared load_order.Parse.Insts.CoreCmpPartialEqParse) p[i]?
      (some load_order.Parse.Open) = ok b) : b = true ↔ p[i]? = some .Open := by
  cases e : p[i]? with
  | none => rw [e] at h; cases same h; simp
  | some x =>
    rw [e] at h
    cases x <;> cases same h <;> simp [Discriminant.read_discriminant,load_order.Parse.read_discriminant]

theorem again_exact {r r' : load_order.Replay} {n id file : Std.Usize} {weak old_weak b : Bool} {old : Std.U32} {s : Sym}
    (run : load_order.Replay.define_again r n id file weak old old_weak = ok (b,r')) (good : Good r)
    (near : file.val < r.input.active.val.length) (is : s.id = id.val ∧ s.weak = weak) :
    Did r r' ((view r).redefined file.val s old.val old_weak) := by
  obtain ⟨id_,rfl⟩ := is
  have fits := narrow (near.trans good.native.small)
  unfold load_order.Replay.define_again at run
  obtain ⟨old',cast_,run⟩ := bind_ok.mp run
  cases same cast_
  have wide : (UScalar.cast .Usize old : Std.Usize).val = old.val := by simp
  obtain ⟨o,got,run⟩ := bind_ok.mp run
  obtain ⟨live,test,run⟩ := bind_ok.mp run
  have got : r.progress.val[old.val]? = o := by
    simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,alloc.vec.Vec.deref] using got
  rw [← got] at test
  have test := open_exact test
  obtain ⟨o1,first_,run⟩ := bind_ok.mp run
  have first_ : o1.parse = r.order.parse ∧ o1.list = r.order.list ∧ o1.unselected = r.order.unselected ∧
      o1.first_definitions.val = if live then r.order.first_definitions.val ++ [(id,UScalar.cast .Usize old)] else r.order.first_definitions.val := by
    rcases tested first_ with ⟨yes,first_⟩ | ⟨no,first_⟩
    · obtain ⟨_,push_,first_⟩ := bind_ok.mp first_
      cases same first_; exact ⟨rfl,rfl,rfl,by simp [yes,push_vec push_]⟩
    · cases same first_; exact ⟨rfl,rfl,rfl,by simp [no]⟩
  obtain ⟨⟨c,o2⟩,rows_,run⟩ := bind_ok.mp run
  have kept : o2.parse = o1.parse ∧ o2.list = o1.list ∧ o2.unselected = o1.unselected ∧ o2.first_definitions = o1.first_definitions := by
    have once : ∀ {c o2}, (do
        let i ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) r.contested id
        if i = 0#u32 then do
          let v1 ← alloc.vec.Vec.push o1.contested (id, UScalar.cast .Usize old)
          let i1 := alloc.vec.Vec.len v1
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U32) r.contested id
          let i2 ← lift (UScalar.cast .U32 i1)
          let v2 := index_mut_back i2
          ok (v2, { o1 with contested := v1 })
        else ok (r.contested, o1)) = ok (c,o2) →
        o2.parse = o1.parse ∧ o2.list = o1.list ∧ o2.unselected = o1.unselected ∧ o2.first_definitions = o1.first_definitions := by
      intro c o2 run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨_,_,run⟩ := bind_ok.mp run
        obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
        obtain ⟨_,_,run⟩ := bind_ok.mp run
        cases same run; exact ⟨rfl,rfl,rfl,rfl⟩
      · cases same run; exact ⟨rfl,rfl,rfl,rfl⟩
    rcases tested rows_ with ⟨_,rows_⟩ | ⟨_,rows_⟩
    · exact once rows_
    · obtain ⟨_,_,rows_⟩ := bind_ok.mp rows_
      obtain ⟨_,_,rows_⟩ := bind_ok.mp rows_
      rcases tested rows_ with ⟨_,rows_⟩ | ⟨_,rows_⟩
      · exact once rows_
      · cases same rows_; exact ⟨rfl,rfl,rfl,rfl⟩
  have noted : o2.first_definitions.val.map pair =
      if r.progress.val[old.val]? = some .Open then r.order.first_definitions.val.map pair ++ [(s.id,old.val)]
      else r.order.first_definitions.val.map pair := by
    rw [kept.2.2.2,first_.2.2.2]
    by_cases yes : live = true
    · rw [ite_eq_left yes,ite_eq_left (test.mp yes)]; simp [pair,id_]
    · rw [ite_eq_right yes,ite_eq_right (fun h => yes (test.mpr h))]
  have plain : ∀ {q : load_order.Replay} {o3 : bald_wasm_load_order_types.Order} {c' : alloc.vec.Vec Std.U32} {st : alloc.vec.Vec load_order.Name},
      o3.parse = o2.parse → o3.list = o2.list → o3.unselected = o2.unselected → o3.first_definitions = o2.first_definitions →
      q = {r with state := st, contested := c', order := o3} →
      st.val.map seen = (if old_weak = true ∧ s.weak = false then (r.state.val.map seen).set s.id (.defined file.val false) else r.state.val.map seen) →
      Did r q ((view r).redefined file.val s old.val old_weak) := by
    rintro q o3 c' st e1 e2 e3 e4 rfl st_
    refine ⟨?_,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
    simp only [view,View.redefined,e1,e2,e3,e4,kept.1,kept.2.1,kept.2.2.1,first_.1,first_.2.1,first_.2.2.1,noted,st_]
    congr
  rcases tested run with ⟨light,run⟩ | ⟨firm,run⟩
  · rcases tested run with ⟨also,run⟩ | ⟨strong,run⟩
    · have := same run; simp only [Prod.mk.injEq] at this
      exact plain (st := r.state) rfl rfl rfl rfl this.2.symm (by simp [also])
    · obtain ⟨_,cast_,run⟩ := bind_ok.mp run
      cases same cast_
      obtain ⟨⟨_,put⟩,set_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨entry,_,run⟩ := bind_ok.mp run
      have state_ : (put (.Defined (UScalar.cast .U32 file) false)).val.map seen =
          if old_weak = true ∧ s.weak = false then (r.state.val.map seen).set s.id (.defined file.val false) else r.state.val.map seen := by
        rw [ite_eq_left ⟨light,by simpa using strong⟩]
        simp [(index_mut_vec set_).2,List.map_set,seen,fits,id_]
      cases entry with
      | none =>
        have := same run; simp only [Prod.mk.injEq] at this
        exact plain rfl rfl rfl rfl this.2.symm state_
      | some entry =>
        obtain ⟨⟨⟨_,_⟩,_⟩,_,run⟩ := bind_ok.mp run
        have := same run; simp only [Prod.mk.injEq] at this
        refine plain ?_ ?_ ?_ ?_ this.2.symm state_ <;> rfl
  · have := same run; simp only [Prod.mk.injEq] at this
    exact plain (st := r.state) rfl rfl rfl rfl this.2.symm (by simp [firm])

#print axioms again_exact
theorem define_exact {r r' : load_order.Replay} {n file : Std.Usize} {b : Bool} {p} {s : bald_wasm_load_symbols.Symbol}
    (run : load_order.Replay.define r n file s = ok (b,r')) (good : Good r) (provides : Provides r.input p)
    (near : file.val < r.input.active.val.length) :
    Did r r' (match (view r).state[s.id.val]? with
      | some (Seen.defined old weak) => (view r).redefined file.val (sym s) old weak
      | some Seen.provided => if s.weak then view r else (view r).defined (world r.input p) file.val (sym s)
      | _ => (view r).defined (world r.input p) file.val (sym s)) := by
  unfold load_order.Replay.define at run
  obtain ⟨id,cast_,run⟩ := bind_ok.mp run
  cases same cast_
  have id_ : (sym s).id = (UScalar.cast .Usize s.id : Std.Usize).val := by simp [sym]
  obtain ⟨split,as_,run⟩ := bind_ok.mp run
  rw [good.whole] at as_
  cases same as_
  obtain ⟨_,no,run⟩ := bind_ok.mp run
  cases same no
  obtain ⟨n',at_,run⟩ := bind_ok.mp run
  have at_ : (view r).state[s.id.val]? = some (seen n') := by simpa [view] using congrArg (Option.map seen) (index_vec at_)
  rw [at_]
  cases n' with
  | Absent => exact first_exact run good provides near ⟨id_,rfl,rfl⟩
  | Undefined => exact first_exact run good provides near ⟨id_,rfl,rfl⟩
  | Provided =>
    rcases tested run with ⟨light,run⟩ | ⟨strong,run⟩
    · obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      cases same run
      simp only [seen,light,ite_true]
      exact ⟨rfl,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
    · simp only [seen,strong,Bool.false_eq_true,ite_false]
      exact first_exact run good provides near ⟨id_,rfl,rfl⟩
  | Defined old weak => exact again_exact run good near ⟨id_,rfl⟩

theorem set_last {α : Type _} {l : List α} {x : α} (h : l ≠ []) : l.set (l.length-1) x = l.dropLast ++ [x] := by
  obtain ⟨a,y,rfl⟩ := List.eq_nil_or_concat l |>.resolve_left h
  simp

/-- One step of the innermost parse. `noted` asks for a trace or for signatures too. -/
theorem step_exact {r r' : load_order.Replay} {n : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.step r n false = ok (b,r')) (good : Good r) (provides : Provides r.input p)
    (size : n.val = r.input.active.val.length) :
    match (view r).stack.getLast? with
    | none => b = false ∧ Did r r' (view r)
    | some (file,next) => b = true ∧ Did r r' ((view r).next (world r.input p) file next) := by
  unfold load_order.Replay.step at run
  obtain ⟨⟨s,put⟩,ref,run⟩ := bind_ok.mp run
  have := same ref
  simp only [alloc.vec.Vec.deref_mut,Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  obtain ⟨⟨o,back⟩,last_,run⟩ := bind_ok.mp run
  have := same last_
  simp only [Prod.mk.injEq] at this
  obtain ⟨ends,rfl⟩ := this
  have ends : r.stack.val.getLast? = o := ends
  have top : (view r).stack.getLast? = o.map pair := by rw [← ends]; simp [view]
  rw [top]
  cases o with
  | none =>
    have := same run; simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨rfl,rfl,⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
  | some e =>
    obtain ⟨file,next⟩ := e
    have member : (file,next) ∈ r.stack.val := List.mem_of_getLast? ends
    have near : file.val < r.input.active.val.length := good.stack _ member
    have some_ : r.stack.val ≠ [] := List.ne_nil_of_mem member
    obtain ⟨o1,sub_,run⟩ := bind_ok.mp run
    rw [under (by omega)] at sub_
    cases same sub_
    obtain ⟨list,got,run⟩ := bind_ok.mp run
    have got := get_rows got
    obtain ⟨o2,at_,run⟩ := bind_ok.mp run
    have there : list.val[next.val]? = o2 := by
      simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get] using at_
    have at_ : ((world r.input p).rows file.val)[next.val]? = o2.map sym := by simp [world,← got,there]
    simp only [Option.map_some,pair,View.next,at_]
    have start : r.stack.val = r.stack.val.dropLast ++ [(file,next)] := by
      obtain ⟨l,y,e⟩ := List.eq_nil_or_concat r.stack.val |>.resolve_left some_
      rw [e] at ends ⊢; simp at ends ⊢; exact ends
    have stack_ : ∀ {q : load_order.Replay} {k : alloc.vec.Vec (Std.Usize × Std.Usize)} {x : Std.Usize}, q = {r with stack := k} →
        k.val = r.stack.val.set (r.stack.val.length-1) (file,x) →
        Did r q {view r with stack := (view r).stack.dropLast ++ [(file.val,x.val)]} := by
      rintro q k x rfl e
      rw [set_last some_] at e
      refine ⟨?_,⟨good.native,good.progress,fun y m => ?_,good.claimed,good.quiet,good.whole⟩,rfl,rfl,rfl,rfl⟩
      · simp [view,e,pair]
      · rw [show ({r with stack := k} : load_order.Replay).stack.val = r.stack.val.dropLast ++ [(file,x)] from e] at m
        rcases List.mem_append.mp m with m | m
        · exact good.stack y (List.mem_of_mem_dropLast m)
        · rw [List.mem_singleton.mp m]; exact near
    cases o2 with
    | none =>
      have did := stack_ (x := next) (k := ⟨.from (r.stack.val.set (r.stack.val.length-1) (file,next)) (by simp)⟩) rfl (Slice.from_val ..)
      have whole : {view r with stack := (view r).stack.dropLast ++ [(file.val,next.val)]} = view r := by
        have : (view r).stack.dropLast ++ [(file.val,next.val)] = (view r).stack := by
          have := congrArg (List.map pair) start
          simpa [view,pair] using this.symm
        rw [this]
      rw [whole] at did
      obtain ⟨two,yes⟩ := end_exact run did.good (by simpa using by omega)
      exact ⟨yes,did.view ▸ did.then two⟩
    | some x =>
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨after,more,run⟩ := bind_ok.mp run
      have after_ : after.val = next.val + 1 := above (by first | exact .inl more | exact .inr more) (by
        have := (List.getElem?_eq_some_iff.mp there).1
        have := list.property
        omega)
      obtain ⟨id,cast_,run⟩ := bind_ok.mp run
      cases same cast_
      obtain ⟨⟨_,q⟩,note,run⟩ := bind_ok.mp run
      obtain ⟨q2,noted,run⟩ := bind_ok.mp run
      cases same noted
      have did := stack_ (x := after) (k := ⟨.from (r.stack.val.set (r.stack.val.length-1) (file,after)) (by simp)⟩) rfl (Slice.from_val ..)
      have did := did.then (did.view ▸ note_exact note did.good)
      rw [after_] at did
      simp only [Option.map_some]
      rcases tested run with ⟨defines,run⟩ | ⟨refers,run⟩
      · obtain ⟨⟨_,t⟩,define,run⟩ := bind_ok.mp run
        have := same run; simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        have two := define_exact define did.good (did.input ▸ provides) (did.input ▸ near)
        rw [did.input,did.view] at two
        refine ⟨rfl,?_⟩
        simp only [sym,defines,ite_true]
        exact did.then two
      · rw [ite_eq_right (by simpa [sym] using refers)]
        rcases tested run with ⟨light,run⟩ | ⟨strong,run⟩
        · have := same run; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl,rfl⟩ := this
          refine ⟨rfl,?_⟩
          rw [ite_eq_left (by simpa [sym] using light)]
          exact did
        · obtain ⟨id,cast_,run⟩ := bind_ok.mp run
          cases same cast_
          obtain ⟨⟨_,t⟩,refer,run⟩ := bind_ok.mp run
          have := same run; simp only [Prod.mk.injEq] at this
          obtain ⟨rfl,rfl⟩ := this
          have two := reference_exact refer did.good (did.input ▸ provides)
          rw [did.input,did.view] at two
          refine ⟨rfl,?_⟩
          rw [ite_eq_right (by simpa [sym] using strong)]
          have id_ : (UScalar.cast .Usize x.id : Std.Usize).val = (sym x).id := by simp [sym]
          rw [id_] at two
          exact did.then two

#print axioms step_exact
/-! ## Whole parses -/

/-- The open parses end, with all that they load. -/
inductive Drains (w : World) : View → View → Prop
  | done {v : View} (empty : v.stack = []) : Drains w v v
  | next {v v' : View} {file next : Nat} (top : v.stack.getLast? = some (file,next)) (rest : Drains w (v.next w file next) v') : Drains w v v'

theorem stays {r : load_order.Replay} (good : Good r) : Did r r (view r) := ⟨rfl,good,rfl,rfl,rfl,rfl⟩

/-- A run did what is related to where it began. -/
def Goes (r r' : load_order.Replay) (R : View → View → Prop) : Prop := Did r r' (view r') ∧ R (view r) (view r')

theorem drain_exact {r r' : load_order.Replay} {b : Bool} {p} (run : load_order.Replay.drain r = ok (b,r')) (good : Good r)
    (provides : Provides r.input p) : Goes r r' (Drains (world r.input p)) := by
  unfold load_order.Replay.drain at run
  obtain ⟨noted,which,run⟩ := bind_ok.mp run
  have : noted = false := by
    rcases tested which with ⟨yes,_⟩ | ⟨_,which⟩
    · rw [good.native.trace] at yes; cases yes
    · obtain ⟨b,none_,which⟩ := bind_ok.mp which
      have : b = true := by
        simp only [core.slice.Slice.is_empty] at none_
        have := good.native.variants
        cases same none_
        simp [this]
      subst this
      simp only [ite_true] at which
      obtain ⟨b1,none_,which⟩ := bind_ok.mp which
      rw [good.native.met b1 none_] at which
      exact (same which).symm.trans (by simp)
  subst this
  obtain ⟨s,loop_,run⟩ := bind_ok.mp run
  have := same run; simp only [Prod.mk.injEq] at this
  obtain ⟨_,rfl⟩ := this
  refine PartialLoop.returns_any (fun q => Did r q (view q) ∧ ∀ v, Drains (world r.input p) (view q) v → Drains (world r.input p) (view r) v)
    (fun q => Goes r q (Drains (world r.input p))) ?_ ⟨stays good,fun _ h => h⟩ loop_
  rintro q c ⟨did,back⟩ one
  unfold load_order.Replay.drain_loop.body at one
  obtain ⟨⟨more,t⟩,step_,one⟩ := bind_ok.mp one
  have exact_ := step_exact step_ did.good (did.input ▸ provides) (by simp [Slice.len,did.input])
  cases top : (view q).stack.getLast? with
  | none =>
    rw [top] at exact_
    obtain ⟨rfl,two⟩ := exact_
    cases same one
    have e := two.view
    exact ⟨did.then (e ▸ two),back _ (by rw [e]; exact .done (by simpa using top))⟩
  | some e =>
    obtain ⟨file,next⟩ := e
    rw [top] at exact_
    obtain ⟨rfl,two⟩ := exact_
    cases same one
    rw [did.input] at two
    exact ⟨did.then (two.view ▸ two),fun v h => back v (.next top (two.view ▸ h))⟩

/-- A member offers a name. A name that is needed loads it at once, and nothing offers more for it then. -/
def OffersName (w : World) (m : Nat) (pending : Bool) (v : View) (id : Nat) (v' : View) : Prop :=
  if pending = true ∧ v.members[m]? = some .Lazy ∧ v.state[id]? = some .undefined then Drains w (v.extracted w m id) v' else v' = v

/-- An archive member has its turn. -/
def Offers (w : World) (m : Nat) (v v' : View) : Prop :=
  Each (OffersName w m (v.members[m]? = some .Pending)) {v with members := v.members.set m .Lazy} (w.definitions m) v'

theorem offer_name_exact {r r' : load_order.Replay} {m id : Std.Usize} {pending b : Bool} {p}
    (run : load_order.Replay.offer_name r m id pending false false = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    Goes r r' fun v v' => OffersName (world r.input p) m.val pending v id.val v' := by
  unfold load_order.Replay.offer_name at run
  obtain ⟨met,same_,run⟩ := bind_ok.mp run
  cases same same_
  obtain ⟨⟨pending',split⟩,as_,run⟩ := bind_ok.mp run
  rw [good.whole] at as_
  have := same as_; simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  have back : {r with split := none} = r := by rw [← good.whole]
  obtain ⟨none_,no_variants,run⟩ := bind_ok.mp run
  have : none_ = none := by
    simp only [core.bool.Bool.then_some] at no_variants
    simpa using no_variants.symm
  subst this
  obtain ⟨member,at_,run⟩ := bind_ok.mp run
  obtain ⟨was,name_,run⟩ := bind_ok.mp run
  have at_ := index_vec at_
  have name_ := index_vec name_
  obtain ⟨go,test,run⟩ := bind_ok.mp run
  have go_ : go = true ↔ pending = true ∧ member = .Lazy ∧ was = .Undefined := by
    cases member <;> cases pending <;> cases was <;>
      simp [load_order.Member.triggers,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
        load_order.Member.Insts.CoreCmpPartialEqMember.eq,Discriminant.read_discriminant,load_order.Member.read_discriminant,
        core.option.Option.is_none,core.option.Option.is_some_and] at test <;> simp_all <;> exact either test
  have cond : (pending = true ∧ (view r).members[m.val]? = some .Lazy ∧ (view r).state[id.val]? = some .undefined) ↔ go = true := by
    rw [go_]
    simp only [view,at_,Option.some.injEq,List.getElem?_map,name_,Option.map_some]
    cases was <;> simp [seen]
  rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
  · obtain ⟨⟨_,s⟩,load,run⟩ := bind_ok.mp run
    obtain ⟨⟨_,t⟩,all,run⟩ := bind_ok.mp run
    have := same run; simp only [Prod.mk.injEq] at this
    obtain ⟨_,rfl⟩ := this
    have load : load_order.Replay.extract r m id = _ := (congrArg (load_order.Replay.extract · m id) back).symm.trans load
    have one := extract_exact (p := p) load good
    have two := drain_exact all one.good (one.input ▸ provides)
    refine ⟨Did.then one two.1,?_⟩
    show OffersName _ _ _ _ _ _
    rw [OffersName,ite_eq_left (cond.mpr yes)]
    have := two.2
    rw [one.input,one.view] at this
    exact this
  · have := same run; simp only [Prod.mk.injEq] at this
    obtain rfl := back.symm.trans this.2
    refine ⟨stays good,?_⟩
    show OffersName _ _ _ _ _ _
    rw [OffersName,ite_eq_right (fun h => no (cond.mp h))]

/-- How a loop hands back its replay. -/
def spread (self : load_order.Replay) :=
  (self.input.trace,self.input.eager,self.input.positions,self.input.definitions,self.input.provider,self.input.members,
    self.input.symbols,self.input.bitcode,self.input.bitcode_positions,self.input.bitcode_members,self.input.selected_for,
    self.input.roots,self.input.complete,self.input.generated,self.input.active,self.input.names,self.input.libraries,self.input.variants,
    self.input.met,self.input.met_names,self.input.groups,self.state,self.members,self.stack,self.progress,self.contested,self.claimed,self.claims,
    self.next_symbol_rank,self.variants,self.met,self.split,self.order,self.turn)

theorem offer_exact {r r' : load_order.Replay} {m : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.offer r m = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    Goes r r' (Offers (world r.input p) m.val) := by
  unfold load_order.Replay.offer at run
  obtain ⟨⟨_,put⟩,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨was,put'⟩,set_,run⟩ := bind_ok.mp run
  obtain ⟨⟨pending,now⟩,begin_,run⟩ := bind_ok.mp run
  obtain ⟨b1,quiet,run⟩ := bind_ok.mp run
  obtain ⟨b2,quiet',run⟩ := bind_ok.mp run
  have e1 := good.quiet _ quiet
  have e2 := good.native.met _ quiet'
  subst e1 e2
  obtain ⟨⟨_,t⟩,names_,after⟩ := bind_ok.mp run
  obtain ⟨_,_,after⟩ := bind_ok.mp after
  obtain ⟨_,_,after⟩ := bind_ok.mp after
  have was_ := (index_mut_vec set_).1
  have start : now = .Lazy ∧ (pending = true ↔ was = .Pending) := by
    cases was <;> · simp [load_order.Member.begin_offer,load_order.Member.Insts.CoreCmpPartialEqMember.eq,
                      Discriminant.read_discriminant,load_order.Member.read_discriminant] at begin_
                    simp [← begin_.1,← begin_.2]
  obtain ⟨now_,pending_⟩ := start
  -- What is left only records the offer.
  have last : Goes r t (Offers (world r.input p) m.val) → Goes r r' (Offers (world r.input p) m.val) := by
    rintro ⟨did,offers⟩
    have rest : ∀ {o : bald_wasm_load_order_types.Order}, r' = {t with order := o} → o.parse = t.order.parse → o.list = t.order.list →
        o.first_definitions = t.order.first_definitions → o.unselected = t.order.unselected → Goes r r' (Offers (world r.input p) m.val) := by
      rintro o rfl e1 e2 e3 e4
      have e : view {t with order := o} = view t := by simp only [view,e1,e2,e3,e4]
      have g := did.good
      exact ⟨⟨rfl,⟨g.native,g.progress,g.stack,g.claimed,g.quiet,g.whole⟩,did.input,did.variants,did.met,did.turn⟩,by rw [e]; exact offers⟩
    rcases tested after with ⟨_,after⟩ | ⟨_,after⟩
    · obtain ⟨_,_,after⟩ := bind_ok.mp after
      rcases tested after with ⟨_,after⟩ | ⟨_,after⟩
      · obtain ⟨_,_,after⟩ := bind_ok.mp after
        have := same after; simp only [Prod.mk.injEq] at this
        exact rest this.2.symm rfl rfl rfl rfl
      · have := same after; simp only [Prod.mk.injEq] at this
        exact rest this.2.symm rfl rfl rfl rfl
    · have := same after; simp only [Prod.mk.injEq] at this
      exact this.2 ▸ ⟨did,offers⟩
  subst now_
  apply last
  unfold load_order.Replay.offer_names at names_
  obtain ⟨ids,defs,names_⟩ := bind_ok.mp names_
  obtain ⟨it,from_,names_⟩ := bind_ok.mp names_
  cases same from_
  obtain ⟨tuple,all,names_⟩ := bind_ok.mp names_
  let s : load_order.Replay := {r with members := put' .Lazy, order := {r.order with offered := put (alloc.vec.Vec.len r.order.list)}}
  have good' : Good s := ⟨good.native,good.progress,good.stack,good.claimed,good.quiet,good.whole⟩
  obtain ⟨u,rfl,⟨did,_⟩,each⟩ := walks (fun q => Did s q (view q) ∧ True) view spread
    (fun v (id : Std.Usize) v' => OffersName (world r.input p) m.val pending v id.val v') (by
      rintro it q c _ ⟨did,_⟩ one
      simp only [load_order.Replay.offer_names_loop.body] at one
      obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
      obtain ⟨at_,moved⟩ := next_slice next
      rw [at_]
      cases o with
      | none => exact (same one).symm
      | some id =>
        obtain ⟨⟨_,q'⟩,note,one⟩ := bind_ok.mp one
        have noted := note_exact note did.good
        rcases tested one with ⟨_,one⟩ | ⟨idle,one⟩
        · obtain ⟨⟨_,q2⟩,offer_,one⟩ := bind_ok.mp one
          have two := offer_name_exact (p := p) offer_ noted.good (by rw [noted.input,did.input]; exact provides)
          refine ⟨q2,by rw [← moved (by simp)]; exact (same one).symm,⟨did.then (noted.then two.1),trivial⟩,?_⟩
          have := two.2
          rw [noted.input,did.input,noted.view] at this
          exact this
        · refine ⟨q',by rw [← moved (by simp)]; exact (same one).symm,⟨did.then (noted.view ▸ noted),trivial⟩,?_⟩
          rw [OffersName,ite_eq_right (by simp at idle; simp [idle])]
          exact noted.view) ⟨stays good',trivial⟩ all
  have := same names_; simp only [Prod.mk.injEq] at this
  obtain ⟨_,e⟩ := this
  have e : t = u := e.symm
  subst e
  refine ⟨⟨rfl,did.good,did.input,did.variants,did.met,did.turn⟩,?_⟩
  have s_ : view s = {view r with members := (view r).members.set m.val .Lazy} := by simp [s,view,(index_mut_vec set_).2]
  have pend : decide ((view r).members[m.val]? = some .Pending) = pending := by
    rw [Bool.eq_iff_iff,decide_eq_true_iff,pending_]
    simp [view,was_]
  have defs_ : (world r.input p).definitions m.val = ids.val.map (·.val) := by simp [world,index_slice defs]
  show Each _ _ _ _
  rw [pend,defs_,← s_]
  exact each.map

/-! ## The inputs in their order -/

structure Turns where
  members : Nat
  libraries : Nat

def turns (r : load_order.Replay) : Turns := ⟨r.turn.members.val,r.turn.libraries.val⟩

/-- The library whose turn it is before an object. -/
def World.library? (w : World) (object : Nat) (t : Turns) : Option (List Nat) :=
  match w.libraries[t.libraries]? with
  | some ((objects,members),names) => if objects ≤ object ∧ members ≤ t.members then some names else none
  | none => none

/-- Whether another member has its turn before an object. -/
def World.due (w : World) (object : Nat) (t : Turns) : Prop := ∃ objects, w.positions[t.members]? = some objects ∧ objects ≤ object

/-- What precedes an object has its turn. -/
inductive Precedes (w : World) (object : Nat) : View → Turns → View → Turns → Prop
  | library {v v' : View} {t t' : Turns} {names : List Nat} (which : w.library? object t = some names)
      (rest : Precedes w object {v with state := names.foldl provide v.state} {t with libraries := t.libraries+1} v' t') :
      Precedes w object v t v' t'
  | member {v u v' : View} {t t' : Turns} (no : w.library? object t = none) (yes : w.due object t) (offers : Offers w t.members v u)
      (rest : Precedes w object u {t with members := t.members+1} v' t') : Precedes w object v t v' t'
  | stop {v : View} {t : Turns} (no : w.library? object t = none) (none_ : ¬w.due object t) : Precedes w object v t v t

/-- The inputs from an object on have their turn. -/
inductive Follows (w : World) : Nat → View → Turns → View → Prop
  | object {k : Nat} {v u u' v' : View} {t t' : Turns} (more : k < w.eager) (before : Precedes w k v t u t')
      (parse : Drains w (u.begun k) u') (rest : Follows w (k+1) u' t' v') : Follows w k v t v'
  | last {v v' : View} {t t' : Turns} (before : Precedes w w.eager v t v' t') : Follows w w.eager v t v'

/-- What a run keeps that can go on to another input. -/
structure Kept (r r' : load_order.Replay) : Prop where
  good : Good r'
  input : r'.input = r.input

theorem Kept.then {r s t : load_order.Replay} (one : Kept r s) (two : Kept s t) : Kept r t := ⟨two.good,two.input.trans one.input⟩

theorem Goes.kept {r s : load_order.Replay} {R} (h : Goes r s R) : Kept r s := ⟨h.1.good,h.1.input⟩

theorem Goes.turns {r s : load_order.Replay} {R} (h : Goes r s R) : turns s = turns r := by
  unfold WasmReplay.turns; rw [h.1.turn]

theorem supply_exact {r r' : load_order.Replay} {names : Slice Std.Usize} {b : Bool}
    (run : load_order.Replay.supply r names = ok (b,r')) (good : Good r) :
    b = true ∧ Did r r' {view r with state := (names.val.map (·.val)).foldl provide (view r).state} := by
  unfold load_order.Replay.supply at run
  obtain ⟨it,from_,run⟩ := bind_ok.mp run
  cases same from_
  obtain ⟨tuple,all,run⟩ := bind_ok.mp run
  obtain ⟨u,rfl,did,each⟩ := walks (fun q => Did r q (view q)) view spread
    (fun v (id : Std.Usize) v' => v' = {v with state := provide v.state id.val}) (by
      rintro it q c _ did one
      simp only [load_order.Replay.supply_loop.body] at one
      obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
      obtain ⟨at_,moved⟩ := next_slice next
      rw [at_]
      cases o with
      | none => exact (same one).symm
      | some id =>
        obtain ⟨⟨n,put⟩,set_,one⟩ := bind_ok.mp one
        obtain ⟨n',gives,one⟩ := bind_ok.mp one
        obtain ⟨⟨_,q'⟩,note,one⟩ := bind_ok.mp one
        have g := did.good
        have two := note_exact note ⟨g.native,g.progress,g.stack,g.claimed,g.quiet,g.whole⟩
        refine ⟨q',by rw [← moved (by simp)]; exact (same one).symm,
          ⟨rfl,two.good,two.input.trans did.input,two.variants.trans did.variants,two.met.trans did.met,two.turn.trans did.turn⟩,?_⟩
        rw [two.view]
        simp only [view,(index_mut_vec set_).2,provided (index_mut_vec set_).1 gives]) (stays good) all
  have := same run; simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,e⟩ := this
  have e : r' = u := e.symm
  subst e
  refine ⟨rfl,?_,did.good,did.input,did.variants,did.met,did.turn⟩
  have : ∀ {l : List Std.Usize} {a b : View}, Each (fun v (id : Std.Usize) v' => v' = {v with state := provide v.state id.val}) a l b →
      b = {a with state := (l.map (·.val)).foldl provide a.state} := by
    intro l a b h
    induction h with
    | nil => rfl
    | cons one _ ih => rw [ih,one]; rfl
  exact this each

theorem member_exact {r r' : load_order.Replay} {object : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.member_or_bitcode r object = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    (b = false ∧ r' = r ∧ ¬(world r.input p).due object.val (turns r)) ∨
    (b = true ∧ (world r.input p).due object.val (turns r) ∧ Kept r r' ∧ Offers (world r.input p) (turns r).members (view r) (view r') ∧
      turns r' = {turns r with members := (turns r).members+1}) := by
  unfold load_order.Replay.member_or_bitcode at run
  obtain ⟨o,none_,run⟩ := bind_ok.mp run
  have : o = none := by
    have files := good.native.files
    simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,files] using none_.symm
  subst this
  obtain ⟨o,filter,run⟩ := bind_ok.mp run
  cases same filter
  obtain ⟨o,at_,run⟩ := bind_ok.mp run
  have at_ : (world r.input p).positions[(turns r).members]? = o.map (·.val) := by
    have : r.input.positions.val[r.turn.members.val]? = o := by
      simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get] using at_
    simp [world,turns,this]
  cases o with
  | none =>
    have := same run; simp only [Prod.mk.injEq] at this
    exact .inl ⟨this.1.symm,this.2.symm,by rintro ⟨n,h,_⟩; rw [at_] at h; cases h⟩
  | some objects =>
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    · obtain ⟨b1,all,run⟩ := bind_ok.mp run
      cases same all
      obtain ⟨⟨_,s⟩,offer_,run⟩ := bind_ok.mp run
      obtain ⟨n,more,run⟩ := bind_ok.mp run
      have := same run; simp only [Prod.mk.injEq] at this
      obtain ⟨rfl,rfl⟩ := this
      have did := offer_exact offer_ good provides
      have near : r.turn.members.val < Std.Usize.max := by
        have : r.input.positions.val[r.turn.members.val]? ≠ none := by
          intro h
          simp [world,turns,h] at at_
        have := List.getElem?_eq_none_iff.not.mp this
        have := r.input.positions.property
        omega
      have more := above (by first | exact .inl more | exact .inr more) (by rw [did.1.turn]; exact near)
      have g := did.1.good
      refine .inr ⟨rfl,⟨objects.val,at_,by simpa using yes⟩,⟨⟨g.native,g.progress,g.stack,g.claimed,g.quiet,g.whole⟩,did.1.input⟩,did.2,?_⟩
      simp only [turns,more,did.1.turn]
    · have := same run; simp only [Prod.mk.injEq] at this
      exact .inl ⟨this.1.symm,this.2.symm,by rintro ⟨n,h,le⟩; rw [at_] at h; cases h; exact no (by simpa using le)⟩

theorem before_exact {r r' : load_order.Replay} {object : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.before r object = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    (b = false → r' = r ∧ (world r.input p).library? object.val (turns r) = none ∧ ¬(world r.input p).due object.val (turns r)) ∧
    (b = true → Kept r r' ∧ ∀ v t, Precedes (world r.input p) object.val (view r') (turns r') v t →
      Precedes (world r.input p) object.val (view r) (turns r) v t) := by
  unfold load_order.Replay.before at run
  obtain ⟨o,at_,run⟩ := bind_ok.mp run
  have at' : r.input.libraries.val[r.turn.libraries.val]? = o := by
    simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get] using at_
  have at_ : (world r.input p).libraries[(turns r).libraries]? = o.map fun l => ((l.1.1.val,l.1.2.1.val),l.2.val.map (·.val)) := by
    simp [world,turns,at']
  have others : (world r.input p).library? object.val (turns r) = none → load_order.Replay.member_or_bitcode r object = ok (b,r') →
    (b = false → r' = r ∧ (world r.input p).library? object.val (turns r) = none ∧ ¬(world r.input p).due object.val (turns r)) ∧
    (b = true → Kept r r' ∧ ∀ v t, Precedes (world r.input p) object.val (view r') (turns r') v t →
      Precedes (world r.input p) object.val (view r) (turns r) v t) := by
    intro no run
    rcases member_exact run good provides with ⟨rfl,rfl,none_⟩ | ⟨rfl,yes,kept,offers,after⟩
    · exact ⟨fun _ => ⟨rfl,no,none_⟩,by simp⟩
    · exact ⟨by simp,fun _ => ⟨kept,fun v t h => .member no yes offers (after ▸ h)⟩⟩
  cases o with
  | none => exact others (by simp [World.library?,at_]) run
  | some l =>
    obtain ⟨⟨objects,lazy,files⟩,names⟩ := l
    have none_ := good.native.libraries _ (List.mem_of_getElem? at')
    rcases tested run with ⟨one,run⟩ | ⟨no,run⟩
    · rcases tested run with ⟨two,run⟩ | ⟨no,run⟩
      · rcases tested run with ⟨_,run⟩ | ⟨no,_⟩
        · obtain ⟨n,more,run⟩ := bind_ok.mp run
          have g := good
          obtain ⟨rfl,did⟩ := supply_exact run ⟨g.native,g.progress,g.stack,g.claimed,g.quiet,g.whole⟩
          have more := above (by first | exact .inl more | exact .inr more) (by
            have := (List.getElem?_eq_some_iff.mp at').1
            have := r.input.libraries.property
            omega)
          refine ⟨by simp,fun _ => ⟨⟨did.good,did.input⟩,fun v t h => .library (names := names.val.map (·.val)) ?_ ?_⟩⟩
          · simp only [World.library?,at_,Option.map_some]
            exact ite_eq_left ⟨by simpa using one,by simpa [turns] using two⟩
          · have e : turns r' = {turns r with libraries := (turns r).libraries+1} := by simp only [turns,did.turn,more]
            have d : names.deref.val = names.val := by simp [alloc.vec.Vec.deref]
            rw [e,did.view,d] at h
            exact h
        · exact absurd (by simp at none_; simp [none_]) no
      · refine others ?_ run
        simp only [World.library?,at_,Option.map_some]
        exact ite_eq_right fun h => no (by simpa [turns] using h.2)
    · refine others ?_ run
      simp only [World.library?,at_,Option.map_some]
      exact ite_eq_right fun h => no (by simpa using h.1)

theorem precede_exact {r r' : load_order.Replay} {object : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.precede r object = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    Kept r r' ∧ Precedes (world r.input p) object.val (view r) (turns r) (view r') (turns r') := by
  unfold load_order.Replay.precede at run
  obtain ⟨s,loop_,run⟩ := bind_ok.mp run
  have := same run; simp only [Prod.mk.injEq] at this
  obtain ⟨_,rfl⟩ := this
  refine PartialLoop.returns_any (fun q => Kept r q ∧ ∀ v t, Precedes (world r.input p) object.val (view q) (turns q) v t →
      Precedes (world r.input p) object.val (view r) (turns r) v t)
    (fun q => Kept r q ∧ Precedes (world r.input p) object.val (view r) (turns r) (view q) (turns q)) ?_ ⟨⟨good,rfl⟩,fun _ _ h => h⟩ loop_
  rintro q c ⟨kept,back⟩ one
  unfold load_order.Replay.precede_loop.body at one
  obtain ⟨⟨more,t⟩,step_,one⟩ := bind_ok.mp one
  have ⟨stop,go⟩ := before_exact step_ kept.good (kept.input ▸ provides)
  rw [kept.input] at stop go
  cases more with
  | false =>
    cases same one
    obtain ⟨rfl,no,none_⟩ := stop rfl
    exact ⟨kept,back _ _ (.stop no none_)⟩
  | true =>
    cases same one
    obtain ⟨two,on⟩ := go rfl
    exact ⟨kept.then two,fun v t h => back v t (on v t h)⟩

theorem enter_exact {r r' : load_order.Replay} {object : Std.Usize} {b : Bool} {p}
    (run : load_order.Replay.enter r object = ok (b,r')) (good : Good r) (provides : Provides r.input p)
    (live : r.input.active.val[object.val]? = some true) :
    Goes r r' fun v v' => Drains (world r.input p) (v.begun object.val) v' := by
  unfold load_order.Replay.enter at run
  obtain ⟨⟨_,s⟩,begin_,run⟩ := bind_ok.mp run
  have one := begin_exact begin_ good (.inr live)
  have two := drain_exact run one.good (one.input ▸ provides)
  refine ⟨one.then two.1,?_⟩
  have := two.2
  rw [one.input,one.view] at this
  exact this

theorem next_range {a z : Std.Usize} {o it} (h : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨a,z⟩ = ok (o,it)) :
    (a.val < z.val ∧ o = some a ∧ it.start.val = a.val+1 ∧ it.end = z) ∨ (z.val ≤ a.val ∧ o = none) := by
  obtain ⟨v,run,post⟩ := Straight.result (core.iter.range.IteratorRange.next_Usize_spec ⟨a,z⟩)
  rw [run] at h
  cases same h
  simp only at post
  obtain ⟨first,last⟩ := post
  split at first
  · exact .inl ⟨‹_›,first.1,first.2,last⟩
  · exact .inr ⟨by omega,first.1⟩

theorem inputs_exact {r r' : load_order.Replay} {b : Bool} {p}
    (run : load_order.Replay.inputs r = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    Kept r r' ∧ Follows (world r.input p) 0 (view r) (turns r) (view r') := by
  unfold load_order.Replay.inputs at run
  obtain ⟨tuple,loop_,run⟩ := bind_ok.mp run
  have : ∃ q, tuple = spread q ∧ Kept r q ∧ ∀ v, Follows (world r.input p) r.input.eager.val (view q) (turns q) v →
      Follows (world r.input p) 0 (view r) (turns r) v := by
    refine PartialLoop.returns_any (fun x : core.ops.range.Range Std.Usize × load_order.Replay => x.1.end = r.input.eager ∧ x.1.start.val ≤ r.input.eager.val ∧
        Kept r x.2 ∧ ∀ v, Follows (world r.input p) x.1.start.val (view x.2) (turns x.2) v → Follows (world r.input p) 0 (view r) (turns r) v)
      (fun t => ∃ q, t = spread q ∧ Kept r q ∧ ∀ v, Follows (world r.input p) r.input.eager.val (view q) (turns q) v →
        Follows (world r.input p) 0 (view r) (turns r) v) ?_ ⟨rfl,by simp,⟨good,rfl⟩,fun _ h => by simpa using h⟩ loop_
    rintro ⟨⟨a,z⟩,q⟩ c ⟨rfl,within,kept,back⟩ one
    simp only [load_order.Replay.inputs_loop.body] at one
    obtain ⟨⟨o,it⟩,next,one⟩ := bind_ok.mp one
    rcases next_range next with ⟨lt,rfl,start,last⟩ | ⟨ge,rfl⟩
    · obtain ⟨⟨_,s⟩,before,one⟩ := bind_ok.mp one
      obtain ⟨⟨_,t⟩,enter_,one⟩ := bind_ok.mp one
      cases same one
      have ⟨k1,goes⟩ := precede_exact before kept.good (kept.input ▸ provides)
      have two := enter_exact (p := p) enter_ k1.good (by rw [k1.input,kept.input]; exact provides)
        (by rw [k1.input,kept.input]; exact good.native.live _ lt)
      refine ⟨last,by simp only at lt start ⊢; omega,kept.then (k1.then two.kept),fun v h => back v ?_⟩
      rw [start] at h
      have go := two.2
      rw [k1.input,kept.input] at go
      rw [kept.input] at goes
      exact .object lt goes go (two.turns ▸ h)
    · have := same one
      subst this
      exact ⟨q,rfl,kept,fun v h => back v (by rwa [show a.val = r.input.eager.val by simp only at within ge; omega])⟩
  obtain ⟨q,rfl,kept,back⟩ := this
  have ⟨k1,goes⟩ := precede_exact (r := q) run kept.good (kept.input ▸ provides)
  refine ⟨kept.then k1,back _ ?_⟩
  rw [kept.input] at goes
  exact .last goes

/-- An option refers to a name. -/
def Rooted (w : World) (v : View) (id : Nat) (v' : View) : Prop :=
  if (v.state[id]?).any Seen.done then v' = v else
    match w.provider id with
    | some m => Drains w (v.extracted w m id) v'
    | none => v' = v

theorem roots_exact {r r' : load_order.Replay} {b : Bool} {p}
    (run : load_order.Replay.roots r = ok (b,r')) (good : Good r) (provides : Provides r.input p) :
    Goes r r' fun v v' => Each (Rooted (world r.input p)) v (world r.input p).roots v' := by
  unfold load_order.Replay.roots at run
  obtain ⟨it,from_,run⟩ := bind_ok.mp run
  cases same from_
  obtain ⟨tuple,all,run⟩ := bind_ok.mp run
  obtain ⟨u,rfl,did,each⟩ := walks (fun q => Did r q (view q)) view spread
    (fun v (id : Std.Usize) v' => Rooted (world r.input p) v id.val v') (by
      rintro it q c _ did one
      simp only [load_order.Replay.roots_loop.body] at one
      obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
      obtain ⟨at_,moved⟩ := next_slice next
      rw [at_]
      cases o with
      | none => exact (same one).symm
      | some id =>
        obtain ⟨n,got,one⟩ := bind_ok.mp one
        obtain ⟨done_,test,one⟩ := bind_ok.mp one
        have got := index_vec got
        have test : done_ = (seen n).done := by cases n <;> exact (same test).symm
        have cond : ((view q).state[id.val]?).any Seen.done = done_ := by simp [view,got,test]
        rcases tested one with ⟨yes,one⟩ | ⟨no,one⟩
        · refine ⟨q,by rw [← moved (by simp)]; exact (same one).symm,did,?_⟩
          rw [Rooted,ite_eq_left (cond.trans yes)]
        · obtain ⟨o,call,one⟩ := bind_ok.mp one
          have call := provider_exact call did.good.whole
          have who : (world r.input p).provider id.val = o.map (·.val) := by
            rw [did.input] at call
            exact (provides id o call).symm
          have rooted : ∀ v', Rooted (world r.input p) (view q) id.val v' ↔ (match o.map (·.val) with
              | some m => Drains (world r.input p) ((view q).extracted (world r.input p) m id.val) v'
              | none => v' = view q) := by
            intro v'
            rw [Rooted,ite_eq_right (by rw [cond]; exact no),who]
          cases o with
          | none =>
            exact ⟨q,by rw [← moved (by simp)]; exact (same one).symm,did,(rooted _).mpr rfl⟩
          | some m =>
            obtain ⟨⟨_,s⟩,load,one⟩ := bind_ok.mp one
            obtain ⟨⟨_,t⟩,all,one⟩ := bind_ok.mp one
            have a := extract_exact (p := p) load did.good
            have b := drain_exact all a.good (by rw [a.input,did.input]; exact provides)
            refine ⟨t,by rw [← moved (by simp)]; exact (same one).symm,did.then (a.then b.1),(rooted _).mpr ?_⟩
            have := b.2
            rw [a.view,a.input,did.input] at this
            exact this) (stays good) all
  have := same run; simp only [Prod.mk.injEq] at this
  obtain ⟨_,e⟩ := this
  have e : r' = u := e.symm
  subst e
  exact ⟨did,each.map⟩

theorem generated_exact {r r' : load_order.Replay} {b : Bool} (run : load_order.Replay.generated r = ok (b,r')) (good : Good r) : r' = r := by
  unfold load_order.Replay.generated at run
  obtain ⟨it,from_,run⟩ := bind_ok.mp run
  cases same from_
  obtain ⟨tuple,all,run⟩ := bind_ok.mp run
  obtain ⟨u,rfl,e,_⟩ := walks (fun q => q = r) view spread (fun _ (_ : Std.Usize) _ => True) (by
    rintro it q c whole e one
    simp only [load_order.Replay.generated_loop.body] at one
    obtain ⟨⟨o,it'⟩,next,one⟩ := bind_ok.mp one
    obtain ⟨at_,_⟩ := next_slice next
    have : it.slice.val[it.i]? = none := by rw [whole,good.native.generated]; rfl
    rw [this] at at_ ⊢
    subst at_
    exact (same one).symm) rfl all
  have := same run; simp only [Prod.mk.injEq] at this
  exact this.2.symm.trans e

/-- Where the replay begins. -/
def World.start (w : World) (names : Nat) : View where
  state := List.replicate names .absent
  members := List.replicate w.positions.length .Waiting
  stack := []
  progress := List.replicate w.objects .Unplaced
  claimed _ := none
  claims := 0
  parsed := []
  listed := []
  first := []
  unselected := []

/-- The objects that nothing reached, which keep their order after the others. -/
def View.rest (w : World) (v : View) : List Nat := (List.range w.objects).filter fun o => v.progress[o]? = some .Unplaced

theorem rest_exact {n z : Std.Usize} {v : alloc.vec.Vec load_order.Parse} {po lo v1 : alloc.vec.Vec Std.Usize} {po' lo' v1'}
    (run : load_order.order_loop0 n ⟨0#usize,z⟩ v po lo v1 = ok (po',lo',v1')) :
    let rest := (List.range z.val).filter fun o => v.val[o]? = some .Unplaced
    po'.val.map (·.val) = po.val.map (·.val) ++ rest ∧ lo'.val.map (·.val) = lo.val.map (·.val) ++ rest := by
  refine PartialLoop.returns_any (fun x : core.ops.range.Range Std.Usize × bald_wasm_load_order_types.ParseOrder × bald_wasm_load_order_types.ListOrder × alloc.vec.Vec Std.Usize =>
      x.1.end = z ∧ x.1.start.val ≤ z.val ∧
      (let rest := (List.range x.1.start.val).filter fun o => v.val[o]? = some .Unplaced
       x.2.1.val.map (·.val) = po.val.map (·.val) ++ rest ∧ x.2.2.1.val.map (·.val) = lo.val.map (·.val) ++ rest))
    (fun t => let rest := (List.range z.val).filter fun o => v.val[o]? = some .Unplaced
      t.1.val.map (·.val) = po.val.map (·.val) ++ rest ∧ t.2.1.val.map (·.val) = lo.val.map (·.val) ++ rest) ?_
    ⟨rfl,by simp,by simp⟩ run
  rintro ⟨⟨a,z⟩,p1,l1,v1⟩ c ⟨rfl,within,e1,e2⟩ one
  simp only [load_order.order_loop0.body] at one
  obtain ⟨⟨o,it⟩,next,one⟩ := bind_ok.mp one
  rcases next_range next with ⟨lt,rfl,start,last⟩ | ⟨ge,rfl⟩
  · obtain ⟨x,got,one⟩ := bind_ok.mp one
    obtain ⟨fresh,test,one⟩ := bind_ok.mp one
    have got := index_vec got
    have test := unplaced test
    rcases tested one with ⟨yes,one⟩ | ⟨no,one⟩
    · obtain ⟨p2,push1,one⟩ := bind_ok.mp one
      obtain ⟨_,_,one⟩ := bind_ok.mp one
      obtain ⟨l2,push2,one⟩ := bind_ok.mp one
      cases same one
      refine ⟨last,by simp only at lt start ⊢; omega,?_⟩
      simp only at e1 e2 start
      simp [start,List.range_succ,push_vec push1,push_vec push2,e1,e2,got,test.mp yes]
    · cases same one
      refine ⟨last,by simp only at lt start ⊢; omega,?_⟩
      simp only at e1 e2 start
      have : x ≠ .Unplaced := fun h => no (test.mpr h)
      simp [start,List.range_succ,e1,e2,got,this]
  · cases same one
    have : a.val = z.val := by simp only at within ge; omega
    simp only at e1 e2
    rw [this] at e1 e2
    exact ⟨e1,e2⟩

theorem filled {T : Type} {inst : core.clone.Clone T} {x : T} {n : Std.Usize} {v} (copy : inst.clone x = ok x)
    (h : alloc.vec.from_elem_global inst x n = ok v) : v.val = List.replicate n.val x := by
  obtain ⟨w,run,post⟩ := Straight.result (alloc.vec.from_elem_global_spec inst x n copy)
  rw [run] at h
  cases same h
  simpa using post.1

variable (σ) in
/-- What the proof needs from the standard library: a new map is empty. -/
def NewIsEmpty : Prop := ∀ (m : std.collections.hash.map.HashMap Std.Usize bald_wasm_signature_variants.Variants) b,
  std.collections.hash.map.HashMapKVRandomStateGlobal.new Std.Usize bald_wasm_signature_variants.Variants = ok m →
  std.collections.hash.map.HashMap.is_empty m = ok b → b = true

/-- The members whose objects were not begun. -/
def View.left (w : World) (n : Nat) (v : View) : List Nat := (List.range n).filter fun m => (w.member m).any fun f => decide (v.progress[f]? = some .Unplaced)

theorem unplaced_exact {members : Slice (Option Std.Usize)} {progress : Slice load_order.Parse} {v}
    (run : load_order.unplaced members progress = ok v) :
    v.val.map (·.val) = (List.range members.val.length).filter fun m => ((members.val[m]?).join.map (·.val)).any fun f => decide (progress.val[f]? = some .Unplaced) := by
  let P : Nat → Bool := fun m => ((members.val[m]?).join.map (·.val)).any fun f => decide (progress.val[f]? = some .Unplaced)
  unfold load_order.unplaced at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  unfold load_order.unplaced_loop at run
  refine PartialLoop.returns_any (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Option Std.Usize)) × alloc.vec.Vec Std.Usize =>
      ∃ k, x.1.iter = ⟨members,k⟩ ∧ x.1.count.val = k ∧ x.2.val.map (·.val) = (List.range k).filter P)
    (fun v => v.val.map (·.val) = (List.range members.val.length).filter P) ?_ ⟨0,rfl,rfl,by simp⟩ run
  rintro ⟨⟨it,c⟩,w⟩ r ⟨k,rfl,c_,made⟩ one
  simp only at c_ made one
  unfold load_order.unplaced_loop.body at one
  obtain ⟨⟨o,e'⟩,next,one⟩ := bind_ok.mp one
  unfold core.iter.adapters.enumerate.IteratorEnumerate.next at next
  obtain ⟨⟨o1,it⟩,step,next⟩ := bind_ok.mp next
  obtain ⟨sl,none_,some_⟩ := PartialLoop.next_element _ step
  simp only at sl none_ some_ next
  cases o1 with
  | none =>
    cases same next
    cases same one
    have := (none_ rfl).1
    show w.val.map (·.val) = _
    rw [made]
    -- There are no members after the last.
    obtain ⟨n,e⟩ : ∃ n, k = members.val.length + n := ⟨k-members.val.length,by omega⟩
    rw [e,List.range_add,List.filter_append]
    have : ((List.range n).map (members.val.length + ·)).filter P = [] := by
      rw [List.filter_eq_nil_iff]
      intro m h
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
      simp [P]
    rw [this,List.append_nil]
  | some x =>
    obtain ⟨at_,i_⟩ := some_ x rfl
    obtain ⟨n,add,next⟩ := bind_ok.mp next
    cases same next
    have n_ : n.val = k+1 := by
      have := UScalar.add_equiv c 1#usize
      rw [add] at this
      simp at this
      omega
    have it_ : it = ⟨members,k+1⟩ := by obtain ⟨s',i'⟩ := it; simp only at sl i_; rw [sl,i_]
    subst it_
    -- What is left is whether member `k` counts.
    suffices rest : ∃ w', r = ControlFlow.cont (⟨⟨members,k+1⟩,n⟩,w') ∧ w'.val.map (·.val) = w.val.map (·.val) ++ if P k = true then [k] else [] by
      obtain ⟨w',rfl,e⟩ := rest
      refine ⟨k+1,rfl,n_,?_⟩
      simp only
      rw [e,made,List.range_succ,List.filter_append,List.filter_singleton]
      cases P k <;> rfl
    cases x with
    | none =>
      cases same one
      exact ⟨w,rfl,by simp [P,at_]⟩
    | some f =>
      obtain ⟨q,got,one⟩ := bind_ok.mp one
      obtain ⟨fresh,test,one⟩ := bind_ok.mp one
      have got := index_slice got
      have test := unplaced test
      have p_ : P k = true ↔ q = .Unplaced := by simp [P,at_,got]
      rcases tested one with ⟨yes,one⟩ | ⟨no,one⟩
      · obtain ⟨w',push,one⟩ := bind_ok.mp one
        cases same one
        exact ⟨w',rfl,by rw [ite_eq_left (p_.mpr (test.mp yes)),push_vec push]; simp [c_]⟩
      · cases same one
        exact ⟨w,rfl,by rw [ite_eq_right fun h => no (test.mpr (p_.mp h))]; simp⟩

/-- What `order` returns for native files: the inputs and then the roots have their turn, and objects that nothing reached
come last. The replay is only right if it ends with nothing in `unselected`; else Bald loads those members and runs it again. -/
theorem order_exact {i : bald_wasm_load_order_types.Input} {o : bald_wasm_load_order_types.Order} {p}
    (run : load_order.order i = ok o) (native : Native i) (provides : Provides i p)
    (fresh : NewIsEmpty σ) :
    ∃ v v', Follows (world i p) 0 ((world i p).start i.names.val) ⟨0,0⟩ v ∧ Each (Rooted (world i p)) v (world i p).roots v' ∧
      o.parse.val.map (·.val) = v'.parsed ++ v'.rest (world i p) ∧ o.list.val.map (·.val) = v'.listed ++ v'.rest (world i p) ∧
      o.first_definitions.val.map pair = v'.first ∧ o.unselected.val.map pair = v'.unselected ∧
      (i.complete = true → o.unreached.val.map (·.val) = v'.left (world i p) i.members.val.length) := by
  unfold load_order.order at run
  obtain ⟨state,state_,run⟩ := bind_ok.mp run
  obtain ⟨members,members_,run⟩ := bind_ok.mp run
  obtain ⟨progress,progress_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨variants,new,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨split,none_groups,run⟩ := bind_ok.mp run
  rw [native.groups] at none_groups
  cases same none_groups
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨files,count,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,a⟩,inputs_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,b⟩,roots_,run⟩ := bind_ok.mp run
  obtain ⟨⟨_,c⟩,generated_,run⟩ := bind_ok.mp run
  obtain ⟨left_,out_,run⟩ := bind_ok.mp run
  obtain ⟨⟨parse,list,_⟩,rest_,tail⟩ := bind_ok.mp run
  have state_ := filled rfl state_
  have members_ := filled rfl members_
  have progress_ := filled rfl progress_
  have none_ : files.val = 0 := by
    have := same count
    rw [← this]
    simp [native.symbols]
  have ⟨k1,follows⟩ := inputs_exact (p := p) inputs_ ⟨native,by simp [progress_],by simp,by simp,fun b h => fresh _ b new h,rfl⟩ provides
  have k1i : a.input = i := k1.input
  have two := roots_exact (p := p) roots_ k1.good (k1i ▸ provides)
  have e : c = b := generated_exact generated_ two.1.good
  subst e
  have inp : c.input = i := two.1.input.trans k1i
  have last := rest_exact rest_
  refine ⟨view a,view c,?_,?_,?_⟩
  · refine cast ?_ follows
    congr 1
    simp [view,World.start,state_,members_,progress_,world,seen]
    exact ⟨funext fun _ => by simp [claimant],by simp [alloc.vec.Vec.with_capacity]⟩
  · have := two.2; rwa [k1i] at this
  · have size : (Slice.len i.active).val = (world i p).objects := by simp [world]
    have done_ : o.parse = parse ∧ o.list = list ∧ o.first_definitions = c.order.first_definitions ∧ o.unselected = c.order.unselected ∧ o.unreached = left_ := by
      rcases tested tail with ⟨some_,_⟩ | ⟨_,tail⟩
      · exact absurd (show _ < files.val by simpa using some_) (by omega)
      · obtain ⟨b,_,tail⟩ := bind_ok.mp tail
        rcases tested tail with ⟨_,tail⟩ | ⟨_,tail⟩
        · cases same tail; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
        · obtain ⟨_,_,tail⟩ := bind_ok.mp tail
          obtain ⟨_,_,tail⟩ := bind_ok.mp tail
          obtain ⟨_,_,tail⟩ := bind_ok.mp tail
          obtain ⟨⟨_,_⟩,_,tail⟩ := bind_ok.mp tail
          obtain ⟨_,_,tail⟩ := bind_ok.mp tail
          cases same tail; exact ⟨rfl,rfl,rfl,rfl,rfl⟩
    rw [done_.1,done_.2.1,done_.2.2.1,done_.2.2.2.1,done_.2.2.2.2,last.1,last.2,size]
    refine ⟨rfl,rfl,rfl,rfl,fun complete => ?_⟩
    unfold load_order.left_out at out_
    rw [ite_eq_left complete] at out_
    have same_ : (alloc.vec.Vec.deref c.progress).val = c.progress.val := by simp [alloc.vec.Vec.deref]
    refine (unplaced_exact out_).trans ?_
    rw [same_]
    rfl

#print axioms order_exact
#print axioms roots_exact
#print axioms generated_exact
#print axioms rest_exact
#print axioms before_exact
#print axioms inputs_exact
#print axioms supply_exact
#print axioms member_exact
#print axioms offer_exact
#print axioms drain_exact
#print axioms offer_name_exact
#print axioms claimed_exact
#print axioms first_exact
#print axioms note_exact
#print axioms end_exact
#print axioms extract_exact
#print axioms reference_exact
#print axioms begin_exact
#print axioms extract_member
#print axioms supplied
#print axioms folds
