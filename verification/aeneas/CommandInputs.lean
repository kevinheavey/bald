import CommandWords
import Straight

/-! The inputs that Bald has read so far, and the settings for the next one,
as the reference's list of files, groups and libraries. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords
open LinkReference.ScriptSource (Flags Argument Item)
namespace CommandInputs

inductive Names : bald_args_common.InputKind → String → Prop
  | library (n : String) : Names (.Lib n) ("-l" ++ n)
  | file {a w} : Text a w → isFile w = true → Names (.File (.Borrowed a)) w

/-- An input, its settings, and whether it is an object of a `--start-lib` list. -/
abbrev Entry := String × Flags × Bool

mutual
def entries (lib : Bool) : Argument → List Entry
  | .file p f => [(p,f,lib)]
  | .group xs => entriesOf lib xs
  | .lib xs => entriesOf true xs
def entriesOf (lib : Bool) : List Argument → List Entry
  | [] => []
  | x::xs => entries lib x ++ entriesOf lib xs
end

theorem entriesOf_append (lib : Bool) (xs ys : List Argument) :
    entriesOf lib (xs ++ ys) = entriesOf lib xs ++ entriesOf lib ys := by
  induction xs with
  | nil => rfl
  | cons x xs h => simp [entriesOf,h]

/-- Bald keeps this entry in the group with number `g`, or in none if that is 0. -/
structure Is (g : Nat) (i : bald_args_common.Input) (e : Entry) : Prop where
  names : Names i.kind e.1
  settings : e.2.1 = ⟨i.whole_archive,i.as_needed,i.link_static,false,false⟩
  lib : i.lazy = e.2.2
  group : i.group.val = g
  plain : i.copy_needed = false ∧ i.binary = false ∧ i.weak = false ∧ i.script_applied = false

/-- What a bracket can hold: at least one file, and no `--start-lib` list inside another bracket. -/
inductive Solid : Argument → Prop
  | file (p : String) (f : Flags) : Solid (.file p f)
  | lib {ps : List (String × Flags)} : ps ≠ [] → Solid (.lib (ps.map fun x => .file x.1 x.2))
  | group {xs : List Argument} : xs ≠ [] → (∀ x ∈ xs, Solid x) → (∀ ys, .lib ys ∉ xs) → Solid (.group xs)

/-- The brackets that are still open. -/
def Open (gs : List (Array Argument)) (lib : Bool) : Prop :=
  (∀ g ∈ gs, ∀ x ∈ g.toList, Solid x ∧ ∀ ys, x ≠ .lib ys) ∧
    (lib = true → ∃ g, gs = [g] ∧ ∃ ps : List (String × Flags), g.toList = ps.map fun x => .file x.1 x.2)

/-- The inputs before any open group. Each bracket has its own number, and no
earlier one has a number above `n`. -/
inductive Closed : List Item → List bald_args_common.Input → Nat → Prop
  | nil : Closed [] [] 0
  | file {js is n p f i} : Closed js is n → Is 0 i (p,f,false) → Closed (js ++ [.input (.file p f)]) (is ++ [i]) n
  | bracket {js is n a xs g} : Closed js is n → n < g → (∀ p f, a ≠ .file p f) → Solid a →
      List.Forall₂ (Is g) xs (entries false a) → Closed (js ++ [.input a]) (is ++ xs) g

/-- The entries of the open brackets, whose innermost one comes first. -/
def opened : List (Array Argument) → Bool → List Entry
  | [], _ => []
  | xs::outer, lib => opened outer false ++ entriesOf lib xs.toList

/-- Bald's flat list has the closed inputs first, then those of the open
brackets. All open brackets share the last number given out, `last`. -/
def Items (js : List Item) (gs : List (Array Argument)) (lib : Bool) (last : Nat)
    (xs : List bald_args_common.Input) : Prop :=
  ∃ done rest n, xs = done ++ rest ∧ Closed js done n ∧ List.Forall₂ (Is last) rest (opened gs lib) ∧
    (if gs = [] then n ≤ last else n < last) ∧ Open gs lib

section items
variable {js : List Item} {gs : List (Array Argument)} {lib : Bool} {last : Nat} {xs : List bald_args_common.Input}

/-- Where the reference puts the next argument. -/
def added (js : List Item) (gs : List (Array Argument)) (a : Argument) : List Item × List (Array Argument) :=
  match gs with
  | [] => (js ++ [.input a],[])
  | g::outer => (js,g.push a::outer)

theorem Items.push (h : Items js gs lib last xs) {x : bald_args_common.Input} {p : String} {f : Flags}
    (outside : gs = [] → lib = false) (i : Is (if gs = [] then 0 else last) x (p,f,lib)) :
    Items (added js gs (.file p f)).1 (added js gs (.file p f)).2 lib last (xs ++ [x]) := by
  obtain ⟨done,rest,n,rfl,closed,open_,le,solid,files⟩ := h
  cases gs with
  | nil =>
    cases outside rfl
    cases open_
    exact ⟨done ++ [x],[],n,by simp,closed.file (by simpa using i),.nil,by simpa [added] using le,
      by simp [added],nofun⟩
  | cons g outer =>
    refine ⟨done,rest ++ [x],n,by simp,closed,?_,by simpa [added] using le,?_,fun l => ?_⟩
    rotate_left
    · intro g' m y my
      simp only [added,List.mem_cons] at m
      rcases m with rfl | m
      · simp only [Array.toList_push,List.mem_append,List.mem_singleton] at my
        rcases my with my | rfl
        · exact solid g (by simp) y my
        · exact ⟨.file p f,nofun⟩
      · exact solid g' (by simp [m]) y my
    · obtain ⟨g',e,ps,shape⟩ := files l
      cases e
      exact ⟨g.push (.file p f),rfl,ps ++ [(p,f)],by simp [shape]⟩
    have : opened ((g.push (.file p f))::outer) lib = opened (g::outer) lib ++ [(p,f,lib)] := by
      simp [opened,entriesOf_append,entriesOf,entries]
    simp only [added,this]
    exact List.rel_append open_ (.cons (by simpa using i) .nil)

theorem Items.begin (h : Items js gs false last xs) (inner : Bool) (outside : inner = true → gs = []) :
    Items js (#[]::gs) inner (if gs = [] then last+1 else last) xs := by
  obtain ⟨done,rest,n,rfl,closed,open_,le,solid,_⟩ := h
  refine ⟨done,rest,n,rfl,closed,?_,?_,by simpa using solid,fun l => ⟨#[],by simp [outside l],[],rfl⟩⟩
  · cases gs with
    | nil => simpa [opened,entriesOf] using open_
    | cons g outer => simpa [opened,entriesOf] using open_
  · split at le <;> simp_all

theorem Items.close {g : Array Argument} {outer : List (Array Argument)} (h : Items js (g::outer) lib last xs)
    {a : Argument} (same : entries false a = entriesOf lib g.toList) (list : ∀ p f, a ≠ .file p f)
    (whole : Solid a) (inner : outer = [] ∨ ∀ ys, a ≠ .lib ys) :
    Items (added js outer a).1 (added js outer a).2 false last xs := by
  obtain ⟨done,rest,n,rfl,closed,open_,lt,solid,_⟩ := h
  simp only [reduceCtorEq,↓reduceIte] at lt
  cases outer with
  | nil =>
    refine ⟨_,[],last,(List.append_nil _).symm,closed.bracket lt list whole ?_,.nil,by simp [added],by simp [added],nofun⟩
    simpa [opened,same] using open_
  | cons g' o =>
    refine ⟨done,rest,n,rfl,closed,?_,by simpa [added] using lt,?_,nofun⟩
    rotate_left
    · intro h m y my
      simp only [added,List.mem_cons] at m
      rcases m with rfl | m
      · simp only [Array.toList_push,List.mem_append,List.mem_singleton] at my
        rcases my with my | rfl
        · exact solid g' (by simp) y my
        · exact ⟨whole,inner.resolve_left (by simp)⟩
      · exact solid h (by simp [m]) y my
    simpa [added,opened,entriesOf_append,entriesOf,same] using open_

theorem Items.drop {outer : List (Array Argument)} (h : Items js (#[]::outer) lib last xs) :
    Items js outer false last xs := by
  obtain ⟨done,rest,n,rfl,closed,open_,lt,solid,_⟩ := h
  simp only [reduceCtorEq,↓reduceIte] at lt
  refine ⟨done,rest,n,rfl,closed,by simpa [opened,entriesOf] using open_,?_,fun g m => solid g (by simp [m]),nofun⟩
  split <;> omega

theorem Items.solid (h : Items js gs lib last xs) : ∀ g ∈ gs, ∀ x ∈ g.toList, Solid x ∧ ∀ ys, x ≠ .lib ys := by
  obtain ⟨_,_,_,_,_,_,_,h,_⟩ := h
  exact h

theorem Items.files {g : Array Argument} {outer : List (Array Argument)} (h : Items js (g::outer) true last xs) :
    outer = [] ∧ ∃ ps : List (String × Flags), g.toList = ps.map fun x => .file x.1 x.2 := by
  obtain ⟨_,_,_,_,_,_,_,_,h⟩ := h
  obtain ⟨g',e,ps,shape⟩ := h rfl
  cases e
  exact ⟨rfl,ps,shape⟩

/-- A bracket that is kept has a file. -/
theorem Solid.some {a : Argument} (h : Solid a) (lib : Bool) : entries lib a ≠ [] := by
  induction h generalizing lib with
  | file => simp [entries]
  | @lib ps ne =>
    cases ps with
    | nil => exact (ne rfl).elim
    | cons p ps => simp [entries,entriesOf]
  | @group xs ne _ _ ih =>
    cases xs with
    | nil => exact (ne rfl).elim
    | cons x xs => simp [entries,entriesOf,ih x (by simp)]

/-- Both lists of inputs are empty at the same time. -/
theorem Items.fresh (h : Items js gs lib last xs) : (js.isEmpty && gs.all (·.isEmpty)) = decide (xs.length = 0) := by
  obtain ⟨done,rest,n,rfl,closed,open_,_,solid,_⟩ := h
  have one : js = [] ↔ done = [] := by
    cases closed with
    | nil => simp
    | file => simp
    | bracket _ _ _ solid rows =>
      have some := solid.some false
      constructor
      · simp
      · intro e
        obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp e
        exact (some (List.length_eq_zero_iff.mp rows.length_eq.symm)).elim
  have two : ∀ (gs : List (Array Argument)) (lib : Bool), (∀ g ∈ gs, ∀ x ∈ g.toList, Solid x) →
      (gs.all (·.isEmpty) = true ↔ opened gs lib = []) := by
    intro gs
    induction gs with
    | nil => intro lib _; simp [opened]
    | cons g outer ih =>
      intro lib solid
      have rest := ih false fun g m => solid g (by simp [m])
      have here : g.isEmpty = true ↔ entriesOf lib g.toList = [] := by
        obtain ⟨ys⟩ := g
        cases ys with
        | nil => simp [entriesOf]
        | cons y ys => simp [entriesOf,(solid ⟨y::ys⟩ List.mem_cons_self y List.mem_cons_self).some lib]
      rw [List.all_cons,Bool.and_eq_true,opened,List.append_eq_nil_iff,rest,here]
      exact and_comm
  have three : rest = [] ↔ gs.all (·.isEmpty) = true := by
    rw [two gs lib fun g m x k => (solid g m x k).1]
    constructor
    · rintro rfl
      cases rows : opened gs lib with
      | nil => rfl
      | cons => rw [rows] at open_; cases open_
    · intro e
      rw [e] at open_
      cases open_
      rfl
  rw [Bool.eq_iff_iff,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.length_eq_zero_iff,List.append_eq_nil_iff,one,three]

end items

/-- The settings that `--push-state` saved. -/
structure Saved (f : Flags) (b : bald_args_state.SavedInputState) : Prop where
  settings : f = ⟨b.whole_archive,b.as_needed,b.link_static,false,false⟩
  plain : b.copy_needed = false

structure Inputs (s : State) (i : bald_args_state.InputState) (stack : alloc.vec.Vec bald_args_state.SavedInputState) :
    Prop where
  argv : i.native_argv.active = false
  settings : s.flags = ⟨i.whole_archive,i.as_needed,i.link_static,false,false⟩
  plain : i.copy_needed = false ∧ i.binary_format = false
  saved : List.Forall₂ Saved s.saved stack.val.reverse
  coff : i.groups.coff_lazy = none
  lib : bald_args_brackets.Position.lazy i.groups.lld.position = ok s.lib
  matched : i.groups.lld.lib_open = s.lib ∧ i.groups.lld.lib_error = none
  depth : ∃ d, i.groups.grouping = .Gnu d ∧ d.val + s.lib.toNat = s.groups.length
  items : Items s.job.inputs s.groups s.lib (UScalar.val i.groups.ordinal) i.inputs.val

/-- Bald counts inputs, groups and saved settings in 32 or more bits. -/
structure Room (i : bald_args_state.InputState) (stack : alloc.vec.Vec bald_args_state.SavedInputState) (k : Nat) :
    Prop where
  inputs : i.inputs.val.length + k ≤ U32.max
  stack : stack.val.length + k ≤ U32.max
  ordinal : UScalar.val i.groups.ordinal + k ≤ U32.max
  depth : ∀ d, i.groups.grouping = .Gnu d → d.val + k ≤ U32.max

theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < U32.max) :
    ∃ v', alloc.vec.Vec.push v x = ok v' ∧ v'.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push
  have : v.val.length + 1 ≤ U32.max := h
  simp only [this,decide_true,Bool.true_or,↓reduceDIte]
  exact ⟨_,rfl,by simp⟩

/-! What Bald's bracket counters do. -/
section brackets
open bald_args_brackets

/-- The position after a bracket that is allowed there. -/
def lib' (l : Bool) : Bracket → Bool
  | .StartGroup | .EndGroup => l
  | .StartLib => true
  | .EndLib => false

theorem lld_advance {b : LldBrackets} {l : Bool} {e : Bracket} (lazy : Position.lazy b.position = ok l)
    (o : b.lib_open = l) (none_ : b.lib_error = none) (can : (e = .StartLib → l = false) ∧ (e = .EndLib → l = true)) :
    ∃ b', LldBrackets.advance b e = ok b' ∧ Position.lazy b'.position = ok (lib' l e) ∧
      b'.lib_open = lib' l e ∧ b'.lib_error = none := by
  obtain ⟨p,first,op,err⟩ := b
  simp only at lazy o none_
  subst o none_
  cases p <;> simp only [Position.lazy,ok.injEq] at lazy <;> subst lazy <;> cases e <;>
    simp_all [LldBrackets.advance,Position.lazy,Position.grouped,lib'] <;>
    cases first <;> simp

theorem add_one {x : Std.U32} (h : x.val + 1 ≤ U32.max) :
    ∃ y, U32.checked_add x 1#u32 = some y ∧ y.val = x.val + 1 := by
  have := U32.checked_add_bv_spec x 1#u32
  split at this
  · rename_i y e
    exact ⟨y,e,by simpa using this.2.1⟩
  · exfalso
    scalar_tac

theorem group_begins {ordinal d : Std.U32} {lld b : LldBrackets}
    (adv : LldBrackets.advance lld .StartGroup = ok b) (deep : d.val + 1 ≤ U32.max) (many : ordinal.val + 1 ≤ U32.max) :
    ∃ d' n' : Std.U32, InputGroups.advance ⟨.Gnu d,ordinal,lld,none⟩ .StartGroup = ok (.Ok (),⟨.Gnu d',n',b,none⟩) ∧
      d'.val = d.val + 1 ∧ n'.val = if d.val = 0 then ordinal.val + 1 else ordinal.val := by
  obtain ⟨d1,e1,v1⟩ := add_one deep
  obtain ⟨n1,e2,v2⟩ := add_one many
  by_cases z : d = 0#u32
  · refine ⟨d1,n1,?_,v1,by simp [z,v2]⟩
    simp [InputGroups.advance,scan.InputGroups.outside,InputGroups.grouped,scan.Outside.allocate,z,e2,adv,lift,
      core.result.Result.Insts.CoreOpsTry.branch,show U32.checked_add 0#u32 1#u32 = some d1 from z ▸ e1]
  · refine ⟨d1,ordinal,?_,v1,by simp [show d.val ≠ 0 by scalar_tac]⟩
    simp [InputGroups.advance,scan.InputGroups.outside,InputGroups.grouped,z,e1,adv,lift,
      core.result.Result.Insts.CoreOpsTry.branch]

theorem lib_begins {ordinal d : Std.U32} {lld b : LldBrackets}
    (adv : LldBrackets.advance lld .StartLib = ok b) (many : ordinal.val + 1 ≤ U32.max) :
    ∃ n' : Std.U32, InputGroups.advance ⟨.Gnu d,ordinal,lld,none⟩ .StartLib = ok (.Ok (),⟨.Gnu d,n',b,none⟩) ∧
      n'.val = if d.val = 0 then ordinal.val + 1 else ordinal.val := by
  obtain ⟨n1,e2,v2⟩ := add_one many
  by_cases z : d = 0#u32
  · refine ⟨n1,?_,by simp [z,v2]⟩
    simp [InputGroups.advance,scan.InputGroups.outside,InputGroups.grouped,scan.Outside.allocate,z,e2,adv,lift,
      core.result.Result.Insts.CoreOpsTry.branch]
  · refine ⟨ordinal,?_,by simp [show d.val ≠ 0 by scalar_tac]⟩
    simp [InputGroups.advance,scan.InputGroups.outside,InputGroups.grouped,z,adv]

theorem group_ends {ordinal d : Std.U32} {lld b : LldBrackets}
    (adv : LldBrackets.advance lld .EndGroup = ok b) (deep : 0 < d.val) :
    ∃ d' : Std.U32, InputGroups.advance ⟨.Gnu d,ordinal,lld,none⟩ .EndGroup = ok (.Ok (),⟨.Gnu d',ordinal,b,none⟩) ∧
      d.val = d'.val + 1 := by
  have z : d ≠ 0#u32 := by scalar_tac
  obtain ⟨d',e,w,v⟩ := Straight.minus32 d 1#u32 (by scalar_tac)
  refine ⟨d',?_,by scalar_tac⟩
  -- The subtraction wraps in a build without overflow checks.
  have both : d - 1#u32 = ok d' ∧ lift (Std.U32.wrapping_sub d 1#u32) = ok d' := ⟨e,congrArg ok w⟩
  simp [InputGroups.advance,z,both,adv]

theorem lib_ends {ordinal d : Std.U32} {lld b : LldBrackets} (adv : LldBrackets.advance lld .EndLib = ok b) :
    InputGroups.advance ⟨.Gnu d,ordinal,lld,none⟩ .EndLib = ok (.Ok (),⟨.Gnu d,ordinal,b,none⟩) := by
  simp [InputGroups.advance,adv]

end brackets

section push
variable {s : State} {i : bald_args_state.InputState} {stack : alloc.vec.Vec bald_args_state.SavedInputState}

/-- The next input gets the current settings and the innermost bracket. -/
theorem input_is (h : Inputs s i stack) (direct : Bool) {kind : bald_args_common.InputKind} {p : String}
    (n : Names kind p) :
    ∃ x, bald_args_state.InputState.input direct i kind = ok x ∧
      Is (if s.groups = [] then 0 else UScalar.val i.groups.ordinal) x (p,s.flags,s.lib) := by
  obtain ⟨d,gnu,deep⟩ := h.depth
  have lazy (g) : bald_args_brackets.InputGroups.lazy {i.groups with grouping := g} = ok s.lib := by
    simp [bald_args_brackets.InputGroups.lazy,h.coff,h.lib]
  have group : ∃ g, bald_args_brackets.InputGroups.operand_group i.groups = ok g ∧
      g.val = if s.groups = [] then 0 else UScalar.val i.groups.ordinal := by
    unfold bald_args_brackets.InputGroups.operand_group
    simp only [gnu,lazy,bald_args_brackets.InputGroups.group,bald_args_brackets.InputGroups.grouped,
      bald_args_brackets.scan.Ordinal.get,bind_ok]
    cases l : s.lib <;> simp only [l,Bool.toNat_true,Bool.toNat_false] at deep
    · by_cases z : d = 0#u32
      · subst z
        have : s.groups = [] := List.eq_nil_of_length_eq_zero (by simpa using deep.symm)
        simp [this]
      · have : s.groups ≠ [] := by
          intro e
          simp [e] at deep
          scalar_tac
        have : d.val ≠ 0 := by scalar_tac
        simp_all
    · have : s.groups ≠ [] := by
        intro e
        simp [e] at deep
      simp [this]
  obtain ⟨g,eq,val⟩ := group
  have lazy := lazy i.groups.grouping
  simp only [bald_args_state.InputState.input,eq,bind_ok]
  refine ⟨_,by rw [lazy,bind_ok],n,h.settings,rfl,val,h.plain.1,h.plain.2,rfl,rfl⟩

theorem outside (h : Inputs s i stack) (e : s.groups = []) : s.lib = false := by
  obtain ⟨d,_,deep⟩ := h.depth
  cases l : s.lib <;> simp_all

theorem addInput_eq (s : State) (a : Argument) :
    s.addInput a = {s with job := {s.job with inputs := (added s.job.inputs s.groups a).1},
                           groups := (added s.job.inputs s.groups a).2} := by
  unfold State.addInput added
  split <;> simp_all [State.link]

theorem push_ok' (h : Inputs s i stack) {k : Nat} (room : Room i stack (k+1)) (direct : Bool)
    {kind : bald_args_common.InputKind} {p : String} (n : Names kind p) :
    ∃ x v, bald_args_state.InputState.input direct i kind = ok x ∧ alloc.vec.Vec.push i.inputs x = ok v ∧
      Inputs (s.add p) {i with inputs := v} stack ∧ Room {i with inputs := v} stack k := by
  obtain ⟨x,eq,is⟩ := input_is h direct n
  obtain ⟨v,pushed,val⟩ := push_ok i.inputs x (by have := room.inputs; omega)
  refine ⟨x,v,eq,pushed,?_,?_⟩
  · unfold State.add
    rw [addInput_eq]
    refine ⟨h.argv,h.settings,h.plain,h.saved,h.coff,h.lib,h.matched,?_,?_⟩
    · obtain ⟨d,gnu,deep⟩ := h.depth
      refine ⟨d,gnu,deep.trans ?_⟩
      simp only [added]
      split <;> simp_all
    · simpa only [val] using h.items.push (outside h) is
  · refine ⟨?_,?_,?_,?_⟩
    · have := room.inputs
      simp only [val,List.length_append,List.length_singleton]
      omega
    · have := room.stack
      omega
    · have := room.ordinal
      simp only
      omega
    · intro d gnu
      have := room.depth d gnu
      omega

theorem start_group (h : Inputs s i stack) (l : s.lib = false) {k : Nat} (room : Room i stack (k+1)) :
    ∃ g, bald_args_brackets.InputGroups.advance i.groups .StartGroup = ok (.Ok (),g) ∧
      Inputs {s with groups := #[]::s.groups} {i with groups := g} stack ∧ Room {i with groups := g} stack k := by
  obtain ⟨d,gnu,deep⟩ := h.depth
  obtain ⟨argv,settings,plain,saved,coff,lib,⟨libOpen,libError⟩,_,items⟩ := h
  obtain ⟨r1,r2,r3,r4⟩ := room
  have r4 := r4 d gnu
  generalize i.groups = g at *
  obtain ⟨numbering,ordinal,lld,coffLazy⟩ := g
  simp only at gnu coff lib libOpen libError items r3
  subst gnu coff
  obtain ⟨b,adv,p,o,e⟩ := lld_advance lib libOpen libError (e := .StartGroup) ⟨nofun,nofun⟩
  obtain ⟨d',n',eq,dv,nv⟩ := group_begins (ordinal := ordinal) (d := d) adv (by omega) (by omega)
  simp only [l,Bool.toNat_false,Nat.add_zero] at deep
  have empty : d.val = 0 ↔ s.groups = [] := by rw [deep,List.length_eq_zero_iff]
  refine ⟨⟨.Gnu d',n',b,none⟩,eq,⟨argv,settings,plain,saved,rfl,p,⟨o,e⟩,⟨d',rfl,by simp [l,dv,deep]⟩,?_⟩,⟨by simp only; omega,by omega,?_,?_⟩⟩
  · simp only [nv,empty,l]
    exact (l ▸ items).begin false nofun
  · simp only [nv]
    split <;> omega
  · rintro d'' ⟨⟩
    omega

theorem start_lib (h : Inputs s i stack) (l : s.lib = false) (alone : s.groups = []) {k : Nat} (room : Room i stack (k+1)) :
    ∃ g, bald_args_brackets.InputGroups.advance i.groups .StartLib = ok (.Ok (),g) ∧
      Inputs {s with groups := #[]::s.groups, lib := true} {i with groups := g} stack ∧
      Room {i with groups := g} stack k := by
  obtain ⟨d,gnu,deep⟩ := h.depth
  obtain ⟨argv,settings,plain,saved,coff,lib,⟨libOpen,libError⟩,_,items⟩ := h
  obtain ⟨r1,r2,r3,r4⟩ := room
  have r4 := r4 d gnu
  generalize i.groups = g at *
  obtain ⟨numbering,ordinal,lld,coffLazy⟩ := g
  simp only at gnu coff lib libOpen libError items r3
  subst gnu coff
  obtain ⟨b,adv,p,o,e⟩ := lld_advance lib libOpen libError (e := .StartLib) ⟨fun _ => l,nofun⟩
  obtain ⟨n',eq,nv⟩ := lib_begins (ordinal := ordinal) (d := d) adv (by omega)
  simp only [l,Bool.toNat_false,Nat.add_zero] at deep
  have empty : d.val = 0 ↔ s.groups = [] := by rw [deep,List.length_eq_zero_iff]
  refine ⟨⟨.Gnu d,n',b,none⟩,eq,⟨argv,settings,plain,saved,rfl,p,⟨o,e⟩,⟨d,rfl,by simp [deep]⟩,?_⟩,⟨by simp only; omega,by omega,?_,?_⟩⟩
  · simp only [nv,empty]
    exact (l ▸ items).begin true fun _ => alone
  · simp only [nv]
    split <;> omega
  · rintro d'' ⟨⟩
    omega

theorem end_group (h : Inputs s i stack) (l : s.lib = false) {g : Array Argument} {outer : List (Array Argument)}
    (e : s.groups = g::outer) {k : Nat} (room : Room i stack (k+1)) :
    ∃ g', bald_args_brackets.InputGroups.advance i.groups .EndGroup = ok (.Ok (),g') ∧
      Inputs (if g.isEmpty then {s with groups := outer} else {s with groups := outer}.addInput (.group g.toList))
        {i with groups := g'} stack ∧ Room {i with groups := g'} stack k := by
  obtain ⟨d,gnu,deep⟩ := h.depth
  obtain ⟨argv,settings,plain,saved,coff,lib,⟨libOpen,libError⟩,_,items⟩ := h
  obtain ⟨r1,r2,r3,r4⟩ := room
  have r4 := r4 d gnu
  generalize i.groups = g'' at *
  obtain ⟨numbering,ordinal,lld,coffLazy⟩ := g''
  simp only at gnu coff lib libOpen libError items r3
  subst gnu coff
  obtain ⟨b,adv,p,o,e'⟩ := lld_advance lib libOpen libError (e := .EndGroup) ⟨nofun,nofun⟩
  simp only [l,Bool.toNat_false,Nat.add_zero,e,List.length_cons] at deep
  obtain ⟨d',eq,dv⟩ := group_ends (ordinal := ordinal) (d := d) adv (by omega)
  refine ⟨⟨.Gnu d',ordinal,b,none⟩,eq,?_,⟨by simp only; omega,by omega,by simp only; omega,?_⟩⟩
  · rw [l,e] at items
    split
    · rename_i none_
      have : g = #[] := by simpa using none_
      subst this
      exact ⟨argv,settings,plain,saved,rfl,p,⟨o,e'⟩,⟨d',rfl,by simp [l]; omega⟩,by simpa only [l] using items.drop⟩
    · rename_i some_
      rw [addInput_eq]
      have whole : Solid (.group g.toList) := .group (by simpa using some_)
        (fun x m => (items.solid g (by simp) x m).1) fun ys m => (items.solid g (by simp) _ m).2 ys rfl
      refine ⟨argv,settings,plain,saved,rfl,p,⟨o,e'⟩,⟨d',rfl,?_⟩,
        by simpa only [l] using items.close (a := .group g.toList) rfl nofun whole (.inr nofun)⟩
      simp only [l,added]
      split <;> simp_all
  · rintro d'' ⟨⟩
    omega

theorem end_lib (h : Inputs s i stack) (l : s.lib = true) {g : Array Argument} {outer : List (Array Argument)}
    (e : s.groups = g::outer) {k : Nat} (room : Room i stack (k+1)) :
    ∃ g', bald_args_brackets.InputGroups.advance i.groups .EndLib = ok (.Ok (),g') ∧
      Inputs (if g.isEmpty then {s with groups := outer, lib := false}
        else {s with groups := outer, lib := false}.addInput (.lib g.toList)) {i with groups := g'} stack ∧
      Room {i with groups := g'} stack k := by
  obtain ⟨d,gnu,deep⟩ := h.depth
  obtain ⟨argv,settings,plain,saved,coff,lib,⟨libOpen,libError⟩,_,items⟩ := h
  obtain ⟨r1,r2,r3,r4⟩ := room
  have r4 := r4 d gnu
  generalize i.groups = g'' at *
  obtain ⟨numbering,ordinal,lld,coffLazy⟩ := g''
  simp only at gnu coff lib libOpen libError items r3
  subst gnu coff
  obtain ⟨b,adv,p,o,e'⟩ := lld_advance lib libOpen libError (e := .EndLib) ⟨nofun,fun _ => l⟩
  simp only [l,Bool.toNat_true,e,List.length_cons] at deep
  refine ⟨⟨.Gnu d,ordinal,b,none⟩,lib_ends (ordinal := ordinal) (d := d) adv,?_,⟨by simp only; omega,by omega,by simp only; omega,?_⟩⟩
  · rw [l,e] at items
    split
    · rename_i none_
      have : g = #[] := by simpa using none_
      subst this
      exact ⟨argv,settings,plain,saved,rfl,p,⟨o,e'⟩,⟨d,rfl,by simpa using deep⟩,items.drop⟩
    · rw [addInput_eq]
      obtain ⟨outside,ps,shape⟩ := items.files
      refine ⟨argv,settings,plain,saved,rfl,p,⟨o,e'⟩,⟨d,rfl,?_⟩,items.close (a := .lib g.toList) rfl nofun
        (by rw [shape]; exact .lib (by rintro rfl; simp_all)) (.inl outside)⟩
      simp only [added]
      split <;> simp_all
  · rintro d'' ⟨⟩
    omega

/-- What the reference does for the options in `scopes`. -/
def changed : bald_args_state.scope.ScopeOption → State → LinkObjects.ResultOf State
  | .AsNeeded b, s => pure {s with flags.asNeeded := b}
  | .WholeArchive b, s => pure {s with flags.whole := b}
  | .Push, s => pure {s with saved := s.flags :: s.saved}
  | .Pop, s => do
    let flags::saved := s.saved | invalid "--pop-state without --push-state"
    return {s with flags,saved}
  | .Bracket .StartLib, s => do
    if s.lib then invalid "nested --start-lib"
    if !s.groups.isEmpty then invalid "--start-lib inside a group"
    return {s with groups := #[]::s.groups, lib := true}
  | .Bracket .EndLib, s => do
    let xs::outer := s.groups | invalid "--end-lib without --start-lib"
    unless s.lib do invalid "--end-lib without --start-lib"
    let s := {s with groups := outer, lib := false}
    return if xs.isEmpty then s else s.addInput (.lib xs.toList)
  | .Bracket .StartGroup, s => do
    if s.lib then invalid "--start-group after --start-lib"
    return {s with groups := #[]::s.groups}
  | .Bracket .EndGroup, s => do
    if s.lib then invalid "--end-group after --start-lib"
    let xs::outer := s.groups | invalid "--end-group without --start-group"
    let s := {s with groups := outer}
    return if xs.isEmpty then s else s.addInput (.group xs.toList)

theorem invalid_not {α : Type} {r : String} {x : α} (h : (invalid r : LinkObjects.ResultOf α) = .ok x) : False := by
  simp [invalid] at h

/-- Bald accepts each such option that the reference accepts, with the same effect. -/
theorem change (h : Inputs s i stack) {k : Nat} (room : Room i stack (k+1)) {o : bald_args_state.scope.ScopeOption}
    {t : State} (e : changed o s = .ok t) :
    ∃ j stack', bald_args_state.scope.InputState.change_scope i stack o = ok (.Ok (),j,stack') ∧
      Inputs t j stack' ∧ Room j stack' k ∧ j.lib_dirs = i.lib_dirs := by
  have less : Room i stack k := by
    refine ⟨?_,?_,?_,fun d gnu => ?_⟩
    · have := room.inputs; omega
    · have := room.stack; omega
    · have := room.ordinal; omega
    · have := room.depth d gnu; omega
  obtain _ | _ | b | b | _ | _ | _ | _ := o
  · obtain ⟨stack',eq,val⟩ := push_ok stack
      ⟨i.as_needed,i.copy_needed,i.whole_archive,i.link_static⟩ (by have := room.stack; omega)
    simp only [changed,pure,Except.pure,Except.ok.injEq] at e
    subst e
    refine ⟨i,stack',by simp [bald_args_state.scope.InputState.change_scope,bald_args_state.InputState.push_state,eq],
      ⟨h.argv,h.settings,h.plain,?_,h.coff,h.lib,h.matched,h.depth,h.items⟩,⟨less.inputs,?_,less.ordinal,less.depth⟩,rfl⟩
    · simp only [val,List.reverse_append,List.reverse_singleton,List.singleton_append]
      exact .cons ⟨h.settings,h.plain.1⟩ h.saved
    · have := room.stack
      simp only [val,List.length_append,List.length_singleton]
      omega
  · cases old : s.saved with
    | nil => simp only [changed,old] at e; exact (invalid_not e).elim
    | cons f saved =>
      simp only [changed,old] at e
      cases e
      have kept := h.saved
      rw [old] at kept
      generalize r : stack.val.reverse = bs at kept
      obtain _ | @⟨_,b,_,rest,first,kept⟩ := kept
      have val : stack.val = rest.reverse ++ [b] := by rw [← List.reverse_inj,r]; simp
      obtain ⟨⟨last,stack'⟩,eq,l1,l2⟩ := Straight.result (alloc.vec.Vec.pop_spec stack)
      simp only [val,List.getLast?_concat,List.dropLast_concat] at l1 l2
      subst l1
      let j := {i with as_needed := b.as_needed, copy_needed := b.copy_needed, whole_archive := b.whole_archive, link_static := b.link_static}
      refine ⟨j,stack',
        by simp [j,bald_args_state.scope.InputState.change_scope,bald_args_state.InputState.pop_state,eq],
        ⟨h.argv,first.settings,⟨first.plain,h.plain.2⟩,by simpa [l2] using kept,h.coff,h.lib,h.matched,h.depth,h.items⟩,
        ⟨less.inputs,?_,less.ordinal,less.depth⟩,rfl⟩
      have := room.stack
      simp only [val,List.length_append,List.length_singleton] at this
      simp only [l2]
      omega
  · simp only [changed,pure,Except.pure,Except.ok.injEq] at e
    subst e
    exact ⟨_,stack,rfl,⟨h.argv,by simp [h.settings],h.plain,h.saved,h.coff,h.lib,h.matched,h.depth,h.items⟩,
      ⟨less.inputs,less.stack,less.ordinal,less.depth⟩,rfl⟩
  · simp only [changed,pure,Except.pure,Except.ok.injEq] at e
    subst e
    exact ⟨_,stack,rfl,⟨h.argv,by simp [h.settings],h.plain,h.saved,h.coff,h.lib,h.matched,h.depth,h.items⟩,
      ⟨less.inputs,less.stack,less.ordinal,less.depth⟩,rfl⟩
  · cases l : s.lib <;> simp only [changed,l] at e
    · obtain ⟨g,eq,inputs,room⟩ := start_group h l room
      cases e
      exact ⟨_,stack,by simp [bald_args_state.scope.InputState.change_scope,eq],l ▸ inputs,room,rfl⟩
    · exact (invalid_not e).elim
  · cases l : s.lib <;> simp only [changed,l] at e
    · cases gs : s.groups with
      | nil => rw [gs] at e; exact (invalid_not e).elim
      | cons g outer =>
        obtain ⟨g',eq,inputs,room⟩ := end_group h l gs room
        rw [gs] at e
        cases e
        exact ⟨_,stack,by simp [bald_args_state.scope.InputState.change_scope,eq],l ▸ inputs,room,rfl⟩
    · exact (invalid_not e).elim
  · cases l : s.lib <;> simp only [changed,l] at e
    · by_cases alone : s.groups = []
      swap
      · rw [ite_eq_right nofun,ite_eq_left (by simpa using alone)] at e
        exact (invalid_not e).elim
      obtain ⟨g,eq,inputs,room⟩ := start_lib h l alone room
      rw [ite_eq_right nofun,ite_eq_right (by simp [alone])] at e
      cases e
      exact ⟨_,stack,by simp [bald_args_state.scope.InputState.change_scope,eq],inputs,room,rfl⟩
    · exact (invalid_not e).elim
  · cases gs : s.groups with
    | nil => simp only [changed,gs] at e; exact (invalid_not e).elim
    | cons g outer =>
      cases l : s.lib <;> simp only [changed,l,gs] at e
      · exact (invalid_not e).elim
      · obtain ⟨g',eq,inputs,room⟩ := end_lib h l gs room
        cases e
        exact ⟨_,stack,by simp [bald_args_state.scope.InputState.change_scope,eq],inputs,room,rfl⟩

end push
#print axioms change
#print axioms push_ok'
end CommandInputs
