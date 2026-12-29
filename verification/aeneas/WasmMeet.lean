import WasmChosen
import WasmNamed

/-! How archive resolution numbers the names of a file's symbols (`bald_wasm_archive_resolve::meet`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_resolve ParseRun
namespace WasmMeet
open WasmNamed (Made Spells Interned intern_exact input_exact)
open WasmRows (seen undefined seenOf)
open WasmReorder (Syms symsOf)
set_option linter.unusedSectionVars false
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [bald_wasm_archive_resolve.Foreign σ] [bald_wasm_archive_resolve.Calls σ]
abbrev Object := WasmWinner.Object

/-- The names that symbols from `k` on define for other files. -/
def definedFrom (o : Object) (k : Nat) : List Str := ((o.symbols.val.drop k).filter fun s => !undefined s && seen s).map (·.«name»)

/-- Before symbol `k`. If the names of the file's archive member have their numbers already, those that are left stand for the definitions
that are left. That is only used for objects without COMDAT groups. -/
structure Turn (n : bald_wasm_names.names.Names) (mt : meet.Meeting) (o : Object) (m : meet.Known) (k : Nat) : Prop where
  made : Made m.names
  /-- Numbers from before the file, in `n`, stay. -/
  old : ∀ j y, Spells n j y → Spells m.names j y
  offered : ∀ ids, mt.provided = some ids → o.comdats.val = [] ∧
    List.Forall₂ (fun z (i : Std.Usize) => Spells m.names i.val z) (definedFrom o k) (ids.val.drop m.provided.val)

/-- Number `i`, as far as a row has room for it, stands for a name. -/
def Says (m : meet.Known) (i : Nat) (z : Str) : Prop := ∃ j, Spells m.names j z ∧ i % 2^32 = j % 2^32

theorem Says.wrap {m i z} (h : Says m i z) : Says m (i % 2^32) z := by
  obtain ⟨j,a,b⟩ := h
  exact ⟨j,a,by rw [Nat.mod_mod]; exact b⟩

theorem from_step {o : Object} {k : Nat} {s} (h : o.symbols.val[k]? = some s) :
    definedFrom o k = if (!undefined s && seen s) = true then s.«name» :: definedFrom o (k+1) else definedFrom o (k+1) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp h
  unfold definedFrom
  rw [List.drop_eq_getElem_cons lt,List.filter_cons]
  split <;> rfl

/-- The numbering went on: names keep their numbers, and the turn of the next symbol comes. -/
theorem Turn.next {n : bald_wasm_names.names.Names} {mt : meet.Meeting} {o : Object} {m m' : meet.Known} {k : Nat} (h : Turn n mt o m k) (made : Made m'.names)
    (kept : ∀ j y, Spells m.names j y → Spells m'.names j y) (same_ : m'.provided = m.provided) {s} (at_ : o.symbols.val[k]? = some s)
    (other : mt.provided ≠ none → (!undefined s && seen s) = false) : Turn n mt o m' (k+1) := by
  refine ⟨made,fun j y x => kept j y (h.old j y x),fun ids e => ?_⟩
  obtain ⟨a,b⟩ := h.offered ids e
  rw [from_step at_,other (by rw [e]; simp)] at b
  exact ⟨a,by rw [same_]; exact b.imp fun _ _ h => kept _ _ h⟩

/-- A reference gives the name its number and changes nothing else about numbers. -/
theorem reference_names {mt : meet.Meeting} {m m' : meet.Known} {s : WasmWinner.Symbol} {id} (made : Made m.names)
    (run : meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.reference mt m s = ok (.Ok id,m')) :
    Interned m.names s.«name» id m'.names ∧ m'.provided = m.provided := by
  unfold meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.reference at run
  obtain ⟨l,_,run⟩ := bind_ok.mp run
  obtain ⟨⟨i,n⟩,gave,run⟩ := bind_ok.mp run
  have gave := intern_exact made gave
  suffices h : i = id ∧ m'.names = n ∧ m'.provided = m.provided by obtain ⟨rfl,e,e'⟩ := h; rw [e]; exact ⟨gave,e'⟩
  obtain ⟨b,_,run⟩ := bind_ok.mp run
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · obtain ⟨b1,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨w,hs⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨hidden,_,run⟩ := bind_ok.mp run
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl⟩
      · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl⟩
        · cases same run; exact ⟨rfl,rfl,rfl⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl⟩
      · cases same run; exact ⟨rfl,rfl,rfl⟩
  · obtain ⟨⟨r,is_⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨cf,br,run⟩ := bind_ok.mp run
    rcases branched.mp br with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl⟩
      · cases same run; exact ⟨rfl,rfl,rfl⟩
    · obtain ⟨r1,res,run⟩ := bind_ok.mp run
      cases same run
      exact (residual res).elim

/-- So does a definition, if the archive member's numbers are not used. -/
theorem definition_names {mt : meet.Meeting} {m m' : meet.Known} {s : WasmWinner.Symbol} {i d id} (made : Made m.names) (own : d = true ∨ mt.provided = none)
    (run : meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition mt m s i d = ok (.Ok id,m')) :
    Interned m.names s.«name» id m'.names ∧ m'.provided = m.provided := by
  unfold meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition at run
  obtain ⟨l,_,run⟩ := bind_ok.mp run
  rcases tested run with ⟨_,run⟩ | ⟨kept,run⟩
  · obtain ⟨⟨i,n⟩,gave,run⟩ := bind_ok.mp run
    cases same run
    exact ⟨input_exact made gave,rfl⟩
  · have none_ := own.resolve_left kept
    split at run
    case h_2 ids given => rw [none_] at given; cases given
    obtain ⟨⟨i,n⟩,gave,run⟩ := bind_ok.mp run
    have gave := input_exact made gave
    obtain ⟨_,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨n1,b⟩,order,run⟩ := bind_ok.mp run
    have same_ : n1 = n := by
      rcases tested order with ⟨_,order⟩ | ⟨_,order⟩
      · exact (congrArg Prod.fst (same order)).symm
      · rcases tested order with ⟨_,order⟩ | ⟨_,order⟩
        · obtain ⟨_,_,order⟩ := bind_ok.mp order; exact (congrArg Prod.fst (same order)).symm
        · exact (congrArg Prod.fst (same order)).symm
    rw [same_] at run
    obtain ⟨⟨r,state⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨cf,br,run⟩ := bind_ok.mp run
    rcases branched.mp br with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
      obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
      cases same run
      exact ⟨gave,rfl⟩
    · obtain ⟨r1,res,run⟩ := bind_ok.mp run
      cases same run
      exact (residual res).elim

/-- Otherwise it gets the next one of the member's numbers. -/
theorem definition_offered {mt : meet.Meeting} {m m' : meet.Known} {s : WasmWinner.Symbol} {i id} {ids : Slice Std.Usize} (given : mt.provided = some ids)
    (run : meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition mt m s i false = ok (.Ok id,m')) :
    ids.val[m.provided.val]? = some id ∧ m'.names = m.names ∧ m'.provided.val = m.provided.val + 1 := by
  unfold meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition at run
  obtain ⟨l,_,run⟩ := bind_ok.mp run
  rcases tested run with ⟨no,run⟩ | ⟨_,run⟩
  · cases no
  split at run
  case h_1 none_ => rw [given] at none_; cases none_
  case h_2 ids' given' =>
    rw [given] at given'; cases given'
    obtain ⟨o,got,run⟩ := bind_ok.mp run
    obtain ⟨o',copy,run⟩ := bind_ok.mp run
    obtain ⟨c,next,run⟩ := bind_ok.mp run
    obtain ⟨r,found,run⟩ := bind_ok.mp run
    obtain ⟨cf,br,run⟩ := bind_ok.mp run
    have some_ : r = .Ok id ∧ m'.names = m.names ∧ m'.provided = c := by
      rcases branched.mp br with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · obtain ⟨⟨_,_⟩,_,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨rfl,rfl,rfl⟩
      · obtain ⟨r1,res,run⟩ := bind_ok.mp run
        cases same run
        exact (residual res).elim
    obtain ⟨rfl,names_,count⟩ := some_
    have copy : o = o' := same copy
    have found : o' = some id := by
      unfold core.option.Option.ok_or_else at found
      split at found
      · rename_i a; have := same found; simp only [core.result.Result.Ok.injEq] at this; rw [this]
      · obtain ⟨_,_,found⟩ := bind_ok.mp found; cases same found
    have here : ids.val[m.provided.val]? = some id := by
      rw [copy,found] at got
      simp only [core.slice.Slice.get,core.slice.index.Usize.get] at got
      exact same got
    refine ⟨here,names_,?_⟩
    rw [count]
    have lt := (List.getElem?_eq_some_iff.mp here).1
    first | exact plus next | exact wrapped next (m := Slice.len ids) (by rw [Slice.len_val]; exact lt)

/-- **Bald's numbers stand for the names,** also if it takes those of the archive member. -/
theorem fair (n : bald_wasm_names.names.Names) (mt : meet.Meeting) (o : Object) : WasmRows.Fair meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError mt o Says (Turn n mt o) where
  wrap := Says.wrap
  skip := fun turn at_ no => turn.next turn.made (fun _ _ h => h) rfl at_ fun _ => by rw [no]; simp
  reference := fun {m k s id m'} turn at_ un run => by
    obtain ⟨gave,same_⟩ := reference_names turn.made run
    exact ⟨⟨_,gave.number,rfl⟩,fun i z ⟨j,a,b⟩ => ⟨j,gave.kept _ _ a,b⟩,turn.next gave.made gave.kept same_ at_ fun _ => by simp [un]⟩
  definition := fun {m k s i d id m'} turn at_ un see dis run => by
    cases given : mt.provided with
    | none =>
      obtain ⟨gave,same_⟩ := definition_names turn.made (.inr given) run
      exact ⟨⟨_,gave.number,rfl⟩,fun i z ⟨j,a,b⟩ => ⟨j,gave.kept _ _ a,b⟩,turn.next gave.made gave.kept same_ at_ fun c => absurd given c⟩
    | some ids =>
      obtain ⟨no,left_⟩ := turn.offered ids given
      have : d = false := same (dis.symm.trans (WasmChosen.nothing_discarded no))
      subst this
      obtain ⟨here,names_,next⟩ := definition_offered given run
      rw [from_step at_,ite_eq_left (by simp [un,see])] at left_
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp here
      rw [List.drop_eq_getElem_cons lt,e] at left_
      cases left_ with | cons one rest =>
      refine ⟨⟨_,by rw [names_]; exact one,rfl⟩,fun i z h => by unfold Says; rw [names_]; exact h,by rw [names_]; exact turn.made,by rw [names_]; exact turn.old,fun ids' given' => ?_⟩
      rw [given] at given'; cases given'
      exact ⟨no,by rw [names_,next]; exact rest⟩

/-- **What is recorded of a file** says for each symbol that others see which name it has, by its number. Numbers stay below 2^32 in practice.
The numbers that earlier files got stay right, and the names keep them. -/
theorem met_exact {t t' : Syms} {mt : meet.Meeting} {m m' : meet.Known} (run : meet.record t mt m = ok (.Ok (),m',t')) {o : Object}
    (ho : mt.objects.val[mt.object.val]? = some o) (sound : ∀ g : Nat, g ≠ mt.object.val → (WasmRows.rangeOf t g).2.val ≤ t.symbols.val.length)
    (room : t.symbols.val.length + o.symbols.val.length < 2^32) (made : Made m.names) (few : m'.names.values.val.length ≤ 2^32)
    (offered : ∀ ids, mt.provided = some ids → o.comdats.val = [] ∧
      List.Forall₂ (fun z (i : Std.Usize) => Spells m.names i.val z) (definedFrom o 0) ids.val) :
    List.Forall₂ (WasmRows.Row (fun m : meet.Known => Spells m.names) m' o) (symsOf t' mt.object.val) (seenOf o) ∧
      (∀ g : Nat, g ≠ mt.object.val → symsOf t' g = symsOf t g) ∧ Made m'.names ∧ (∀ i z, Spells m.names i z → Spells m'.names i z) ∧
      ∀ g : Nat, (WasmRows.rangeOf t' g).2.val ≤ t'.symbols.val.length := by
  unfold meet.record at run
  have small : ∀ {i z}, Spells m'.names i z → i < 2^32 := fun ⟨_,h,_⟩ => Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 few
  obtain ⟨rows,others,later,sound',k,turn⟩ := WasmRows.rows_exact run sound (fair m.names mt o) ⟨made,fun _ _ h => h,fun ids e => by simpa using offered ids e⟩ ho room
  refine ⟨rows.imp fun x e row => ?_,others,turn.made,turn.old,sound'⟩
  · obtain ⟨j,a,b⟩ := row.number
    have lt : x.id.val < 2^32 := x.id.hBounds
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (small a)] at b
    exact ⟨by rw [b]; exact a,row.index,row.definition,row.weak,row.grouped⟩

#print axioms fair
#print axioms met_exact
end WasmMeet
