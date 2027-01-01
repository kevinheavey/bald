import WasmChosen
import WasmNamed

/-! How archive resolution numbers the names of a file's symbols (`bald_wasm_archive_rounds::meet`). -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds ParseRun
namespace WasmMeet
open WasmNamed (Made Spells Interned intern_exact input_exact)
open WasmRows (seen undefined seenOf)
open WasmReorder (Syms symsOf)
set_option linter.unusedSectionVars false
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [bald_wasm_archive_rounds.Foreign σ] [bald_wasm_archive_rounds.Calls σ]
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

/-- What a definition does to the table of definitions, if a file's definitions get into one. -/
def Enters (mt : meet.Meeting) (m m' : meet.Known) (d : Bool) (id i : Std.Usize) : Prop :=
  if d = true then m'.slots = m.slots ∧ m'.learned.duplicate_definitions = m.learned.duplicate_definitions
  else ∃ dup, meet.enter m.slots id mt.objects mt.rules (mt.object,i) = ok (dup,m'.slots) ∧ m'.learned.duplicate_definitions = (m.learned.duplicate_definitions || dup)

/-- A name that is met says nothing about definitions. -/
theorem meet_exact {l l' : meet.Learned} {s : WasmWinner.Symbol} (run : meet.meet l s = ok l') : l'.duplicate_definitions = l.duplicate_definitions := by
  unfold meet.meet at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  rw [← same run]

/-- A reference gives the name its number and changes nothing else about numbers. -/
theorem reference_names {mt : meet.Meeting} {m m' : meet.Known} {s : WasmWinner.Symbol} {id} (made : Made m.names)
    (run : meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.reference mt m s = ok (.Ok id,m')) :
    Interned m.names s.«name» id m'.names ∧ m'.provided = m.provided ∧ m'.slots = m.slots ∧ m'.learned.duplicate_definitions = m.learned.duplicate_definitions := by
  unfold meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.reference at run
  obtain ⟨l,met,run⟩ := bind_ok.mp run
  have met := meet_exact met
  obtain ⟨⟨i,n⟩,gave,run⟩ := bind_ok.mp run
  have gave := intern_exact made gave
  suffices h : i = id ∧ m'.names = n ∧ m'.provided = m.provided ∧ m'.slots = m.slots ∧ m'.learned.duplicate_definitions = m.learned.duplicate_definitions by obtain ⟨rfl,e,e'⟩ := h; rw [e]; exact ⟨gave,e'⟩
  obtain ⟨b,_,run⟩ := bind_ok.mp run
  rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
  · obtain ⟨b1,_,run⟩ := bind_ok.mp run
    obtain ⟨⟨w,hs⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨hidden,_,run⟩ := bind_ok.mp run
    rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
      · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
        · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
        · cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
      · cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
  · obtain ⟨⟨r,is_⟩,_,run⟩ := bind_ok.mp run
    obtain ⟨cf,br,run⟩ := bind_ok.mp run
    rcases branched.mp br with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨v,_,run⟩ := bind_ok.mp run; cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
      · cases same run; exact ⟨rfl,rfl,rfl,rfl,met⟩
    · obtain ⟨r1,res,run⟩ := bind_ok.mp run
      cases same run
      exact (residual res).elim

/-- So does a definition, if the archive member's numbers are not used. -/
theorem definition_names {mt : meet.Meeting} {m m' : meet.Known} {s : WasmWinner.Symbol} {i d id} (made : Made m.names) (own : d = true ∨ mt.provided = none)
    (run : meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition mt m s i d = ok (.Ok id,m')) :
    Interned m.names s.«name» id m'.names ∧ m'.provided = m.provided ∧ Enters mt m m' d id i := by
  unfold meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition at run
  obtain ⟨l,met,run⟩ := bind_ok.mp run
  have met := meet_exact met
  rcases tested run with ⟨_,run⟩ | ⟨kept,run⟩
  · rename_i gone
    obtain ⟨⟨i,n⟩,gave,run⟩ := bind_ok.mp run
    cases same run
    exact ⟨input_exact made gave,rfl,by rw [Enters,ite_eq_left gone]; exact ⟨rfl,met⟩⟩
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
      obtain ⟨⟨_,_⟩,enter_,run⟩ := bind_ok.mp run
      cases same run
      exact ⟨gave,rfl,by rw [Enters,ite_eq_right kept]; exact ⟨_,enter_,by simp only [met]⟩⟩
    · obtain ⟨r1,res,run⟩ := bind_ok.mp run
      cases same run
      exact (residual res).elim

/-- Otherwise it gets the next one of the member's numbers. -/
theorem definition_offered {mt : meet.Meeting} {m m' : meet.Known} {s : WasmWinner.Symbol} {i id} {ids : Slice Std.Usize} (given : mt.provided = some ids)
    (run : meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition mt m s i false = ok (.Ok id,m')) :
    ids.val[m.provided.val]? = some id ∧ m'.names = m.names ∧ m'.provided.val = m.provided.val + 1 ∧ Enters mt m m' false id i := by
  unfold meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError.definition at run
  obtain ⟨l,met,run⟩ := bind_ok.mp run
  have met := meet_exact met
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
    have some_ : r = .Ok id ∧ m'.names = m.names ∧ m'.provided = c ∧ Enters mt m m' false id i := by
      rcases branched.mp br with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · obtain ⟨⟨_,_⟩,enter_,run⟩ := bind_ok.mp run
        cases same run
        exact ⟨rfl,rfl,rfl,by rw [Enters,ite_eq_right (by simp)]; exact ⟨_,enter_,by simp only [met]⟩⟩
      · obtain ⟨r1,res,run⟩ := bind_ok.mp run
        cases same run
        exact (residual res).elim
    obtain ⟨rfl,names_,count,entered⟩ := some_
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
    refine ⟨here,names_,?_,entered⟩
    rw [count]
    have lt := (List.getElem?_eq_some_iff.mp here).1
    first | exact plus next | exact wrapped next (m := Slice.len ids) (by rw [Slice.len_val]; exact lt)

/-! The table of definitions, while there is one. -/

/-- One call of `record_definition`. If the link is `clean`, no other definition had the name. -/
def Entered (clean : Prop) (os : Slice Object) (t : Nat → Option WasmWinner.Row) (c : WasmReorder.Call) (t' : Nat → Option WasmWinner.Row) : Prop :=
  WasmWinner.Records os t c t' ∧ (clean → WasmWinner.Counts os c.2 → t c.1 = none)

theorem Each.imp {α β : Type} {R Q : β → α → β → Prop} (weaker : ∀ b x c, R b x c → Q b x c) {b c l} (h : WasmWinner.Each R b l c) : WasmWinner.Each Q b l c := by
  induction h with
  | nil => exact .nil
  | cons one _ ih => exact .cons (weaker _ _ _ one) ih

/-- The definitions before symbol `k` that other files see, in their order, as they were recorded in the table. -/
def Filled (n : meet.Known) (mt : meet.Meeting) (o : Object) (m : meet.Known) (k : Nat) : Prop :=
  ∀ t', m.slots = some t' → ∃ t, n.slots = some t ∧ ∃ calls : List WasmReorder.Call, WasmWinner.Each (Entered (m.learned.duplicate_definitions = false) mt.objects) (WasmWinner.winnerOf t) calls (WasmWinner.winnerOf t') ∧
    (m.learned.duplicate_definitions = false → n.learned.duplicate_definitions = false) ∧ List.Forall₂ (fun (e : WasmWinner.Symbol × Nat) c => Spells m.names c.1 e.1.«name» ∧ c.2.1 = mt.object ∧ c.2.2.val = e.2)
      (((o.symbols.val.zipIdx).take k).filter fun e => seen e.1 && !undefined e.1) calls

theorem taken_more {o : Object} {k : Nat} {s} (h : o.symbols.val[k]? = some s) {p : WasmWinner.Symbol × Nat → Bool} :
    ((o.symbols.val.zipIdx).take (k+1)).filter p = ((o.symbols.val.zipIdx).take k).filter p ++ if p (s,k) = true then [(s,k)] else [] := by
  rw [List.take_add_one,List.getElem?_zipIdx,h]
  simp only [Option.map_some,Option.toList_some,Nat.zero_add,List.filter_append,List.filter_singleton]
  cases p (s,k) <;> rfl

/-- Other symbols leave the table alone. -/
theorem Filled.skip {n : meet.Known} {mt : meet.Meeting} {o : Object} {m m' : meet.Known} {k : Nat} (h : Filled n mt o m k) {s} (at_ : o.symbols.val[k]? = some s)
    (no : (seen s && !undefined s) = false) (kept : ∀ j y, Spells m.names j y → Spells m'.names j y) (slots : m'.slots = m.slots)
    (dup : m'.learned.duplicate_definitions = m.learned.duplicate_definitions) : Filled n mt o m' (k+1) := by
  intro t' e
  rw [slots] at e
  obtain ⟨t,a,calls,b,d,c⟩ := h t' e
  refine ⟨t,a,calls,by rw [dup]; exact b,by rw [dup]; exact d,?_⟩
  rw [taken_more at_]
  simp only [no,Bool.false_eq_true,ite_false,List.append_nil]
  exact c.imp fun _ _ ⟨x,y⟩ => ⟨kept _ _ x,y⟩

/-- A definition gets in, unless its COMDAT group is in an earlier file. -/
theorem Filled.enter {n : meet.Known} {mt : meet.Meeting} {o : Object} {m m' : meet.Known} {k : Nat} (h : Filled n mt o m k) {s} (at_ : o.symbols.val[k]? = some s)
    (yes : (seen s && !undefined s) = true) (kept : ∀ j y, Spells m.names j y → Spells m'.names j y) (native : WasmWinner.Native mt.rules)
    (ho : mt.objects.val[mt.object.val]? = some o) {d} (dis : bald_wasm_object.object.Object.discarded o s = ok d) {id i : Std.Usize} (i_ : i.val = k)
    (spells : Spells m'.names id.val s.«name») (run : Enters mt m m' d id i) : Filled n mt o m' (k+1) := by
  intro t' e
  suffices step : ∃ t1, m.slots = some t1 ∧ Entered (m'.learned.duplicate_definitions = false) mt.objects (WasmWinner.winnerOf t1) (id.val,(mt.object,i)) (WasmWinner.winnerOf t') ∧
      (m'.learned.duplicate_definitions = false → m.learned.duplicate_definitions = false) by
    obtain ⟨t1,e1,one,less⟩ := step
    obtain ⟨t,a,calls,b,d,c⟩ := h t1 e1
    refine ⟨t,a,calls ++ [(id.val,(mt.object,i))],(Each.imp (fun _ _ _ h => ⟨h.1,fun c => h.2 (less c)⟩) b).snoc one,fun c => d (less c),?_⟩
    rw [taken_more at_]
    simp only [yes,ite_true]
    exact List.rel_append (c.imp fun _ _ ⟨x,y⟩ => ⟨kept _ _ x,y⟩) (.cons ⟨spells,rfl,i_⟩ .nil)
  cases d with
  | true =>
    rw [Enters,ite_eq_left rfl] at run
    have gone : ¬WasmWinner.Counts mt.objects (mt.object,i) := by
      rintro ⟨o',s',ho',hs',dis'⟩
      rw [ho] at ho'; cases ho'
      simp only [i_,at_] at hs'; cases hs'
      rw [dis] at dis'
      cases same dis'
    exact ⟨t',by rw [← run.1]; exact e,⟨.inr ⟨gone,rfl⟩,fun _ c => absurd c gone⟩,by rw [run.2]; exact fun h => h⟩
  | false =>
    rw [Enters,ite_eq_right (by simp)] at run
    obtain ⟨dup,run,flag⟩ := run
    unfold meet.enter at run
    cases slots : m.slots with
    | none =>
      rw [slots] at run
      have := same run
      simp only [Prod.mk.injEq] at this
      rw [← this.2] at e; cases e
    | some t1 =>
      rw [slots] at run
      simp only at run
      obtain ⟨old,got,run⟩ := bind_ok.mp run
      obtain ⟨twice,asked,run⟩ := bind_ok.mp run
      obtain ⟨⟨r,t2⟩,record_,run⟩ := bind_ok.mp run
      obtain ⟨whole,whole_,run⟩ := bind_ok.mp run
      rcases tested run with ⟨clear,run⟩ | ⟨_,run⟩
      · have := same run
        simp only [Prod.mk.injEq] at this
        rw [← this.2] at e; cases e
        have empty_ : twice = false → WasmWinner.winnerOf t1 id.val = none := by
          rintro rfl
          have got : t1.val[id.val]? = old := by
            simpa [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,alloc.vec.Vec.val] using got
          unfold WasmWinner.winnerOf
          rw [got]
          cases old with
          | none => rfl
          | some o1 =>
            cases o1 with
            | none => rfl
            | some _ => cases same asked
        cases r with
        | Err _ => cases same whole_; cases clear
        | Ok u =>
          refine ⟨t1,rfl,⟨WasmWinner.records record_ native,fun c _ => empty_ ?_⟩,fun c => ?_⟩
          all_goals
            rw [flag,Bool.or_eq_false_iff,← this.1] at c
          · exact c.2
          · exact c.1
      · have := same run
        simp only [Prod.mk.injEq] at this
        rw [← this.2] at e; cases e

/-- **Bald's numbers stand for the names,** also if it takes those of the archive member, and definitions get into the table by them. -/
theorem fair (n : meet.Known) (mt : meet.Meeting) (o : Object) (native : WasmWinner.Native mt.rules) (ho : mt.objects.val[mt.object.val]? = some o) :
    WasmRows.Fair meet.Meeting.Insts.Bald_wasm_resolutionRowsNumbersAKnownError mt o Says (fun m k => Turn n.names mt o m k ∧ Filled n mt o m k) where
  wrap := Says.wrap
  skip := fun ⟨turn,filled⟩ at_ no => ⟨turn.next turn.made (fun _ _ h => h) rfl at_ fun _ => by rw [no]; simp,filled.skip at_ (by rw [no]; rfl) (fun _ _ h => h) rfl rfl⟩
  reference := fun {m k s id m'} ⟨turn,filled⟩ at_ un run => by
    obtain ⟨gave,same_,slots,dup⟩ := reference_names turn.made run
    exact ⟨⟨_,gave.number,rfl⟩,fun i z ⟨j,a,b⟩ => ⟨j,gave.kept _ _ a,b⟩,turn.next gave.made gave.kept same_ at_ fun _ => by simp [un],filled.skip at_ (by simp [un]) gave.kept slots dup⟩
  definition := fun {m k s i d id m'} ⟨turn,filled⟩ at_ un see dis i_ run => by
    cases given : mt.provided with
    | none =>
      obtain ⟨gave,same_,entered⟩ := definition_names turn.made (.inr given) run
      exact ⟨⟨_,gave.number,rfl⟩,fun i z ⟨j,a,b⟩ => ⟨j,gave.kept _ _ a,b⟩,turn.next gave.made gave.kept same_ at_ fun c => absurd given c,
        filled.enter at_ (by simp [un,see]) gave.kept native ho dis i_ gave.number entered⟩
    | some ids =>
      obtain ⟨no,left_⟩ := turn.offered ids given
      have : d = false := same (dis.symm.trans (WasmChosen.nothing_discarded no))
      subst this
      obtain ⟨here,names_,next,entered⟩ := definition_offered given run
      rw [from_step at_,ite_eq_left (by simp [un,see])] at left_
      obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp here
      rw [List.drop_eq_getElem_cons lt,e] at left_
      cases left_ with | cons one rest =>
      have spells : Spells m'.names id.val s.«name» := by rw [names_]; exact one
      refine ⟨⟨_,spells,rfl⟩,fun i z h => by unfold Says; rw [names_]; exact h,⟨by rw [names_]; exact turn.made,by rw [names_]; exact turn.old,fun ids' given' => ?_⟩,
        filled.enter at_ (by simp [un,see]) (fun _ _ h => by rw [names_]; exact h) native ho dis i_ spells entered⟩
      rw [given] at given'; cases given'
      exact ⟨no,by rw [names_,next]; exact rest⟩

/-- The rows of a file say in which order its definitions got in. -/
theorem same_calls {n : bald_wasm_names.names.Names} (made : Made n) {m' : meet.Known} (names_ : m'.names = n) {o : Object} {f : Std.Usize} {l : List WasmReorder.Sym}
    {es : List (WasmWinner.Symbol × Nat)} (rows : List.Forall₂ (WasmRows.Row (fun m : meet.Known => Spells m.names) m' o) l es) : ∀ {calls : List WasmReorder.Call},
    List.Forall₂ (fun (e : WasmWinner.Symbol × Nat) (c : WasmReorder.Call) => Spells n c.1 e.1.«name» ∧ c.2.1 = f ∧ c.2.2.val = e.2) (es.filter fun e => !undefined e.1) calls →
    calls.map WasmReorder.plain = l.filterMap (WasmReorder.callOf f.val) := by
  subst names_
  induction rows with
  | nil => intro calls h; cases h; rfl
  | @cons x e l es row _ ih =>
    intro calls h
    have def_ := row.definition
    rw [List.filter_cons] at h
    split at h
    · rename_i yes
      cases h with | cons one rest =>
      rename_i c calls
      rw [List.map_cons,ih rest,List.filterMap_cons]
      have : WasmReorder.callOf f.val x = some (WasmReorder.plain c) := by
        unfold WasmReorder.callOf WasmReorder.plain WasmWinner.row
        rw [ite_eq_left (by rw [def_]; exact yes),made.distinct _ _ _ row.number one.1,row.index,one.2.1,one.2.2]
      rw [this]
    · rename_i no
      rw [ih h,List.filterMap_cons]
      have : WasmReorder.callOf f.val x = none := by
        unfold WasmReorder.callOf
        rw [ite_eq_right (by rw [def_]; exact no)]
      rw [this]

/-- **What is recorded of a file** says for each symbol that others see which name it has, by its number. Numbers stay below 2^32 in practice.
The numbers that earlier files got stay right, and the names keep them. -/
theorem met_exact {t t' : Syms} {mt : meet.Meeting} {m m' : meet.Known} (run : meet.record t mt m = ok (.Ok (),m',t')) {o : Object}
    (ho : mt.objects.val[mt.object.val]? = some o) (native : WasmWinner.Native mt.rules) (sound : ∀ g : Nat, g ≠ mt.object.val → (WasmRows.rangeOf t g).2.val ≤ t.symbols.val.length)
    (room : t.symbols.val.length + o.symbols.val.length < 2^32) (made : Made m.names) (few : m'.names.values.val.length ≤ 2^32)
    (offered : ∀ ids, mt.provided = some ids → o.comdats.val = [] ∧
      List.Forall₂ (fun z (i : Std.Usize) => Spells m.names i.val z) (definedFrom o 0) ids.val) :
    List.Forall₂ (WasmRows.Row (fun m : meet.Known => Spells m.names) m' o) (symsOf t' mt.object.val) (seenOf o) ∧
      (∀ g : Nat, g ≠ mt.object.val → symsOf t' g = symsOf t g) ∧ Made m'.names ∧ (∀ i z, Spells m.names i z → Spells m'.names i z) ∧
      (∀ g : Nat, (WasmRows.rangeOf t' g).2.val ≤ t'.symbols.val.length) ∧
      ∀ w', m'.slots = some w' → ∃ w, m.slots = some w ∧ ∃ calls : List WasmReorder.Call, WasmWinner.Each (Entered (m'.learned.duplicate_definitions = false) mt.objects) (WasmWinner.winnerOf w) calls (WasmWinner.winnerOf w') ∧
        (m'.learned.duplicate_definitions = false → m.learned.duplicate_definitions = false) ∧ calls.map WasmReorder.plain = (symsOf t' mt.object.val).filterMap (WasmReorder.callOf mt.object.val) := by
  unfold meet.record at run
  have small : ∀ {i z}, Spells m'.names i z → i < 2^32 := fun ⟨_,h,_⟩ => Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h).1 few
  obtain ⟨rows,others,later,sound',turn,filled⟩ := WasmRows.rows_exact run sound (fair m mt o native ho)
    ⟨⟨made,fun _ _ h => h,fun ids e => by simpa using offered ids e⟩,fun t' e => ⟨t',e,[],.nil,fun h => h,by simp⟩⟩ ho room
  have rows : List.Forall₂ (WasmRows.Row (fun m : meet.Known => Spells m.names) m' o) (symsOf t' mt.object.val) (seenOf o) := rows.imp fun x e row => by
    obtain ⟨j,a,b⟩ := row.number
    have lt : x.id.val < 2^32 := x.id.hBounds
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (small a)] at b
    exact ⟨by rw [b]; exact a,row.index,row.definition,row.weak,row.grouped⟩
  refine ⟨rows,others,turn.made,turn.old,sound',fun w' e => ?_⟩
  obtain ⟨w,a,calls,b,d,c⟩ := filled w' e
  refine ⟨w,a,calls,b,d,same_calls turn.made rfl rows ?_⟩
  rw [List.take_of_length_le (by simp)] at c
  unfold seenOf
  rw [List.filter_filter]
  refine cast ?_ c
  congr 2
  funext e
  exact Bool.and_comm _ _

#print axioms fair
#print axioms met_exact
end WasmMeet
