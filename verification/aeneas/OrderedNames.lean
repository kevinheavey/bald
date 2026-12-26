import AssignedNames
import LinkReserved

/-! What becomes of each name after all steps that follow the objects: GNU ld's default bounds, --defsym, -u, and the
binding of names that nothing defines. The steps for scripts, libraries, versions and aliases have nothing to do in the
links that this is about. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_assign
open bald_resolve_types (Global Definition)
open bald_resolve_names (NameIndex)
open NameBytes (bytes literal)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ]
variable {look : NameIndex (σ := σ) → List Nat → Option Nat} {spell : bald_global_name.ShortBytes (σ := σ) → List Nat} {keys : bald_input_name.NameHashKeys (σ := σ)}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  by_cases room : (decide (v.val.length + 1 ≤ U32.max) || decide (v.val.length + 1 ≤ Usize.max)) = true
  · rw [dite_eq_left room] at h
    rw [← equal h]; simp
  · rw [dite_eq_right room] at h
    simp at h

private abbrev number (id : bald_input_types.GlobalId) : Nat := (show Std.U32 from id).val

/-- The number that a bound gets is the one of its name. -/
private theorem numbered (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))}
    {n : Slice Std.U8} {id} (few : gs.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : assign_bound shards gs keys n = ok (id,gs',shards')) : look shards' (bytes n) = some (number id) := by
  obtain ⟨⟨id1,gs1,sh1⟩,step,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨i,_,ran⟩ := unbind ran
  obtain ⟨⟨g,back⟩,_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨g1,_,ran⟩ := unbind ran
  cases equal ran
  exact (interned finds few tabled step).2.1

private theorem bounds_numbered (finds : Finds look spell keys) {shards shards' : NameIndex (σ := σ)} {gs gs' : alloc.vec.Vec (Global (σ := σ))}
    {a b c : Slice Std.U8} {ids'} (few : gs.val.length + 3 < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : assign_image_bounds shards gs keys (a,b,c) (alloc.vec.Vec.new _) = ok (gs',shards',ids')) :
    ids'.val.map (fun id => some (number id)) = [bytes a,bytes b,bytes c].map (look shards') := by
  simp only [assign_image_bounds] at ran
  obtain ⟨⟨i1,gs1,sh1⟩,one,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨v1,p1,ran⟩ := unbind ran
  obtain ⟨⟨i2,gs2,sh2⟩,two,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨v2,p2,ran⟩ := unbind ran
  obtain ⟨⟨i3,gs3,sh3⟩,three,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨v3,p3,ran⟩ := unbind ran
  cases equal ran
  have h1 := bound_exact finds (by omega) tabled one
  have s1 := h1.size
  have h2 := bound_exact finds (by omega) h1.tabled two
  have s2 := h2.size
  have h3 := bound_exact finds (by omega) h2.tabled three
  have n1 := h3.numbers _ _ (h2.numbers _ _ (numbered finds (by omega) tabled one))
  have n2 := h3.numbers _ _ (numbered finds (by omega) h1.tabled two)
  have n3 := numbered finds (by omega) h2.tabled three
  rw [pushed p3,pushed p2,pushed p1]
  simp [alloc.vec.Vec.new,n1,n2,n3]

/-- The linker's own definition in place of any other. -/
private def own (g : Global (σ := σ)) : Global (σ := σ) := {g with «def» := .LinkerDefined, rank := 3#u8}

omit [Calls σ] in
private theorem define_step {gs gs' : Slice (Global (σ := σ))} {id} (ran : define_at gs id = ok gs') :
    gs'.val = gs.val.modify (number id) own := by
  obtain ⟨i,num,ran⟩ := unbind ran
  obtain ⟨⟨g,back⟩,read,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨g1,made,final⟩ := unbind ran
  have wide : i.val = number id := by
    simp only [bald_input_types.GlobalId.index] at num
    rw [← equal num]; simp
  have made : g1 = own g := by
    simp only [define_by_linker,bald_resolve_types.RANK_STRONG] at made
    exact (equal made).symm
  by_cases inside : i.val < gs.val.length
  · obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (Slice.index_mut_usize_spec gs i inside)
    cases equal (read.symm.trans run)
    rw [← equal final,made,← wide]
    apply List.ext_getElem? ; intro j
    simp only [Slice.set_val_eq,List.getElem?_set,List.getElem?_modify]
    by_cases e : i.val = j
    · subst e; simp [inside]
    · simp [e]
  · simp [Slice.index_mut_usize,Slice.index_usize,inside] at read

omit [Calls σ] in
private theorem define_loop (ids : Slice bald_input_types.GlobalId) : ∀ (xs : List bald_input_types.GlobalId) (i : Nat)
    (gs gs' : Slice (Global (σ := σ))), ids.val.drop i = xs → define_all_loop ⟨ids,i⟩ gs = ok gs' →
    gs'.val.length = gs.val.length ∧ ∀ (j : Nat) g, gs.val[j]? = some g → gs'.val[j]? = some (if j ∈ xs.map number then own g else g) := by
  intro xs
  induction xs with
  | nil =>
    intro i gs gs' rest ran
    rw [define_all_loop,LoopRounds.last (y := gs) (by simp [define_all_loop.body,LoopRounds.noItem _ i rest])] at ran
    cases equal ran; exact ⟨rfl,by simp⟩
  | cons x xs hyp =>
    intro i gs gs' rest ran
    obtain ⟨next,rest',_⟩ := LoopRounds.item ids i x xs rest
    rw [define_all_loop,loop.eq_1] at ran
    simp only [define_all_loop.body,next,bind_ok] at ran
    obtain ⟨r,body,ran⟩ := unbind ran
    obtain ⟨mid,one,body⟩ := unbind body
    rw [← equal body] at ran
    have one := define_step one
    obtain ⟨size,all⟩ := hyp (i+1) mid gs' rest' ran
    refine ⟨by rw [size,one]; simp,fun j g at_ => ?_⟩
    have here : mid.val[j]? = some (if number x = j then own g else g) := by
      rw [one,List.getElem?_modify,at_]; split <;> simp_all
    rw [all j _ here]
    simp only [List.map_cons,List.mem_cons]
    by_cases e : number x = j
    · subst e; by_cases m : number x ∈ xs.map number <;> simp [m,own]
    · have e' : ¬ j = number x := fun h => e h.symm
      simp [e,e']

/-- The steps for scripts, libraries, versions and aliases leave the names alone. -/
structure Idle {O : Type} (inst : order.Others (σ := σ) O) : Prop where
  target : ∀ {s sh gs ids r}, inst.target_bounds s sh gs ids = ok r → r.2.1 = gs ∧ r.1 = sh ∧ r.2.2.2 = ids
  numbers : ∀ {s a sh gs v r}, inst.before_numbers s a sh gs v = ok r → r.2.2.1 = gs ∧ r.2.1 = sh
  forced : ∀ {s a sh gs v r}, inst.before_forced s a sh gs v = ok r → r.2.2.1 = gs ∧ r.2.1 = sh
  after : ∀ {s a sh gs v r}, inst.after_forced s a sh gs v = ok r → r.2.2.1 = gs ∧ r.2.1 = sh
  aliases : ∀ {s sh gs v ids r}, inst.alias s sh gs v ids = ok r → r.2.1 = gs ∧ r.1 = sh

/-- What the binding of undefined names does to one global. `may` are the names that the linker can define itself, and
`must` are those that it surely does.
`all_exact` in UndefinedNames.lean proves this of `bind_all`. -/
structure Left (spell : bald_global_name.ShortBytes (σ := σ) → List Nat) (may must : List Nat → Prop) (g g' : Global (σ := σ)) : Prop where
  «name» : spell g'.name = spell g.name
  rank : g'.rank = g.rank
  defined : g.rank ≠ 0#u8 → g'.def = g.def
  «def» : g'.def = g.def ∨ g'.def = .LinkerDefined ∧ may (spell g.name) ∨ g'.def = .DeferredUndef
  sure : g.rank = 0#u8 → must (spell g.name) → g'.def = .LinkerDefined

def Binds {O : Type} (inst : order.Others (σ := σ) O) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat) (may must : List Nat → Prop) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r → r.1 = sh ∧ r.2.1.val.length = gs.val.length ∧
    ∀ (i : Nat) g, gs.val[i]? = some g → ∃ g', r.2.1.val[i]? = some g' ∧ Left spell may must g g'

/-- The step for undefined names forgets no strong reference. -/
def Keeps {O : Type} (inst : order.Others (σ := σ) O) : Prop :=
  ∀ {s sh gs v r}, inst.bind s sh gs v = ok r → ∀ (i : Nat) g g', gs.val[i]? = some g → r.2.1.val[i]? = some g' → g.strong ≠ 0#u32 → g'.strong ≠ 0#u32

/-- GNU ld's default bounds. -/
def Three (n : List Nat) : Prop := n ∈ ["_edata","__bss_start","_end"].map LinkReserved.ascii

/-- The definition that a name has in the end. -/
structure Settled (look : NameIndex (σ := σ) → List Nat → Option Nat) (spell : bald_global_name.ShortBytes (σ := σ) → List Nat)
    (may must : List Nat → Prop) (bounds : Bool) (xs : List (List Nat × Std.U64)) (shards : NameIndex (σ := σ)) (gs : List (Global (σ := σ)))
    (shards' : NameIndex (σ := σ)) (gs' : List (Global (σ := σ))) : Prop where
  tabled : Tabled look spell shards' gs'
  numbers : ∀ m i, look shards m = some i → look shards' m = some i
  /-- GNU ld's bounds win over everything. -/
  own : bounds = true → ∀ n, Three n → ∃ g, At look shards' gs' n = some g ∧ g.def = .LinkerDefined ∧ g.rank = 3#u8
  /-- Then the last --defsym counts. -/
  defsym : ∀ n v, (bounds = true → ¬ Three n) → latest xs n = some v → ∃ g, At look shards' gs' n = some g ∧ Valued v g
  /-- Then the definition of an object. -/
  object : ∀ n g, (bounds = true → ¬ Three n) → latest xs n = none → At look shards gs n = some g → g.rank ≠ 0#u8 →
    ∃ g', At look shards' gs' n = some g' ∧ g'.def = g.def ∧ g'.rank = g.rank
  /-- Any other name has no definition, except for those that the linker makes itself. -/
  rest : ∀ n g', (bounds = true → ¬ Three n) → latest xs n = none → (∀ g, At look shards gs n = some g → g.rank = 0#u8) →
    At look shards' gs' n = some g' → g'.rank = 0#u8 ∧
      ((∃ g, At look shards gs n = some g ∧ g'.def = g.def) ∨ g'.def = .WeakUndef ∨ g'.def = .LinkerDefined ∧ may n ∨ g'.def = .DeferredUndef)
  /-- And those it surely makes. -/
  sure : ∀ n g', (bounds = true → ¬ Three n) → latest xs n = none → (∀ g, At look shards gs n = some g → g.rank = 0#u8) →
    At look shards' gs' n = some g' → must n → g'.def = .LinkerDefined

omit [Calls σ] in
private theorem at_split {shards : NameIndex (σ := σ)} {gs : List (Global (σ := σ))} {n g} (h : At look shards gs n = some g) :
    ∃ i, look shards n = some i ∧ gs[i]? = some g := by
  unfold At at h
  cases l : look shards n with
  | none => rw [l] at h; simp at h
  | some i => rw [l] at h; exact ⟨i,rfl,h⟩

omit [Calls σ] in
private theorem at_join {shards : NameIndex (σ := σ)} {gs : List (Global (σ := σ))} {n i g} (l : look shards n = some i) (h : gs[i]? = some g) :
    At look shards gs n = some g := by
  rw [At,l]; exact h

omit [Calls σ] in
/-- A step that changes no name and no number keeps the table. -/
private theorem retabled {shards : NameIndex (σ := σ)} {gs gs' : List (Global (σ := σ))} (tabled : Tabled look spell shards gs)
    (size : gs'.length = gs.length) (names : ∀ (i : Nat) g, gs[i]? = some g → ∃ g', gs'[i]? = some g' ∧ spell g'.name = spell g.name) :
    Tabled look spell shards gs' := by
  intro n i
  rw [tabled n i]
  constructor
  · rintro ⟨g,at_,named⟩
    obtain ⟨g',at',e⟩ := names i g at_
    exact ⟨g',at',by rw [e]; exact named⟩
  · rintro ⟨g',at',named⟩
    have inside : i < gs.length := by rw [← size]; exact (List.getElem?_eq_some_iff.mp at').1
    obtain ⟨x,xat,e⟩ := names i _ (List.getElem?_eq_getElem inside)
    rw [at'] at xat; cases xat
    exact ⟨_,List.getElem?_eq_getElem inside,by rw [← e]; exact named⟩

/-- The first step takes GNU ld's bounds from the inputs, if it is asked to. -/
private theorem taken (finds : Finds look spell keys) {O : Type} {inst : order.Others (σ := σ) O} (idle : Idle inst)
    {shards sh1 : NameIndex (σ := σ)} {gs gs1 : alloc.vec.Vec (Global (σ := σ))} {wanted s ids s1} (few : gs.val.length + 3 < 2^32)
    (tabled : Tabled look spell shards gs.val) (ran : order.take_bounds inst shards gs keys wanted s = ok (ids,sh1,gs1,s1)) :
    ∃ names : List (List Nat), names.length ≤ 3 ∧ (∀ n, n ∈ names ↔ wanted = true ∧ Three n) ∧
      Next look spell shards gs.val names sh1 gs1.val ∧ ids.val.map (fun id => some (number id)) = names.map (look sh1) := by
  unfold order.take_bounds at ran
  cases wanted with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    cases equal ran
    exact ⟨[],by simp,by simp,Next.start tabled,by simp [alloc.vec.Vec.new]⟩
  | true =>
    simp only [ite_true] at ran
    obtain ⟨⟨gs2,sh2,ids2⟩,first,ran⟩ := unbind ran
    simp only [uncurry] at ran
    obtain ⟨⟨sh3,gs3,s3,ids3⟩,other,ran⟩ := unbind ran
    simp only [uncurry] at ran
    cases equal ran
    obtain ⟨e1,e2,e3⟩ := idle.target other
    simp only at e1 e2 e3
    subst e1 e2 e3
    have spelled : [bytes DATA_END,bytes BSS_START,bytes IMAGE_END] = ["_edata","__bss_start","_end"].map LinkReserved.ascii := by
      simp only [DATA_END,BSS_START,IMAGE_END]; decide
    refine ⟨[bytes DATA_END,bytes BSS_START,bytes IMAGE_END],by simp,fun n => by rw [spelled,Three]; simp,?_,bounds_numbered finds few tabled first⟩
    exact (bounds_exact finds few tabled (by simp only [DATA_END,BSS_START,IMAGE_END]; decide) first).1

/-- The final definition of every name, whatever the inputs define. Each name of `-u` is in the table. A strong reference stays. -/
theorem settled (finds : Finds look spell keys) {O : Type} {inst : order.Others (σ := σ) O} (idle : Idle inst) {may must} (binds : Binds inst spell may must)
    {plan : order.Plan} {arena shards values s r} {gs : alloc.vec.Vec (Global (σ := σ))}
    (few : gs.val.length + 3 + plan.numbers.val.length + plan.forced.val.length < 2^32) (tabled : Tabled look spell shards gs.val)
    (ran : order.settle inst arena shards gs values keys plan s = ok r) :
    Settled look spell may must plan.bounds (rows plan.numbers.val) shards gs.val r.2.1 r.2.2.1.val ∧
      (∀ n ∈ plan.forced.val.map written, ∃ g, At look r.2.1 r.2.2.1.val n = some g) ∧
      (Keeps inst → ∀ n g g', (plan.bounds = true → ¬ Three n) → latest (rows plan.numbers.val) n = none → At look shards gs.val n = some g → g.strong ≠ 0#u32 →
        At look r.2.1 r.2.2.1.val n = some g' → g'.strong ≠ 0#u32) := by
  unfold order.settle at ran
  obtain ⟨⟨ids,sh1,gs1,s1⟩,take,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a2,sh2,gs2,s2,v2⟩,before,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a3,gs3,sh3,v3⟩,numbers_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a4,sh4,gs4,s4,v4⟩,between,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a5,gs5,sh5⟩,forced_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨a6,sh6,gs6,s6,v6⟩,behind,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh7,gs7,s7,v7⟩,bind_,ran⟩ := unbind ran
  simp only [uncurry] at ran
  obtain ⟨⟨sh8,gs8,s8,v8⟩,alias_,ran⟩ := unbind ran
  simp only [uncurry,alloc.vec.Vec.deref_mut,lift,bind_ok] at ran
  obtain ⟨gs9,last,ran⟩ := unbind ran
  rw [← equal ran]
  obtain ⟨e,f⟩ := idle.numbers before; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.forced between; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.after behind; simp only at e f; subst e f
  obtain ⟨e,f⟩ := idle.aliases alias_; simp only at e f; subst e f
  obtain ⟨names,short,mem,first,ids_⟩ := taken finds idle (by omega) tabled take
  have size1 := first.size
  have second := numbers_exact finds (by omega) first.tabled numbers_
  have size2 := second.size
  have rowed : (rows plan.numbers.val).length ≤ plan.numbers.val.length := by
    unfold rows; exact (List.length_filter_le _ _).trans (by simp)
  have third := names_exact finds (by omega) second.tabled forced_
  obtain ⟨e,size7,left⟩ := binds bind_
  simp only at e size7 left
  obtain ⟨it,start,last⟩ := unbind last
  cases equal start
  obtain ⟨size9,ends⟩ := define_loop (alloc.vec.Vec.deref ids) ids.val 0 _ _ (by simp [alloc.vec.Vec.deref]) last
  rw [e]
  change Settled look spell may must plan.bounds (rows plan.numbers.val) shards gs.val sh6 gs9.val ∧
    (∀ n ∈ plan.forced.val.map written, ∃ g, At look sh6 gs9.val n = some g) ∧
      (Keeps inst → ∀ n g g', (plan.bounds = true → ¬ Three n) → latest (rows plan.numbers.val) n = none → At look shards gs.val n = some g → g.strong ≠ 0#u32 →
        At look sh6 gs9.val n = some g' → g'.strong ≠ 0#u32)
  have steady : ∀ m i, look sh2 m = some i → look sh6 m = some i := fun m i h => third.numbers _ _ (second.numbers _ _ h)
  have listed : ∀ n i, look sh6 n = some i → (i ∈ ids.val.map number ↔ n ∈ names) := by
    intro n i l
    constructor
    · intro m
      have : some i ∈ names.map (look sh2) := by
        rw [← ids_]; obtain ⟨id,here,rfl⟩ := List.mem_map.mp m; exact List.mem_map.mpr ⟨id,here,rfl⟩
      obtain ⟨m,mem_,l1⟩ := List.mem_map.mp this
      obtain ⟨x,xat,xn⟩ := (third.tabled m i).mp (steady _ _ l1)
      obtain ⟨y,yat,yn⟩ := (third.tabled n i).mp l
      rw [xat] at yat; cases yat
      rw [← yn,xn]; exact mem_
    · intro mem_
      have : look sh2 n ∈ ids.val.map (fun id => some (number id)) := by rw [ids_]; exact List.mem_map.mpr ⟨n,mem_,rfl⟩
      obtain ⟨id,idm,eq⟩ := List.mem_map.mp this
      have := steady n _ eq.symm
      rw [l] at this; cases this
      exact List.mem_map.mpr ⟨id,idm,rfl⟩
  have finish : ∀ n g, At look sh6 gs6.val n = some g →
      ∃ g7, Left spell may must g g7 ∧ At look sh6 gs9.val n = some (if n ∈ names then own g7 else g7) := by
    intro n g at_
    obtain ⟨i,l,here⟩ := at_split at_
    obtain ⟨g7,h7,lf⟩ := left i g here
    refine ⟨g7,lf,at_join l ?_⟩
    have := ends i g7 h7
    simp only [listed n i l] at this
    exact this
  have back : ∀ n g', At look sh6 gs9.val n = some g' → ∃ g, At look sh6 gs6.val n = some g := by
    intro n g' at_
    obtain ⟨i,l,_⟩ := at_split at_
    obtain ⟨g,here,_⟩ := (third.tabled n i).mp l
    exact ⟨g,at_join l here⟩
  have stop : ∀ {n}, (plan.bounds = true → ¬ Three n) → n ∉ names := fun h m => h ((mem _).mp m).1 ((mem _).mp m).2
  have same_size : gs9.val.length = gs6.val.length := by rw [size9]; exact size7
  have ends_ : ∀ n g', (plan.bounds = true → ¬ Three n) → latest (rows plan.numbers.val) n = none →
      (∀ g, At look shards gs.val n = some g → g.rank = 0#u8) → At look sh6 gs9.val n = some g' → (g'.rank = 0#u8 ∧
        ((∃ g, At look shards gs.val n = some g ∧ g'.def = g.def) ∨ g'.def = .WeakUndef ∨ g'.def = .LinkerDefined ∧ may n ∨ g'.def = .DeferredUndef)) ∧
        (must n → g'.def = .LinkerDefined) := by
    intro n g' free value open_ at9'
    obtain ⟨g5,at5⟩ := back n g' at9'
    obtain ⟨g7,lf,at9⟩ := finish n g5 at5
    have eq : g' = g7 := by
      rw [at9'] at at9; simpa [stop free] using at9
    subst eq
    have at3 : At look sh4 gs4.val n = At look shards gs.val n := by rw [second.others n value,first.others n (stop free)]
    have named : spell g5.name = n := by
      obtain ⟨i,l,here⟩ := at_split at5
      obtain ⟨x,xat,xn⟩ := (third.tabled n i).mp l
      rw [here] at xat; cases xat; exact xn
    have start_ : g5.rank = 0#u8 ∧ ((∃ g, At look shards gs.val n = some g ∧ g5.def = g.def) ∨ g5.def = .WeakUndef) := by
      cases was : At look shards gs.val n with
      | some g =>
        obtain ⟨x,xat,def5,rank5,_⟩ := third.kept n g (at3.trans was)
        rw [at5] at xat; cases xat
        exact ⟨by rw [rank5]; exact open_ g was,.inl ⟨g,rfl,def5⟩⟩
      | none =>
        obtain ⟨def5,rank5⟩ := third.added n g5 (at3.trans was) at5
        exact ⟨rank5,.inr def5⟩
    refine ⟨⟨by rw [lf.rank]; exact start_.1,?_⟩,fun m => lf.sure start_.1 (named.symm ▸ m)⟩
    rcases lf.def with d | ⟨d,may_⟩ | d
    · rw [d]
      rcases start_.2 with h | h
      · exact .inl h
      · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨d,by rw [← named]; exact may_⟩))
    · exact .inr (.inr (.inr d))
  refine ⟨?_,fun n m => ?_,fun keeps n g g' free value at_ needs at9' => ?_⟩
  rotate_left 2
  · have at3 : At look sh4 gs4.val n = some g := by rw [second.others n value,first.others n (stop free)]; exact at_
    obtain ⟨g5,at5,_,_,still⟩ := third.kept n g at3
    obtain ⟨i,l,here⟩ := at_split at5
    obtain ⟨g7,h7,_⟩ := left i g5 here
    have := ends i g7 h7
    simp only [listed n i l,stop free,ite_false] at this
    obtain rfl := Option.some.inj (at9'.symm.trans (at_join l this))
    exact keeps bind_ i g5 _ here h7 (still needs)
  rotate_left
  · obtain ⟨g,at_,_⟩ := third.needed n m
    obtain ⟨g7,_,at9⟩ := finish n g at_
    exact ⟨_,at9⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · refine retabled third.tabled same_size fun i g here => ?_
    obtain ⟨g7,h7,lf⟩ := left i g here
    refine ⟨_,ends i g7 h7,?_⟩
    split <;> simp [own,lf.name]
  · exact fun m i h => steady _ _ (first.numbers _ _ h)
  · intro wanted n three
    have mem_ := (mem n).mpr ⟨wanted,three⟩
    have : look sh2 n ∈ ids.val.map (fun id => some (number id)) := by rw [ids_]; exact List.mem_map.mpr ⟨n,mem_,rfl⟩
    obtain ⟨id,_,eq⟩ := List.mem_map.mp this
    have l := steady n _ eq.symm
    obtain ⟨g,here,_⟩ := (third.tabled n _).mp l
    obtain ⟨g7,_,at_⟩ := finish n g (at_join l here)
    exact ⟨_,at_,by simp [mem_,own],by simp [mem_,own]⟩
  · intro n v free value
    obtain ⟨g,at_,def_,rank⟩ := second.values n v value
    obtain ⟨g5,at5,def5,rank5,_⟩ := third.kept n g at_
    obtain ⟨g7,lf,at9⟩ := finish n g5 at5
    have e7 := lf.defined (by rw [rank5,rank]; decide)
    exact ⟨g7,by simpa [stop free] using at9,by rw [e7,def5,def_],by rw [lf.rank,rank5,rank]⟩
  · intro n g free value at_ defined
    have at3 : At look sh4 gs4.val n = some g := by rw [second.others n value,first.others n (stop free)]; exact at_
    obtain ⟨g5,at5,def5,rank5,_⟩ := third.kept n g at3
    obtain ⟨g7,lf,at9⟩ := finish n g5 at5
    have e7 := lf.defined (by rw [rank5]; exact defined)
    exact ⟨g7,by simpa [stop free] using at9,by rw [e7,def5],by rw [lf.rank,rank5]⟩
  · exact fun n g' free value open_ at_ => (ends_ n g' free value open_ at_).1
  · exact fun n g' free value open_ at_ => (ends_ n g' free value open_ at_).2

omit [Calls σ] in
/-- **Which names the linker defines itself.** They are GNU ld's bounds and the names that `may` lists. The inputs
define no other. -/
theorem Settled.linker {may must bounds xs} {shards shards' : NameIndex (σ := σ)} {gs gs' : List (Global (σ := σ))}
    (s : Settled look spell may must bounds xs shards gs shards' gs') (inputs : ∀ g ∈ gs, g.def ≠ .LinkerDefined)
    {i : Nat} {g : Global (σ := σ)} (at_ : gs'[i]? = some g) (made : g.def = .LinkerDefined) :
    bounds = true ∧ Three (spell g.name) ∨ may (spell g.name) := by
  have here : At look shards' gs' (spell g.name) = some g := at_join ((s.tabled _ _).mpr ⟨g,at_,rfl⟩) at_
  have before {x} (h : At look shards gs (spell g.name) = some x) : x.def ≠ .LinkerDefined := by
    obtain ⟨_,_,f⟩ := at_split h
    exact inputs x (List.mem_of_getElem? f)
  by_cases three : bounds = true ∧ Three (spell g.name)
  · exact .inl three
  have free : bounds = true → ¬ Three (spell g.name) := fun a b => three ⟨a,b⟩
  cases last : latest xs (spell g.name) with
  | some v =>
    obtain ⟨x,f,valued⟩ := s.defsym _ v free last
    obtain rfl := Option.some.inj (here.symm.trans f)
    unfold Valued at valued
    simp_all
  | none =>
    by_cases strong : ∃ x, At look shards gs (spell g.name) = some x ∧ x.rank ≠ 0#u8
    · obtain ⟨x,f,ranked⟩ := strong
      obtain ⟨y,f',same,-⟩ := s.object _ x free last f ranked
      obtain rfl := Option.some.inj (here.symm.trans f')
      exact absurd (same.symm.trans made) (before f)
    · rcases (s.rest _ g free last (fun x f => by_contra fun no => strong ⟨x,f,no⟩) here).2 with ⟨x,f,same⟩ | w | ⟨-,m⟩ | d
      · exact absurd (same.symm.trans made) (before f)
      · rw [made] at w; cases w
      · exact .inr m
      · rw [made] at d; cases d

omit [Calls σ] in
/-- So the reference refuses to take such a name as zero, if it refuses that for the names in `may`. -/
theorem Settled.reserved {may must bounds xs} {shards shards' : NameIndex (σ := σ)} {gs gs' : List (Global (σ := σ))}
    (s : Settled look spell may must bounds xs shards gs shards' gs') (inputs : ∀ g ∈ gs, g.def ≠ .LinkerDefined)
    (own : ∀ n, may n → LinkReserved.ordinary n = false) {i : Nat} {g : Global (σ := σ)} (at_ : gs'[i]? = some g)
    (made : g.def = .LinkerDefined) : LinkReserved.ordinary (spell g.name) = false := by
  rcases s.linker inputs at_ made with ⟨-,three⟩ | m
  · unfold Three at three
    generalize spell g.name = n at three
    revert n
    decide
  · exact own _ m

#print axioms settled
#print axioms Settled.linker
#print axioms Settled.reserved

end bald_resolve_assign
