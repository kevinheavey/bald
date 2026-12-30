import WasmArchiveResolve
import WasmSteps

/-! What the steps of the rounds do in a link without bitcode (`bald_wasm_archive_resolve::archive_resolve::steps`): whichever member they choose, they
keep what `rounds_right` asks for. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_archive_rounds bald_wasm_archive_resolve ParseRun
open WasmChosen (Stands Read)
open WasmNamed (Made Spells)
open WasmOffers (Later)
open WasmSteps (Grows onward alike tested_)
namespace WasmStepsNative
variable {σ : Type} [bald_wasm_archive_resolve.Foreign σ] [bald_wasm_archive_resolve.Calls σ]

abbrev Run := archive_resolve.steps.Run
abbrev Names := bald_wasm_names.names.Names
abbrev Lazy := bald_wasm_archive.archive.Lazy
abbrev Object := bald_wasm_object.object.Object
/-- The members that other threads parse ahead. -/
abbrev Pending := bald_wasm_archive.archive.pending.Pending (core.result.Result Object anyhow.Error)

/-! `PartialLoop.Gives` for all types, since the state of the steps is a large one. -/

universe u v

/-- Whatever this returns has the property. -/
def Keeps {α : Type u} (m : Result α) (post : α → Prop) : Prop := ∀ x, m = ok x → post x

theorem Keeps.step {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {post : β → Prop} (h : ∀ x, m = ok x → Keeps (f x) post) :
    Keeps (Std.bind m f) post := by
  intro y run
  cases m using Result.cases with
  | ret x => exact h x rfl y (by simpa using run)
  | vis e k => simp at run
  | div => simp at run

theorem Keeps.ret {α : Type u} {x : α} {post : α → Prop} (h : post x) : Keeps (ok x) post := by
  intro y run
  have : x = y := by simpa using run
  exact this ▸ h

theorem Keeps.loops {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} (inv : α → Prop) {post : β → Prop}
    (step : ∀ x, inv x → Keeps (body x) fun r => match r with | cont y => inv y | done y => post y) {x : α} (start : inv x) : Keeps (loop body x) post :=
  fun _ run => PartialLoop.returns_any inv post (fun x r here run => step x here r run) start run

/-! ## Names -/

/-- Names are only added. -/
def Adds (n n' : Names) : Prop := Made n → Made n' ∧ Later n n'

theorem Adds.refl (n : Names) : Adds n n := fun m => ⟨m,fun _ _ h => h⟩

theorem Adds.trans {a b c : Names} (h : Adds a b) (k : Adds b c) : Adds a c := fun m => by
  obtain ⟨m,x⟩ := h m
  obtain ⟨m,y⟩ := k m
  exact ⟨m,fun j z h => y j z (x j z h)⟩

theorem interned {n : Names} {z : Str} : Keeps (bald_wasm_names.names.Names.intern n z) fun r => Adds n r.2 := by
  rintro ⟨i,n'⟩ run made
  obtain ⟨a,_,b,_⟩ := WasmNamed.intern_exact made run
  exact ⟨a,b⟩

theorem Grows.of {k : meet.Known} {n : Names} {native needed w p} (h : Adds k.names n) :
    Grows k {k with names := n, native := native, needed := needed, waiting_stubs := w, provided := p} := ⟨rfl,rfl,h⟩

theorem Grows.trans {a b c : meet.Known} (h : Grows a b) (k : Grows b c) : Grows a c :=
  ⟨k.1.trans h.1,k.2.1.trans h.2.1,(show Adds a.names c.names from Adds.trans h.2.2 k.2.2)⟩

/-! Loops that intern names, whatever else they do. -/

theorem interned_all {α : Type} {body : core.slice.iter.Iter String × Names × α → Result (ControlFlow (core.slice.iter.Iter String × Names × α) (Names × α))} {n : Names} {it a}
    (one : ∀ x, Keeps (body x) fun r => match r with | cont y => Adds x.2.1 y.2.1 | done y => Adds x.2.1 y.1) : Keeps (loop body (it,n,a)) fun r => Adds n r.1 :=
  Keeps.loops (fun x => Adds n x.2.1) (fun x h y run => by
    have := one x y run
    cases y with
    | cont y => exact h.trans this
    | done y => exact h.trans this) (Adds.refl n)

theorem recompute0 {it n needed} : Keeps (archive_resolve.steps.Run.recompute_loop0 it n needed) fun r => Adds n r.1 := by
  refine interned_all fun ⟨it,n,hs⟩ => ?_
  unfold archive_resolve.steps.Run.recompute_loop0.body
  refine Keeps.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | none => exact Keeps.ret (Adds.refl n)
  | some z =>
    refine Keeps.step fun s _ => Keeps.step fun ⟨i,n'⟩ add => Keeps.step fun _ _ => Keeps.ret ?_
    exact interned _ add

theorem recompute1 {it n needed} : Keeps (archive_resolve.steps.Run.recompute_loop1 it n needed) fun r => Adds n r.1 := by
  refine interned_all fun ⟨it,n,hs⟩ => ?_
  unfold archive_resolve.steps.Run.recompute_loop1.body
  refine Keeps.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | none => exact Keeps.ret (Adds.refl n)
  | some z =>
    refine Keeps.step fun s _ => Keeps.step fun ⟨i,n'⟩ add => Keeps.step fun _ _ => Keeps.ret ?_
    exact interned _ add

/-- The loop hands the whole of `lto` back. -/
theorem admitted {it lto n ids} : Keeps (archive_resolve.steps.Run.admit_new_loop0 it lto n ids)
    fun (o,o1,v,si,v1,is,hs1,hs2,i,b,v2,v3,b1,hs3,hs4,hm,hs5,p,n',_) => (⟨o,o1,v,si,v1,is,hs1,hs2,i,b,v2,v3,b1,hs3,hs4,hm,hs5,p⟩ : bald_wasm_lto.lto.Lto) = lto ∧ Adds n n' := by
  refine Keeps.loops (fun x => Adds n x.2.1) (fun ⟨it,n1,fresh⟩ h => ?_) (Adds.refl n)
  unfold archive_resolve.steps.Run.admit_new_loop0.body
  refine Keeps.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | none => exact Keeps.ret ⟨rfl,h⟩
  | some z =>
    refine Keeps.step fun s _ => Keeps.step fun ⟨i,n'⟩ add => Keeps.step fun _ _ => Keeps.ret ?_
    exact h.trans (interned _ add)

/-! ## What such a link is -/

/-- **A link without bitcode, `--wrap` and a rejected group,** by the state of the steps. `opts`, `lazy` and `rows` are the options, the archive members
and the numbers of the names that each member offers, which no step changes. `good` says that what was parsed ahead is right. -/
structure Quiet (opts : bald_wasm_options.Options) (lazy : List Lazy) (rows : List (Slice Std.Usize)) (good : Pending → Prop)
    (incremental : Bool) (lto : bald_wasm_lto.lto.Lto) (opts' : bald_wasm_options.Options) (lazy' : List Lazy) (rows' : List (Slice Std.Usize)) (pending : Pending) : Prop where
  options : opts' = opts
  members : lazy' = lazy
  offers : rows' = rows
  parsed : good pending
  /-- Only code generation ends this. -/
  incremental_ : incremental = true
  inputs : lto.inputs.val = []
  seen : lto.extraction_processed.val = 0
  dirty : lto.dirty = false
  generated : lto.generated.val = []
  groups : ∀ b, hashbrown_1.set.HashSet.is_empty allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator lto.winning_comdats = ok b → b = true
  bitcode : ∀ m g, WasmWinner.Native ⟨m,lto.winning_bitcode,g⟩
  wraps : ∀ b, bald_wasm_names.wrapping.WrapNames.is_empty opts.wrap = ok b → b = true
  compiled : ∀ l ∈ lazy, WasmOffers.Native l

def ours (opts : bald_wasm_options.Options) (lazy : List Lazy) (rows : List (Slice Std.Usize)) (good : Pending → Prop) (r : Run) : Prop :=
  Quiet opts lazy rows good r.incremental_needed r.lto r.opts r.lazy.val r.member_definitions.val r.parsed_members

/-- **What the steps ask of the parser,** also where other threads parse a member before its turn: the object is that of the member. -/
structure Parses (member : Nat → WasmLink.ObjectFile) (opts : bald_wasm_options.Options) (lazy : List Lazy) (good : Pending → Prop) : Prop where
  parse : ∀ {m l z s o}, lazy[m]? = some l → Str.Insts.AllocBorrowToOwnedString.to_owned l.name = ok z → s = l.bytes →
    bald_wasm_parse.parse.parse_for_link opts z s = ok (.Ok o) → Stands (member m) {o with lazy := true} ∧ Read (member m) {o with lazy := true}
  taken : ∀ {p p' par} {m : Std.Usize} {x}, good p → bald_wasm_archive.archive.pending.Pending.remove p par m = ok (x,p') → good p' ∧
    ∀ o, x = some (.Ok o) → Stands (member m.val) {o with lazy := true} ∧ Read (member m.val) {o with lazy := true}
  ahead : ∀ {p : bald_wasm_archive_prefetch.Prefetch} {p'}, good p.parsed_members → p.opts = opts → p.lazy.val = lazy → bald_wasm_archive_prefetch.prefetch p = ok p' → good p'.parsed_members

section
variable {member : Nat → WasmLink.ObjectFile} {opts : bald_wasm_options.Options} {lazy : List Lazy} {rows : List (Slice Std.Usize)} {good : Pending → Prop}

theorem Quiet.new_references {inc lto o l r p n needed} (h : Quiet opts lazy rows good inc lto o l r p) :
    Keeps (bald_wasm_lto.lto.Lto.new_references lto n needed) fun x => x.2.1 = lto ∧ x.2.2.1 = n := by
  intro x run
  unfold bald_wasm_lto.lto.Lto.new_references at run
  rcases tested run with ⟨_,run⟩ | ⟨no,_⟩
  · cases same run; exact ⟨rfl,rfl⟩
  · exact absurd (UScalar.eq_of_val_eq (by rw [h.seen]; simp [h.inputs])) no

theorem recomputed {r : Run} {k : meet.Known} (h : ours opts lazy rows good r) : Keeps (archive_resolve.steps.Run.recompute r k) fun x => ours opts lazy rows good x.2.1 ∧ Grows k x.2.2 := by
  unfold archive_resolve.steps.Run.recompute
  refine Keeps.step fun w _ => Keeps.step fun ⟨i,i1,hs⟩ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun it _ => ?_
  refine Keeps.step fun ⟨n,hs⟩ add => ?_
  have add := recompute0 _ add
  simp only [h.incremental_,ite_true]
  refine Keeps.step fun hs _ => Keeps.step fun ⟨x,l,n1,hs⟩ ext => ?_
  unfold bald_wasm_lto.lto.Lto.extend_needed at ext
  rw [h.dirty] at ext
  have := same ext
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl,rfl,rfl⟩ := this
  refine Keeps.step fun cf branch_ => ?_
  rcases branched.mp branch_ with ⟨⟨⟩,_,rfl⟩ | ⟨e,no,_⟩
  · refine Keeps.step fun ⟨n2,hs⟩ e => ?_
    have := same e
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    refine Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.ret ⟨?_,Grows.of add⟩
    unfold ours at h ⊢
    rw [h.incremental_] at h
    exact h
  · cases no
theorem admitted_new {r : Run} {k : meet.Known} (h : ours opts lazy rows good r) : Keeps (archive_resolve.steps.Run.admit_new r k) fun x => ours opts lazy rows good x.2.1 ∧ Grows k x.2.2 := by
  unfold archive_resolve.steps.Run.admit_new
  refine Keeps.step fun ⟨x,l,n,hs⟩ new_ => ?_
  obtain ⟨rfl,rfl⟩ := Quiet.new_references h _ new_
  refine Keeps.step fun cf branch_ => ?_
  rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  · refine Keeps.step fun _ _ => Keeps.step fun it _ => Keeps.step fun all_ loop_ => ?_
    obtain ⟨o,o1,v,si,v1,is,hs1,hs2,i,b,v2,v3,b1,hs3,hs4,hm,hs5,p,n1,fresh⟩ := all_
    obtain ⟨same_,add⟩ := admitted _ loop_
    refine Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun ⟨ipq,hs6,w⟩ _ => Keeps.ret ⟨?_,Grows.of add⟩
    unfold ours
    rw [same_]
    exact h
  · refine Keeps.step fun _ _ => Keeps.ret ⟨h,Grows.of (Adds.refl _)⟩

theorem updated {r : Run} {k : meet.Known} (h : ours opts lazy rows good r) : Keeps (archive_resolve.steps.Run.update r k) fun x => ours opts lazy rows good x.2.1 ∧ Grows k x.2.2 := by
  unfold archive_resolve.steps.Run.update
  refine Keeps.step fun ⟨t,ready⟩ _ => ?_
  have h : ours opts lazy rows good {r with runtime := t} := h
  show Keeps (if _ then _ else _) _
  split
  · split
    · exact admitted_new h
    · refine Keeps.step fun _ _ => ?_
      split
      · exact recomputed h
      · exact admitted_new h
  · exact recomputed h

/-- What stub libraries need gets numbers, too. -/
theorem activated {p w t q n a b c d} : Keeps (bald_wasm_archive_lto.stubs.activate p w t q n a b c d) fun x => Adds n x.2.2.2.2.1 := by
  unfold bald_wasm_archive_lto.stubs.activate
  obtain ⟨p1,p2⟩ := p
  obtain ⟨t1,t2,t3⟩ := t
  obtain ⟨q1,q2⟩ := q
  refine Keeps.step fun none_ _ => ?_
  split
  · exact Keeps.ret (Adds.refl n)
  refine Keeps.step fun ⟨used,w1⟩ _ => ?_
  unfold bald_wasm_archive_lto.stubs.activate_loop0
  refine Keeps.loops (fun x => Adds n x.1) (fun x h => ?_) (Adds.refl n)
  obtain ⟨n1,needed,queue,stubs,waiting,roots,requests,used⟩ := x
  dsimp only at h ⊢
  unfold bald_wasm_archive_lto.stubs.activate_loop0.body
  refine Keeps.step fun none_ _ => ?_
  split
  · exact Keeps.ret h
  refine Keeps.step fun ⟨ds,u1,s1,w1,r1⟩ _ => Keeps.step fun none_ _ => ?_
  split
  · exact Keeps.ret h
  refine Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun it _ => Keeps.step fun ⟨n2,_,_,_,_,_⟩ inner => Keeps.ret (h.trans ?_)
  revert inner
  refine Keeps.loops (post := fun r : Names × _ => Adds n1 r.1) (fun x : _ × Names × _ => Adds n1 x.2.1) (fun x h => ?_) (Adds.refl n1) _
  obtain ⟨it,n3,needed3,queue3,hs3,roots3,used3⟩ := x
  dsimp only at h ⊢
  unfold bald_wasm_archive_lto.stubs.activate_loop0_loop1.body
  refine Keeps.step fun ⟨o,it⟩ _ => ?_
  cases o with
  | none => exact Keeps.ret h
  | some z =>
    refine Keeps.step fun _ _ => Keeps.step fun ⟨i,n4⟩ add => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => ?_
    have h := h.trans (interned _ add)
    split <;> exact Keeps.ret h

/-! ## The steps -/

/-- Which member comes next changes nothing that matters here. -/
theorem chosen {r : Run} {needed} (h : ours opts lazy rows good r) : Keeps (archive_resolve.steps.Run.next r needed) fun x => ours opts lazy rows good x.2 := by
  unfold archive_resolve.steps.Run.next
  refine Keeps.step fun ⟨o,r1⟩ forced_ => ?_
  have h : ours opts lazy rows good r1 := by
    unfold archive_resolve.steps.Run.forced at forced_
    obtain ⟨_,_,forced_⟩ := onward forced_
    have := alike forced_
    simp only [Prod.mk.injEq] at this
    rw [← this.2]
    exact h
  show Keeps (if _ then _ else _) _
  split
  · exact Keeps.ret h
  unfold archive_resolve.steps.Run.wanted
  refine Keeps.step fun ⟨o,ipq,imo⟩ _ => Keeps.step fun cf _ => ?_
  cases cf with
  | Continue m => exact Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.ret h
  | Break e => exact Keeps.step fun _ _ => Keeps.ret h

/-- **The object of a member is what the parser makes of it.** -/
theorem parsed {r : Run} {m : Std.Usize} {k : meet.Known} (parses : Parses member opts lazy good) (h : ours opts lazy rows good r) :
    Keeps (archive_resolve.steps.Run.parsed r m k) fun x => ours opts lazy rows good x.2.1 ∧ Grows k x.2.2 ∧
      ∀ o, x.1 = .Ok o → Stands (member m.val) o ∧ Read (member m.val) o := by
  unfold archive_resolve.steps.Run.parsed
  refine Keeps.step fun ⟨o,p⟩ taken => ?_
  obtain ⟨good_,there⟩ := parses.taken h.parsed taken
  refine Keeps.step fun x parse_ => ?_
  have right : ∀ o, x = .Ok o → Stands (member m.val) {o with lazy := true} ∧ Read (member m.val) {o with lazy := true} := by
    rintro o1 rfl
    cases o with
    | some y => cases same parse_; exact there o1 rfl
    | none =>
      obtain ⟨l,at_,parse_⟩ := bind_ok.mp parse_
      obtain ⟨z,named,parse_⟩ := bind_ok.mp parse_
      have at_ := WasmWinner.index_vec at_
      rw [h.members] at at_
      rw [h.options] at parse_
      exact parses.parse at_ named rfl parse_
  have h : ours opts lazy rows good {r with parsed_members := p} := {h with parsed := good_}
  -- Nothing was compiled, so no object makes that stale.
  have still : ∀ {r1 : Run} {o r2}, ours opts lazy rows good r1 → archive_resolve.steps.Run.outdate r1 o = ok r2 → r2 = r1 := by
    intro r1 o r2 h run
    unfold archive_resolve.steps.Run.outdate at run
    obtain ⟨b,none_,run⟩ := onward run
    have : b = true := by rw [← same none_]; simp [h.generated]
    rw [this] at run
    exact (alike run).symm
  refine Keeps.step fun cf branch_ => ?_
  rcases branched.mp branch_ with ⟨o1,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  swap
  · refine Keeps.step fun y bad => Keeps.ret ⟨h,Grows.of (Adds.refl _),?_⟩
    rintro o rfl
    exact (residual bad).elim
  have right := right o1 rfl
  have ended : ∀ {k'}, Grows k k' → Keeps (Std.bind (archive_resolve.steps.Run.outdate {r with parsed_members := p} {o1 with lazy := true}) fun self1 =>
      ok (core.result.Result.Ok (E := anyhow.Error) {o1 with lazy := true},self1,k')) fun x => ours opts lazy rows good x.2.1 ∧ Grows k x.2.2 ∧
        ∀ o, x.1 = .Ok o → Stands (member m.val) o ∧ Read (member m.val) o := by
    intro k' grows
    refine Keeps.step fun r2 run => ?_
    cases still h run
    exact Keeps.ret ⟨h,grows,fun o e => by cases e; exact right⟩
  refine Keeps.step fun b _ => ?_
  split
  · refine Keeps.step fun b _ => ?_
    split
    · refine Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun _ _ => Keeps.step fun ⟨y,is⟩ _ => Keeps.step fun cf branch_ => ?_
      rcases branched.mp branch_ with ⟨o1,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · exact Keeps.step fun _ _ => Keeps.step fun _ _ => ended (Grows.of (Adds.refl _))
      · refine Keeps.step fun y bad => Keeps.ret ⟨h,Grows.of (Adds.refl _),?_⟩
        rintro o rfl
        exact (residual bad).elim
    · exact ended (Grows.of (Adds.refl _))
  · exact ended (Grows.of (Adds.refl _))

/-- The steps as Bald runs them. -/
abbrev steps := @archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal σ _ _

/-- **In a link without bitcode, the steps keep what the rounds need** (`rounds_right`), if the parser does its part. -/
theorem native (parses : Parses member opts lazy good) : WasmSteps.Native member rows (steps (σ := σ)) (ours opts lazy rows good) where
  reject := by
    intro r os p os' r' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.reject at run
    obtain ⟨b,none_,run⟩ := onward run
    rw [h.groups b none_] at run
    have := alike run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨rfl,h⟩
  direct := by
    intro r st r' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.direct at run
    have same_ : ∀ {D : Type} {r1 : Run}, (ok (core.result.Result.Ok (E := anyhow.Error) (none : Option D),r) : Result _) = ok (.Ok none,r1) → ours opts lazy rows good r1 := by
      intro _ r1 e
      have := alike e
      simp only [Prod.mk.injEq,true_and] at this
      rw [← this]; exact h
    iterate 3 obtain ⟨_,_,run⟩ := onward run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    swap
    · exact same_ run
    obtain ⟨_,_,run⟩ := onward run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    swap
    · exact same_ run
    obtain ⟨_,_,run⟩ := onward run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    · exact same_ run
    obtain ⟨_,_,run⟩ := onward run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    swap
    · exact same_ run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    · exact same_ run
    iterate 7 obtain ⟨_,_,run⟩ := onward run
    obtain ⟨⟨x,_⟩,_,run⟩ := onward run
    obtain ⟨cf,branch_,run⟩ := onward run
    rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · obtain ⟨_,_,run⟩ := onward run
      have := alike run
      simp at this
    · obtain ⟨_,bad,run⟩ := onward run
      have := alike run
      simp only [Prod.mk.injEq] at this
      rw [this.1] at bad
      exact (residual bad).elim
  context := by
    intro r c h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.context at run
    obtain ⟨b,_,run⟩ := onward run
    obtain ⟨rules,rules_,run⟩ := onward run
    unfold bald_wasm_select.select.rules at rules_
    cases alike run
    cases alike rules_
    exact ⟨h.offers,h.bitcode _ _⟩
  choose := by
    intro r k stubs x k' r' h' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.choose at run
    obtain ⟨⟨y,r1,k1⟩,update_,run⟩ := onward run
    obtain ⟨h,grows⟩ := updated h _ update_
    obtain ⟨cf,branch_,run⟩ := onward run
    rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    swap
    · obtain ⟨_,bad,run⟩ := onward run
      have := alike run
      simp only [Prod.mk.injEq] at this
      rw [this.1] at bad
      exact (residual bad).elim
    obtain ⟨b,_,run⟩ := onward run
    obtain ⟨names,_,run⟩ := onward run
    obtain ⟨⟨stubs1,w,v1,v2,n,hs,ipq⟩,activate_,run⟩ := onward run
    have add := activated _ activate_
    obtain ⟨⟨m,r2⟩,next_,run⟩ := onward run
    have h := chosen (r := {r1 with roots := v1, stub_requests := v2, bitcode_settled := b, queue := ipq}) h _ next_
    obtain ⟨p,ahead,run⟩ := onward run
    have := alike run
    simp only [Prod.mk.injEq] at this
    obtain ⟨_,rfl,rfl,_⟩ := this
    exact ⟨Grows.trans grows (Grows.of add),{h with parsed := parses.ahead h.parsed h.options (by simpa [WasmSteps.deref_val] using h.members) ahead}⟩
  load := by
    intro r m os on k x k' r' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.load at run
    obtain ⟨s,_,run⟩ := onward run
    obtain ⟨w,_,run⟩ := onward run
    obtain ⟨r1,explain_,run⟩ := onward run
    have h : ours opts lazy rows good r1 := by
      unfold archive_resolve.steps.Run.explain at explain_
      rcases tested_ explain_ with ⟨_,explain_⟩ | ⟨_,explain_⟩
      · cases alike explain_; exact h
      · iterate 10 obtain ⟨_,_,explain_⟩ := onward explain_
        cases alike explain_; exact h
    obtain ⟨l,at_,run⟩ := onward run
    obtain ⟨b,native_,run⟩ := onward run
    have : b = true := by
      obtain ⟨v,e⟩ := h.compiled l (by rw [← h.members]; exact List.mem_of_getElem? (WasmWinner.index_vec at_))
      unfold bald_wasm_archive.archive.Lazy.is_native at native_
      rw [e] at native_
      exact (same native_).symm
    rw [this] at run
    obtain ⟨⟨y,r2,k1⟩,parsed_,run⟩ := onward run
    obtain ⟨h,grows,right⟩ := parsed parses h _ parsed_
    obtain ⟨cf,branch_,run⟩ := onward run
    rcases branched.mp branch_ with ⟨o,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · obtain ⟨_,_,run⟩ := onward run
      obtain ⟨_,_,run⟩ := onward run
      have := alike run
      simp only [Prod.mk.injEq,core.result.Result.Ok.injEq] at this
      obtain ⟨rfl,rfl,rfl⟩ := this
      exact ⟨grows,h,fun o e => by cases e; exact right o rfl⟩
    · obtain ⟨_,bad,run⟩ := onward run
      have := alike run
      simp only [Prod.mk.injEq] at this
      rw [this.1] at bad
      exact (residual bad).elim
  widen := by
    intro r os on k b k' r' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.widen at run
    have still : Grows k k := ⟨rfl,rfl,Adds.refl _⟩
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    · obtain ⟨b,none_,run⟩ := onward run
      rw [h.wraps b (by rw [← h.options]; exact none_)] at run
      have := alike run
      simp only [Prod.mk.injEq] at this
      obtain ⟨_,rfl,rfl⟩ := this
      exact ⟨still,h⟩
    · obtain ⟨_,_,run⟩ := onward run
      obtain ⟨_,_,run⟩ := onward run
      rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
      · obtain ⟨_,_,run⟩ := onward run
        rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
        · obtain ⟨_,_,run⟩ := onward run
          obtain ⟨_,_,run⟩ := onward run
          have := alike run
          simp only [Prod.mk.injEq] at this
          obtain ⟨_,rfl,rfl⟩ := this
          exact ⟨still,h⟩
        · have := alike run
          simp only [Prod.mk.injEq] at this
          obtain ⟨_,rfl,rfl⟩ := this
          exact ⟨still,h⟩
      · have := alike run
        simp only [Prod.mk.injEq] at this
        obtain ⟨_,rfl,rfl⟩ := this
        exact ⟨still,h⟩
  generate := by
    intro r st x st' r' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.generate at run
    obtain ⟨b,dirty_,run⟩ := onward run
    have : b = false := by unfold bald_wasm_lto.lto.Lto.impl.dirty at dirty_; rw [← same dirty_]; exact h.dirty
    rw [this] at run
    have := alike run
    simp only [Prod.mk.injEq,core.result.Result.Ok.injEq] at this
    obtain ⟨rfl,rfl,rfl⟩ := this
    exact ⟨rfl,h,fun d e => by cases e⟩
  order := by
    intro r st r' h run
    delta steps archive_resolve.steps.Run.Insts.Bald_wasm_archive_roundsStepsAOptionOrderOptionTupleDefinitionsBTreeMapStringResolutionGlobalVecStringHashSetSharedAStrRandomStateGlobal.order at run
    obtain ⟨_,_,run⟩ := onward run
    obtain ⟨_,_,run⟩ := onward run
    obtain ⟨cf,branch_,run⟩ := onward run
    rcases branched.mp branch_ with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    swap
    · obtain ⟨_,bad,run⟩ := onward run
      have := alike run
      simp only [Prod.mk.injEq] at this
      rw [this.1] at bad
      exact (residual bad).elim
    obtain ⟨_,_,run⟩ := onward run
    obtain ⟨_,_,run⟩ := onward run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    swap
    · have := alike run
      simp at this
    iterate 6 obtain ⟨_,_,run⟩ := onward run
    obtain ⟨_,_,run⟩ := onward run
    rcases tested_ run with ⟨_,run⟩ | ⟨_,run⟩
    · have := alike run
      simp at this
    iterate 3 obtain ⟨_,_,run⟩ := onward run
    have := alike run
    simp only [Prod.mk.injEq,true_and] at this
    rw [← this]
    exact h

#print axioms native
end

end WasmStepsNative
