import DroppedSites
/-! Words that hold the offset of a thread-local variable of the link itself. The linker writes them, so that the loader has nothing to do. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_inputs AllPaths
set_option linter.unusedSimpArgs false
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace DroppedSites
open bald_input_types (ObjectFile SectionRelocationId FileId SectionId SymbolId GlobalId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem pushed_ {T : Type} {v w : alloc.vec.Vec T} {x : T} (run : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at run
  simp only at run
  split at run
  · simp at run; subst run; simp
  · simp at run

/-- What a test says, if it returns. -/
def verdict {T : Type} (drop : T → Result Bool) (s : T) : Bool := match (drop s).match with
  | .ok b => b
  | _ => false

/-- A loop that takes a list from its front and keeps what passes a test. -/
theorem drained {T : Type} {body : alloc.vec.Vec T × alloc.vec.Vec T → Result (ControlFlow (alloc.vec.Vec T × alloc.vec.Vec T) (alloc.vec.Vec T))} (drop : T → Result Bool)
    (stop : ∀ v v' out, alloc.vec.Vec.take_first v = ok (none,v') → body (v,out) = ok (done out))
    (go : ∀ v v' s out, alloc.vec.Vec.take_first v = ok (some s,v') → body (v,out) = (do
      let b ← drop s
      if ¬ b then
        let out' ← alloc.vec.Vec.push out s
        ok (cont (v',out'))
      else ok (cont (v',out)))) : ∀ (left : List T) (v out : alloc.vec.Vec T), v.val = left →
    Every (loop body (v,out)) fun r => r.val = out.val ++ left.filter (fun s => !verdict drop s) ∧ ∀ s ∈ left, drop s = ok (verdict drop s) := by
  intro left
  induction left with
  | nil =>
    intro v out e
    refine looped_ ?_
    rw [stop v v out (alloc.vec.Vec.take_first_nil v e)]
    exact Every.value ⟨by simp,by simp⟩
  | cons s left ih =>
    intro v out e
    refine looped_ ?_
    obtain ⟨v',e',run⟩ := alloc.vec.Vec.take_first_cons v s left e
    rw [go v v' s out run]
    refine Every.step fun b e1 => ?_
    have says_ : verdict drop s = b := by simp [verdict,e1]
    refine Every.either (fun x => Every.step fun out' e2 => Every.value ?_) (fun x => Every.value ?_)
    · have x : b = false := by simpa using x
      refine (ih v' out' e').imp fun r h => ⟨?_,?_⟩
      · rw [h.1,pushed_ e2]; simp [says_,x]
      · intro s' m
        rcases List.mem_cons.1 m with rfl | m
        · rw [e1,says_]
        · exact h.2 s' m
    · have x : b = true := by simpa using x
      refine (ih v' out e').imp fun r h => ⟨?_,?_⟩
      · rw [h.1]; simp [says_,x]
      · intro s' m
        rcases List.mem_cons.1 m with rfl | m
        · rw [e1,says_]
        · exact h.2 s' m

/-- Such a loop returns if the test does. -/
theorem drained_returns {T : Type} {body : alloc.vec.Vec T × alloc.vec.Vec T → Result (ControlFlow (alloc.vec.Vec T × alloc.vec.Vec T) (alloc.vec.Vec T))} (drop : T → Result Bool)
    (stop : ∀ v v' out, alloc.vec.Vec.take_first v = ok (none,v') → body (v,out) = ok (done out))
    (go : ∀ v v' s out, alloc.vec.Vec.take_first v = ok (some s,v') → body (v,out) = (do
      let b ← drop s
      if ¬ b then
        let out' ← alloc.vec.Vec.push out s
        ok (cont (v',out'))
      else ok (cont (v',out)))) : ∀ (left : List T) (v out : alloc.vec.Vec T), v.val = left → out.val.length + left.length ≤ Std.Usize.max → (∀ s ∈ left, ∃ b, drop s = ok b) →
    ∃ r, loop body (v,out) = ok r := by
  intro left
  induction left with
  | nil => intro v out e _ _; exact ⟨out,LoopRounds.last (stop v v out (alloc.vec.Vec.take_first_nil v e))⟩
  | cons s left ih =>
    intro v out e room each
    obtain ⟨v',e',run⟩ := alloc.vec.Vec.take_first_cons v s left e
    obtain ⟨b,e1⟩ := each s List.mem_cons_self
    have more := fun s m => each s (List.mem_cons_of_mem _ m)
    simp only [List.length_cons] at room
    cases b with
    | true =>
      obtain ⟨r,rest⟩ := ih v' out e' (by omega) more
      exact ⟨r,(LoopRounds.more (by rw [go v v' s out run,e1]; simp)).trans rest⟩
    | false =>
      obtain ⟨out',push,is⟩ := Straight.result (alloc.vec.Vec.push_spec out s (by omega))
      obtain ⟨r,rest⟩ := ih v' out' e' (by rw [is]; simp; omega) more
      exact ⟨r,(LoopRounds.more (by rw [go v v' s out run,e1]; simp [push])).trans rest⟩

/-- Symbol `n` of the file is a thread-local variable that the link itself defines and that no other module can take over. -/
def Own (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (file : Std.Usize) (o : ObjectFile (σ := σ)) (n : Std.Usize) : Prop :=
  if n < o.first_global then ∃ y, Slice.index_usize o.symbols n = ok y ∧ bald_elf_abi.Sym.sym_type y = ok bald_elf_types.STT_TLS
  else ∃ row m id j, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Slice GlobalId)) res.file_globals file = ok row ∧ m.val = n.val - o.first_global.val ∧ Slice.index_usize row m = ok id ∧
    GlobalId.index id = ok j ∧ bald_reloc_recovery.tls.tls_global files res flags j = ok true

omit [Foreign σ] [ForeignCalls σ] in
theorem no_slot (t : Std.U32) : bald_reloc.got_address_site .X86_64 t = ok false := by
  have a : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .X86 = ok false := by simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have b : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .S390x = ok false := by simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  simp [bald_reloc.got_address_site,a,b]

theorem offset_ (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (file : Std.Usize) (o : ObjectFile (σ := σ)) (s : SectionRelocationId) :
    Every (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64) s) fun b => ∃ n, named o s = ok (some n) ∧ (b = true ↔ Own files res flags file o n) := by
  unfold bald_reloc_recovery.tls.names_offset
  refine Every.step fun si e1 => Every.step fun i e2 => Every.step fun table e3 => Every.step fun rows e4 => Every.step fun ri e5 => Every.step fun j e6 => Every.step fun row e7 => ?_
  have e3' : table = .Ok rows := by
    cases table <;> simp [core.result.Result.unwrap] at e4
    rw [e4]
  subst e3'
  refine Every.step fun slot e8 => ?_
  have : slot = false := by
    simp only [core.option.Option.is_some_and] at e8
    have : Every (bald_reloc_recovery.tls.names_offset.closure.Insts.CoreOpsFunctionFnOnceTupleArchBool.call_once row .X86_64) fun b => b = false := by
      unfold bald_reloc_recovery.tls.names_offset.closure.Insts.CoreOpsFunctionFnOnceTupleArchBool.call_once
      refine Every.step fun t _ => ?_
      rw [no_slot]; exact Every.value rfl
    exact this _ e8
  subst this
  refine Every.either (fun no => by cases no) (fun _ => Every.step fun x e9 => Every.known rfl ?_)
  have name_ : named o s = ok (some (UScalar.cast .Usize x)) := by simp [named,e1,e2,e3,e5,e6,e7,e9]
  refine Every.either (fun low => ?_) (fun high => ?_)
  · refine Every.step fun y f1 => Every.step fun kind f2 => Every.value ⟨_,name_,?_⟩
    rw [Own,ite_eq_left low,decide_eq_true_iff]
    refine ⟨fun is => ⟨y,f1,by rw [f2,is]⟩,?_⟩
    rintro ⟨_,a,b⟩
    rw [f1,ok.injEq] at a; subst a
    rw [f2,ok.injEq] at b; exact b
  · refine Every.step fun r f1 => Every.step fun m f2 => Every.step fun id f3 => Every.step fun q f4 => fun b f5 => ⟨_,name_,?_⟩
    have mv : m.val = (UScalar.cast .Usize x : Std.Usize).val - o.first_global.val := by
      obtain ⟨z,a,b,c⟩ := Straight.minusSize (UScalar.cast .Usize x) o.first_global (by scalar_tac)
      first
      | (rw [a,ok.injEq] at f2; rw [← f2]; exact c)
      | (simp only [lift,b,ok.injEq] at f2; rw [← f2]; exact c)
    rw [Own,ite_eq_right high]
    refine ⟨fun is => ⟨r,m,id,q,f1,mv,f3,f4,by rw [f5,is]⟩,?_⟩
    rintro ⟨_,_,_,_,a,b',c,d,e⟩
    rw [f1,ok.injEq] at a; subst a
    have b' := UScalar.eq_of_val_eq (b'.trans mv.symm); subst b'
    rw [f3,ok.injEq] at c; subst c
    rw [f4,ok.injEq] at d; subst d
    rw [f5,ok.injEq] at e; exact e

/-- The loop of `tls::retain` with its test. -/
theorem threads_loop (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (file : Std.Usize) (sites : alloc.vec.Vec SectionRelocationId)
    (o : ObjectFile (σ := σ)) (is : Slice.index_usize files file = ok o) (machine : o.e_machine = 62#u16) :
    (Every (bald_reloc_recovery.tls.retain files res flags file sites) fun left =>
      left.val = sites.val.filter (fun s => !verdict (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64)) s) ∧
        ∀ s ∈ sites.val, bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64) s = ok (verdict (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64)) s)) ∧
      ((∀ s ∈ sites.val, ∃ b, bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64) s = ok b) → ∃ left, bald_reloc_recovery.tls.retain files res flags file sites = ok left) := by
  have arch : bald_elf_types.Arch.from_machine o.e_machine = ok (some .X86_64) := by rw [machine]; rfl
  unfold bald_reloc_recovery.tls.retain
  simp only [is,arch,alloc.vec.Vec.take_all,bind_ok,uncurry]
  unfold bald_reloc_recovery.tls.retain_loop
  constructor
  · refine (drained (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64))
      (fun v v' out e => by simp only [bald_reloc_recovery.tls.retain_loop.body,e,bind_ok,bind_tc_ok,uncurry])
      (fun v v' s out e => by simp only [bald_reloc_recovery.tls.retain_loop.body,e,bind_ok,bind_tc_ok,uncurry]) sites.val sites _ rfl).imp fun left h => ⟨by simpa using h.1,h.2⟩
  · exact drained_returns (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64))
      (fun v v' out e => by simp only [bald_reloc_recovery.tls.retain_loop.body,e,bind_ok,bind_tc_ok,uncurry])
      (fun v v' s out e => by simp only [bald_reloc_recovery.tls.retain_loop.body,e,bind_ok,bind_tc_ok,uncurry]) sites.val sites _ rfl (by have := sites.property; simp)

/-- **`tls::retain` leaves out exactly the sites that hold the offset of the link's own thread-local variables.** This is for x86-64. -/
theorem thread_targets (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (file : Std.Usize) (sites : alloc.vec.Vec SectionRelocationId)
    (o : ObjectFile (σ := σ)) (is : Slice.index_usize files file = ok o) (machine : o.e_machine = 62#u16) :
    Every (bald_reloc_recovery.tls.retain files res flags file sites) fun left => Leaves o (Own files res flags file o) sites.val left.val := by
  refine (threads_loop files res flags file sites o is machine).1.imp fun left h => ?_
  have test : ∀ s ∈ sites.val, ∃ n, named o s = ok (some n) ∧ (verdict (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64)) s = true ↔ Own files res flags file o n) := by
    intro s m
    exact offset_ files res flags file o s _ (h.2 s m)
  have is_ : left.val = sites.val.filter fun s => !verdict (bald_reloc_recovery.tls.names_offset files res flags (file,o) (some .X86_64)) s := h.1
  refine ⟨by rw [is_]; exact List.filter_sublist,fun s m no => ?_,fun s m n e => ?_⟩
  · obtain ⟨n,e1,e2⟩ := test s m
    refine ⟨n,e1,e2.1 ?_⟩
    rw [is_,List.mem_filter] at no
    simpa [m] using no
  · rw [is_,List.mem_filter] at m
    obtain ⟨n',e1,e2⟩ := test s m.1
    rw [e,ok.injEq,Option.some.injEq] at e1; subst e1
    rw [← e2]; simpa using m.2
#print axioms thread_targets

/-- If the search finds nothing, no element passed the test. -/
theorem none_found {T P : Type} (pred : core.ops.function.FnMut P T Bool) (s : Slice T) (p : P) (own : ∀ x, Every (pred.call_mut p x) fun r => r.2 = p) :
    ∀ (rest : List T) (i : Nat), s.val.drop i = rest →
      Every (core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorSliceIter T) pred ⟨s,i⟩ p) fun r => r.1 = none → ∀ x ∈ rest, pred.call_mut p x = ok (false,p) := by
  intro rest
  induction rest with
  | nil => intro i _; exact fun _ _ _ => by simp
  | cons x rest ih =>
    intro i e
    obtain ⟨next_,e',_⟩ := LoopRounds.item s i x rest e
    unfold core.iter.traits.iterator.Iterator.find.default
    refine looped_ (Every.known (x := (some x,⟨s,i+1⟩)) next_ (Every.step fun (yes,q) e2 => ?_))
    have : q = p := own _ _ e2
    subst this
    cases yes with
    | true => exact Every.value fun no => by cases no
    | false =>
      refine Every.value ((ih (i+1) e').imp fun r h no y m => ?_)
      rcases List.mem_cons.1 m with rfl | m
      · exact e2
      · exact h no y m

/-- **A file that `keeps_all` lets through has no site that `tls::retain` would leave out**, if it is right that the file has no thread-local symbol of its own and the
bits have every such global of the link. -/
theorem kept_all (files : Slice (ObjectFile (σ := σ))) (res : bald_resolve_types.Resolution (σ := σ)) (flags : Slice Std.U8) (bits : Slice Std.U64) (file : Std.Usize) (o : ObjectFile (σ := σ))
    (is : Slice.index_usize files file = ok o)
    (features : bald_input_facts.symbol_features.SymbolFeatures.tls_symbols o.symbol_features = ok (some false) → ∀ y ∈ o.symbols.val, bald_elf_abi.Sym.sym_type y ≠ ok bald_elf_types.STT_TLS)
    (marked : ∀ (id : GlobalId) j, GlobalId.index id = ok j → bald_reloc_recovery.tls.tls_global files res flags j = ok true →
      bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnTupleShared6GlobalIdBool.call bits id ≠ ok false) :
    Every (bald_reloc_recovery.tls.keeps_all files res bits file) fun yes => yes = true → ∀ n, ¬ Own files res flags file o n := by
  unfold bald_reloc_recovery.tls.keeps_all
  refine Every.known is (Every.step fun has e1 => Every.step fun same_ e2 => ?_)
  refine Every.either (fun x => ?_) (fun _ => Every.value fun no => by cases no)
  have no_own : has = some false := by
    subst x
    rcases has with _ | _ | _ <;> simp [core.option.PartialEqOption.eq,core.cmp.impls.PartialEqBool.eq] at e2 ⊢
  subst no_own
  refine Every.step fun row e3 => Every.known (x := ⟨row,0⟩) rfl (Every.step fun (found,_) e4 => Every.value fun yes => ?_)
  have none_ : found = false := by simpa using yes
  subst none_
  have all : ∀ id ∈ row.val, bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnMutTupleShared6GlobalIdBool.call_mut bits id = ok (false,bits) := by
    unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default at e4
    cases e5 : core.iter.traits.iterator.Iterator.find.default (core.iter.traits.iterator.IteratorSliceIter GlobalId)
        bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnMutTupleShared6GlobalIdBool ⟨row,0⟩ bits <;> rw [e5] at e4 <;> simp at e4
    rename_i r
    obtain ⟨u,w⟩ := r
    simp at e4
    refine none_found _ row bits (fun x => ?_) row.val 0 rfl _ e5 e4.1
    exact Every.step fun b _ => Every.value rfl
  intro n own
  unfold Own at own
  split at own
  · obtain ⟨y,a,b⟩ := own
    refine features e1 y ?_ b
    have inside : n.val < o.symbols.val.length := by
      by_contra no
      simp [Slice.index_usize,List.getElem?_eq_none (by omega : o.symbols.val.length ≤ n.val)] at a
    simp [Slice.index_usize,List.getElem?_eq_getElem inside] at a
    rw [← a]; exact List.getElem_mem _
  · obtain ⟨row',m,id,j,a,b,c,d,e⟩ := own
    rw [e3,ok.injEq] at a; subst a
    have inside : m.val < row.val.length := by
      by_contra no
      simp [Slice.index_usize,List.getElem?_eq_none (by omega : row.val.length ≤ m.val)] at c
    simp [Slice.index_usize,List.getElem?_eq_getElem inside] at c
    refine marked id j d e ?_
    have run := all id (by rw [← c]; exact List.getElem_mem _)
    unfold bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnMutTupleShared6GlobalIdBool.call_mut at run
    cases k : bald_reloc_recovery.tls.keeps_all.closure.Insts.CoreOpsFunctionFnTupleShared6GlobalIdBool.call bits id <;> rw [k] at run <;> simp at run
    rw [run]
#print axioms kept_all
#print axioms drained
end DroppedSites
