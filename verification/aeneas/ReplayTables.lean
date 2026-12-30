import WriterTables

/-! A parallel scan notes what each chunk of sections finds, and `replay` appends that to the tables of the file. -/
open Aeneas Aeneas.Std Result bald_gc_mark bald_gc_mark.bald_gc_closure
open bald_gc_section_scan (Chunk)
open bald_gc_pre (Writers)
open bald_gc_pre.directory (OffsetWriter)
open PartialLoop WriterTables ChunkTables
namespace ReplayTables
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- A loop that hands each item of a list to a step. What each step adds to a property of the items so far holds at the end of all of them. -/
theorem each {α W X Y : Type} {body : X → Result (ControlFlow X Y)} {it : X → core.slice.iter.Iter α} {w : X → W} {out : Y → W}
    {step : W → α → W → Prop} (P : List α → W → Prop)
    (good : ∀ x, Gives (body x) fun r => match r with
      | .done y => out y = w x ∧ (it x).slice.val.length ≤ (it x).i
      | .cont x' => ∃ e, (it x).slice.val[(it x).i]? = some e ∧ (it x').slice = (it x).slice ∧ (it x').i = (it x).i + 1 ∧ step (w x) e (w x'))
    (grow : ∀ xs e v v', P xs v → step v e v' → P (xs ++ [e]) v') {x : X} (first : (it x).i = 0) (start : P [] (w x)) :
    Gives (loop body x) fun y => P (it x).slice.val (out y) := by
  refine .loops (fun z => (it z).slice = (it x).slice ∧ P ((it x).slice.val.take (it z).i) (w z)) (fun z here => ?_) ⟨rfl,by rw [first]; exact start⟩
  obtain ⟨same,so_far⟩ := here
  refine (good z).imp fun r h => ?_
  cases r with
  | done y =>
    obtain ⟨is,past⟩ := h
    rw [same] at past
    rw [List.take_of_length_le past] at so_far
    show P _ (out y)
    rw [is]; exact so_far
  | cont z' =>
    obtain ⟨e,there,keeps,on,go⟩ := h
    rw [same] at there
    refine ⟨keeps.trans same,?_⟩
    rw [on,List.take_add_one,there]
    exact grow _ _ _ _ so_far go

/-- What the chunk adds to the tables. The offsets are right if no sum overflows. -/
structure Appended (w : Writers) (c : Chunk) (w' : Writers) : Prop where
  next : w'.offsets.next.val = w.offsets.next.val + c.starts.val.length
  inside : w'.offsets.next.val ≤ w'.offsets.offsets.val.length
  before : ∀ k < w.offsets.next.val, w'.offsets.offsets.val[k]? = w.offsets.offsets.val[k]?
  after : ∀ (k : Nat) (s : Std.U32), c.starts.val[k]? = some s → w.edges.initialized.val + s.val ≤ Std.Usize.max →
    ∃ n : Std.U32, w'.offsets.offsets.val[w.offsets.next.val + k]? = some n ∧ n.val = (w.edges.initialized.val + s.val) % 2^32
  filled : w'.edges.initialized.val = w.edges.initialized.val + c.edges.val.length
  fits : w'.edges.initialized.val ≤ w'.edges.edges.val.length
  edges : w'.edges.edges.val.take w'.edges.initialized.val = w.edges.edges.val.take w.edges.initialized.val ++ c.edges.val
  referenced : marked w'.referenced.words.val = marked w.referenced.words.val ∪ members (c.referenced.val.map (·.val))
  collectable : marked w'.collectable.words.val = marked w.collectable.words.val ∪ members (c.collectable.val.map (·.val))
  /-- The bit tables keep their size. -/
  size : w'.referenced.words.val.length = w.referenced.words.val.length ∧ w'.collectable.words.val.length = w.collectable.words.val.length
  pinned : w'.pinned.val = w.pinned.val ++ c.pinned.val
  fdes : w'.fdes.val = w.fdes.val ++ c.fdes.val

theorem begin_exact (o : OffsetWriter) (n : Std.Usize) : Gives (OffsetWriter.begin_section o n) fun r =>
    o.next.val < o.offsets.val.length ∧ r.1.next.val = o.next.val + 1 ∧ r.1.offsets.val = o.offsets.val.set o.next.val (UScalar.cast .U32 n) := by
  intro r ran
  have pieces : ∃ t i, Slice.update o.offsets o.next (UScalar.cast .U32 n) = ok t ∧
      ((o.next + 1#usize : Result Std.Usize) = ok i ∨ Std.Usize.wrapping_add o.next 1#usize = i) ∧ r.1 = ⟨t,i⟩ := by
    simp only [OffsetWriter.begin_section,lift,bind_ok] at ran
    first
      | (obtain ⟨i,add,ran⟩ := bound ran
         obtain ⟨_,_,ran⟩ := bound ran
         obtain ⟨t,put,ran⟩ := bound ran
         exact ⟨t,i,put,.inl add,by rw [← ok_injective ran]⟩)
      | (obtain ⟨t,put,ran⟩ := bound ran
         exact ⟨t,_,put,.inr rfl,by rw [← ok_injective ran]⟩)
  obtain ⟨t,i,put,add,is⟩ := pieces
  obtain ⟨inside,t_⟩ := updated put
  rw [is]
  exact ⟨inside,next_up (by have := o.offsets.property; scalar_tac) add,t_⟩

theorem edge_exact (w : Writers) (e : bald_gc_edges.GcEdge) : Gives (Writers.Insts.Bald_gc_section_scanSink.edge w e) fun r =>
    ∃ x, r.1 = {w with edges := x} ∧ x.initialized.val = w.edges.initialized.val + 1 ∧ x.initialized.val ≤ x.edges.val.length ∧
      x.edges.val.take x.initialized.val = w.edges.edges.val.take w.edges.initialized.val ++ [e] := by
  intro r ran
  simp only [Writers.Insts.Bald_gc_section_scanSink.edge,bald_gc_pre.directory.EdgeWriter.push,lift,bind_ok] at ran
  obtain ⟨⟨ew,_⟩,wrote,ran⟩ := bound ran
  have pieces : ∃ t i, Slice.update w.edges.edges w.edges.initialized e = ok t ∧
      ((w.edges.initialized + 1#usize : Result Std.Usize) = ok i ∨ Std.Usize.wrapping_add w.edges.initialized 1#usize = i) ∧ ew = ⟨t,i⟩ := by
    obtain ⟨t,put,wrote⟩ := bound wrote
    first
      | (obtain ⟨i,add,wrote⟩ := bound wrote
         exact ⟨t,i,put,.inl add,(Prod.mk.inj (ok_injective wrote)).1.symm⟩)
      | exact ⟨t,_,put,.inr rfl,(Prod.mk.inj (ok_injective wrote)).1.symm⟩
  obtain ⟨t,i,put,add,rfl⟩ := pieces
  obtain ⟨inside,t_⟩ := updated put
  have i_ := next_up (by have := w.edges.edges.property; scalar_tac) add
  refine ⟨⟨t,i⟩,by rw [← ok_injective ran],i_,by dsimp only; rw [t_,List.length_set,i_]; exact inside,?_⟩
  dsimp only
  rw [t_,i_,List.take_add_one,List.getElem?_set_self inside,List.take_set_of_le le_rfl]
  rfl

private theorem more (l : List Std.U32) (e : Std.U32) (n : Nat) (h : n = e.val) (S : Set Nat) :
    insert n (S ∪ members (l.map (·.val))) = S ∪ members ((l ++ [e]).map (·.val)) := by
  rw [List.map_append,List.map_singleton,added,h,Set.union_insert]

/-- The tables and vectors as the loops of `replay` pass them around. -/
private abbrev Loop (B : Type) := B × Slice Std.U32 × Std.Usize × Slice bald_gc_edges.GcEdge × Std.Usize × Slice Std.U64 × Std.Usize ×
  Slice Std.U64 × Std.Usize × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32

private def back {B : Type} (x : Loop B) : Writers :=
  ⟨⟨x.2.1,x.2.2.1⟩,⟨x.2.2.2.1,x.2.2.2.2.1⟩,⟨x.2.2.2.2.2.1,x.2.2.2.2.2.2.1⟩,⟨x.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.1⟩,
    x.2.2.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.2.2.1,x.2.2.2.2.2.2.2.2.2.2.2⟩

/-- The same at the end of a loop. -/
private def last {B : Type} (y : Slice Std.U32 × Std.Usize × Slice bald_gc_edges.GcEdge × Std.Usize × Slice Std.U64 × Std.Usize ×
    Slice Std.U64 × Std.Usize × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × alloc.vec.Vec Std.U32 × B) : Writers :=
  ⟨⟨y.1,y.2.1⟩,⟨y.2.2.1,y.2.2.2.1⟩,⟨y.2.2.2.2.1,y.2.2.2.2.2.1⟩,⟨y.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.1⟩,
    y.2.2.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.2.2.1,y.2.2.2.2.2.2.2.2.2.2.1⟩

private theorem sum_exact {base start : Std.Usize} {n : Std.Usize} (h : (base + start : Result Std.Usize) = ok n ∨ Std.Usize.wrapping_add base start = n)
    (room : base.val + start.val ≤ Std.Usize.max) : n.val = base.val + start.val := by
  obtain ⟨z,add,wadd,is⟩ := Straight.plusSize base start room
  rcases h with h | h
  · rw [add] at h; rw [← ok_injective h,is]
  · rw [wadd] at h; rw [← h,is]

private theorem starts_exact (starts : Slice Std.U32) (base : Std.Usize) (f) (o : OffsetWriter) :
    Gives (bald_gc_pre.replay_loop0 ⟨starts,0⟩ f o.offsets o.next base) fun r =>
      r.2.1.val = o.next.val + starts.val.length ∧ (o.next.val ≤ o.offsets.val.length → r.2.1.val ≤ r.1.val.length) ∧
      (∀ k < o.next.val, r.1.val[k]? = o.offsets.val[k]?) ∧
      ∀ (k : Nat) (s : Std.U32), starts.val[k]? = some s → base.val + s.val ≤ Std.Usize.max →
        ∃ n : Std.U32, r.1.val[o.next.val + k]? = some n ∧ n.val = (base.val + s.val) % 2^32 := by
  unfold bald_gc_pre.replay_loop0
  refine each (it := fun (x : core.slice.iter.Iter Std.U32 × (Slice Std.U32 → Slice Std.U32) × Slice Std.U32 × Std.Usize) => x.1)
    (w := fun x => (⟨x.2.2.1,x.2.2.2⟩ : OffsetWriter)) (out := fun (y : Slice Std.U32 × Std.Usize × (Slice Std.U32 → Slice Std.U32)) => (⟨y.1,y.2.1⟩ : OffsetWriter))
    (step := fun a s b => ∃ n : Std.Usize, (base.val + s.val ≤ Std.Usize.max → n.val = base.val + s.val) ∧ a.next.val < a.offsets.val.length ∧
      b.next.val = a.next.val + 1 ∧ b.offsets.val = a.offsets.val.set a.next.val (UScalar.cast .U32 n))
    (fun xs b => b.next.val = o.next.val + xs.length ∧ (o.next.val ≤ o.offsets.val.length → b.next.val ≤ b.offsets.val.length) ∧
      (∀ k < o.next.val, b.offsets.val[k]? = o.offsets.val[k]?) ∧
      ∀ (k : Nat) (s : Std.U32), xs[k]? = some s → base.val + s.val ≤ Std.Usize.max →
        ∃ n : Std.U32, b.offsets.val[o.next.val + k]? = some n ∧ n.val = (base.val + s.val) % 2^32)
    (fun x => ?_) (fun xs e a b here go => ?_) rfl ⟨by simp,by simp,by simp,by simp⟩
  · obtain ⟨it,f,s,i⟩ := x
    unfold bald_gc_pre.replay_loop0.body
    refine .step fun r next => ?_
    obtain ⟨o',it'⟩ := r
    obtain ⟨keeps,ends,goes⟩ := next_element _ next
    dsimp only at keeps ends goes
    cases o' with
    | none => exact .ret ⟨rfl,(ends rfl).1⟩
    | some e =>
      obtain ⟨there,on⟩ := goes e rfl
      simp only [lift,bind_ok]
      intro z ran
      have pieces : ∃ n : Std.Usize, ((base + UScalar.cast .Usize e : Result Std.Usize) = ok n ∨ Std.Usize.wrapping_add base (UScalar.cast .Usize e) = n) ∧
          ∃ r, OffsetWriter.begin_section ⟨s,i⟩ n = ok r ∧ z = .cont (it',fun s1 => f (r.2 {r.1 with offsets := s1}).offsets,r.1.offsets,r.1.next) := by
        first
          | (obtain ⟨n,add,ran⟩ := bound ran
             obtain ⟨r,began,ran⟩ := bound ran
             exact ⟨n,.inl add,r,began,(ok_injective ran).symm⟩)
          | (obtain ⟨r,began,ran⟩ := bound ran
             exact ⟨_,.inr rfl,r,began,(ok_injective ran).symm⟩)
      obtain ⟨n,add,r,began,rfl⟩ := pieces
      exact ⟨e,there,keeps,on,n,fun room => by simpa using sum_exact add (by simpa using room),begin_exact _ _ r began⟩
  · obtain ⟨count,fits,old,new⟩ := here
    obtain ⟨n,sum,inside,next,is⟩ := go
    refine ⟨by rw [next,count,List.length_append]; rfl,fun _ => by rw [next,is,List.length_set]; exact inside,fun k low => ?_,fun k s at_ room => ?_⟩
    · rw [is,List.getElem?_set_ne (by omega)]; exact old k low
    · by_cases here : k < xs.length
      · rw [List.getElem?_append_left here] at at_
        rw [is,List.getElem?_set_ne (by omega)]
        exact new k s at_ room
      · rw [List.getElem?_append_right (by omega)] at at_
        obtain ⟨zero,eq⟩ : k - xs.length = 0 ∧ e = s := by
          cases h : k - xs.length with
          | zero => rw [h] at at_; exact ⟨rfl,Option.some.inj at_⟩
          | succ _ => rw [h] at at_; cases at_
        subst eq
        refine ⟨UScalar.cast .U32 n,?_,by rw [UScalar.cast_val_eq,sum room]; rfl⟩
        rw [is,show o.next.val + k = a.next.val by omega,List.getElem?_set_self inside]

/-- One round of the loops that hand the items to `Writers`. -/
local macro "round_ " body:ident : tactic => `(tactic| (
  intro x
  obtain ⟨it,f,s,i,s1,i1,s2,i2,s3,i3,v,v1,v2⟩ := x
  unfold $body
  refine Gives.step fun r next => ?_
  obtain ⟨o,it'⟩ := r
  obtain ⟨keeps,ends,goes⟩ := next_element _ next
  dsimp only at keeps ends goes
  cases o with
  | none => exact Gives.ret ⟨rfl,(ends rfl).1⟩
  | some e =>
    obtain ⟨there,on⟩ := goes e rfl
    simp only [lift,bind_ok]
    refine Gives.step fun r ran => ?_
    obtain ⟨w',b⟩ := r
    exact Gives.ret ⟨e,there,keeps,on,b,ran⟩))

private theorem edges_loop (items : Slice bald_gc_edges.GcEdge) (f) (w : Writers) (fits : w.edges.initialized.val ≤ w.edges.edges.val.length) :
    Gives (bald_gc_pre.replay_loop1 ⟨items,0⟩ f w.offsets.offsets w.offsets.next w.edges.edges w.edges.initialized w.referenced.words w.referenced.bit_count
      w.collectable.words w.collectable.bit_count w.pinned w.fdes w.personalities) fun y => ∃ x, last y = {w with edges := x} ∧
        x.initialized.val = w.edges.initialized.val + items.val.length ∧ x.initialized.val ≤ x.edges.val.length ∧
        x.edges.val.take x.initialized.val = w.edges.edges.val.take w.edges.initialized.val ++ items.val := by
  unfold bald_gc_pre.replay_loop1
  refine each (it := fun x => Prod.fst x) (w := fun x => back x.2) (out := last)
    (step := fun a e b => ∃ g, Writers.Insts.Bald_gc_section_scanSink.edge a e = ok (b,g))
    (fun xs b => ∃ x, b = {w with edges := x} ∧ x.initialized.val = w.edges.initialized.val + xs.length ∧ x.initialized.val ≤ x.edges.val.length ∧
      x.edges.val.take x.initialized.val = w.edges.edges.val.take w.edges.initialized.val ++ xs)
    (by round_ bald_gc_pre.replay_loop1.body) (fun xs e a b here go => ?_) rfl ⟨w.edges,rfl,by simp,fits,by simp⟩
  obtain ⟨x,rfl,count,_,held⟩ := here
  obtain ⟨g,ran⟩ := go
  obtain ⟨y,is,one,fits,grown⟩ := edge_exact _ e _ ran
  dsimp only at is one grown
  exact ⟨y,is,by rw [one,count,List.length_append]; rfl,fits,by rw [grown,held,List.append_assoc]⟩

private theorem referenced_loop (items : Slice Std.U32) (f) (w : Writers) :
    Gives (bald_gc_pre.replay_loop2 ⟨items,0⟩ f w.offsets.offsets w.offsets.next w.edges.edges w.edges.initialized w.referenced.words w.referenced.bit_count
      w.collectable.words w.collectable.bit_count w.pinned w.fdes w.personalities) fun y => ∃ x, last y = {w with referenced := x} ∧
        marked x.words.val = marked w.referenced.words.val ∪ members (items.val.map (·.val)) ∧ x.words.val.length = w.referenced.words.val.length := by
  unfold bald_gc_pre.replay_loop2
  refine each (it := fun x => Prod.fst x) (w := fun x => back x.2) (out := last)
    (step := fun a (e : Std.U32) b => ∃ g, Writers.Insts.Bald_gc_section_scanSink.referenced a (UScalar.cast .Usize e) = ok (b,g))
    (fun xs b => ∃ x, b = {w with referenced := x} ∧ marked x.words.val = marked w.referenced.words.val ∪ members (xs.map (·.val)) ∧
      x.words.val.length = w.referenced.words.val.length)
    (by round_ bald_gc_pre.replay_loop2.body) (fun xs e a b here go => ?_) rfl ⟨w.referenced,rfl,by simp [members],rfl⟩
  obtain ⟨x,rfl,held,size⟩ := here
  obtain ⟨g,ran⟩ := go
  unfold Writers.Insts.Bald_gc_section_scanSink.referenced at ran
  obtain ⟨⟨y,_⟩,wrote,ran⟩ := bound ran
  refine ⟨y,(Prod.mk.inj (ok_injective ran)).1.symm,?_,(mark_size _ _ _ wrote).trans size⟩
  have := mark_exact _ _ _ wrote
  dsimp only at this
  rw [this,held]
  exact more xs e _ (by simp) _

private theorem collectable_loop (items : Slice Std.U32) (f) (w : Writers) :
    Gives (bald_gc_pre.replay_loop3 ⟨items,0⟩ f w.offsets.offsets w.offsets.next w.edges.edges w.edges.initialized w.referenced.words w.referenced.bit_count
      w.collectable.words w.collectable.bit_count w.pinned w.fdes w.personalities) fun y => ∃ x, last y = {w with collectable := x} ∧
        marked x.words.val = marked w.collectable.words.val ∪ members (items.val.map (·.val)) ∧ x.words.val.length = w.collectable.words.val.length := by
  unfold bald_gc_pre.replay_loop3
  refine each (it := fun x => Prod.fst x) (w := fun x => back x.2) (out := last)
    (step := fun a (e : Std.U32) b => ∃ g, Writers.Insts.Bald_gc_section_scanSink.collectable a (UScalar.cast .Usize e) = ok (b,g))
    (fun xs b => ∃ x, b = {w with collectable := x} ∧ marked x.words.val = marked w.collectable.words.val ∪ members (xs.map (·.val)) ∧
      x.words.val.length = w.collectable.words.val.length)
    (by round_ bald_gc_pre.replay_loop3.body) (fun xs e a b here go => ?_) rfl ⟨w.collectable,rfl,by simp [members],rfl⟩
  obtain ⟨x,rfl,held,size⟩ := here
  obtain ⟨g,ran⟩ := go
  unfold Writers.Insts.Bald_gc_section_scanSink.collectable at ran
  obtain ⟨⟨y,_⟩,wrote,ran⟩ := bound ran
  refine ⟨y,(Prod.mk.inj (ok_injective ran)).1.symm,?_,(mark_size _ _ _ wrote).trans size⟩
  have := mark_exact _ _ _ wrote
  dsimp only at this
  rw [this,held]
  exact more xs e _ (by simp) _

private theorem pinned_loop (items : Slice Std.U32) (f) (w : Writers) :
    Gives (bald_gc_pre.replay_loop4 ⟨items,0⟩ f w.offsets.offsets w.offsets.next w.edges.edges w.edges.initialized w.referenced.words w.referenced.bit_count
      w.collectable.words w.collectable.bit_count w.pinned w.fdes w.personalities) fun y => ∃ x, last y = {w with pinned := x} ∧
        x.val = w.pinned.val ++ items.val := by
  unfold bald_gc_pre.replay_loop4
  refine each (it := fun x => Prod.fst x) (w := fun x => back x.2) (out := last)
    (step := fun a e b => ∃ g, Writers.Insts.Bald_gc_section_scanSink.pin a e = ok (b,g))
    (fun xs b => ∃ x, b = {w with pinned := x} ∧ x.val = w.pinned.val ++ xs)
    (by round_ bald_gc_pre.replay_loop4.body) (fun xs e a b here go => ?_) rfl ⟨w.pinned,rfl,by simp⟩
  obtain ⟨x,rfl,held⟩ := here
  obtain ⟨g,ran⟩ := go
  unfold Writers.Insts.Bald_gc_section_scanSink.pin at ran
  obtain ⟨y,push,ran⟩ := bound ran
  exact ⟨y,(Prod.mk.inj (ok_injective ran)).1.symm,by rw [pushed _ push,held,List.append_assoc]⟩

private theorem personalities_loop (items : Slice Std.U32) (f) (w : Writers) :
    Gives (bald_gc_pre.replay_loop5 ⟨items,0⟩ f w.offsets.offsets w.offsets.next w.edges.edges w.edges.initialized w.referenced.words w.referenced.bit_count
      w.collectable.words w.collectable.bit_count w.pinned w.fdes w.personalities) fun y => ∃ x, last y = {w with personalities := x} := by
  unfold bald_gc_pre.replay_loop5
  refine each (it := fun x => Prod.fst x) (w := fun x => back x.2) (out := last)
    (step := fun a e b => ∃ g, Writers.Insts.Bald_gc_section_scanSink.personality a e = ok (b,g))
    (fun _ b => ∃ x, b = {w with personalities := x})
    (by round_ bald_gc_pre.replay_loop5.body) (fun xs e a b here go => ?_) rfl ⟨w.personalities,rfl⟩
  obtain ⟨x,rfl⟩ := here
  obtain ⟨g,ran⟩ := go
  unfold Writers.Insts.Bald_gc_section_scanSink.personality at ran
  obtain ⟨y,_,ran⟩ := bound ran
  exact ⟨y,(Prod.mk.inj (ok_injective ran)).1.symm⟩

/-- `replay` appends all lists of the chunk to the tables, and changes nothing that was there. -/
theorem replay_exact (chunk : Chunk) (w : Writers) (fits : w.edges.initialized.val ≤ w.edges.edges.val.length)
    (inside : w.offsets.next.val ≤ w.offsets.offsets.val.length) : Gives (bald_gc_pre.replay chunk w) fun r => Appended w chunk r.1 := by
  have items {α : Type} (v : alloc.vec.Vec α) : alloc.vec.IntoIteratorSharedVec.into_iter v = ok ⟨alloc.vec.Vec.deref v,0⟩ := rfl
  unfold bald_gc_pre.replay
  simp only [bald_gc_pre.directory.EdgeWriter.len,items,bind_ok]
  refine .step fun r0 one => ?_
  obtain ⟨s,i,f0⟩ := r0
  obtain ⟨count,within,old,new⟩ := starts_exact _ _ _ _ _ one
  dsimp only at count within old new ⊢
  refine .step fun r1 two => ?_
  obtain ⟨x1,is1,filled,fits1,edges⟩ := edges_loop (alloc.vec.Vec.deref chunk.edges) _ {w with offsets := ⟨s,i⟩} fits r1 two
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,f1⟩ := r1
  dsimp only at is1 filled fits1 edges ⊢
  refine .step fun r2 three => ?_
  have three := referenced_loop (alloc.vec.Vec.deref chunk.referenced) _ ⟨⟨a1,a2⟩,⟨a3,a4⟩,⟨a5,a6⟩,⟨a7,a8⟩,a9,a10,a11⟩ r2 three
  obtain ⟨x2,is2,marks2,size2⟩ := three
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,f2⟩ := r2
  dsimp only at is2 marks2 size2 ⊢
  refine .step fun r3 four => ?_
  have four := collectable_loop (alloc.vec.Vec.deref chunk.collectable) _ ⟨⟨b1,b2⟩,⟨b3,b4⟩,⟨b5,b6⟩,⟨b7,b8⟩,b9,b10,b11⟩ r3 four
  obtain ⟨x3,is3,marks3,size3⟩ := four
  obtain ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,f3⟩ := r3
  dsimp only at is3 marks3 size3 ⊢
  refine .step fun r4 five => ?_
  have five := pinned_loop (alloc.vec.Vec.deref chunk.pinned) _ ⟨⟨c1,c2⟩,⟨c3,c4⟩,⟨c5,c6⟩,⟨c7,c8⟩,c9,c10,c11⟩ r4 five
  obtain ⟨x4,is4,pinned⟩ := five
  obtain ⟨d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,f4⟩ := r4
  dsimp only at is4 pinned ⊢
  refine .step fun r5 six => ?_
  unfold Writers.Insts.Bald_gc_section_scanSink.fdes at six
  obtain ⟨x5,extend,six⟩ := bound six
  have words := extended_words extend
  obtain ⟨w5,f5⟩ := r5
  have is5 := (Prod.mk.inj (ok_injective six)).1
  dsimp only at is5 words ⊢
  refine .step fun r6 seven => ?_
  have seven := personalities_loop (alloc.vec.Vec.deref chunk.personalities) _ w5 r6 seven
  obtain ⟨x6,is6⟩ := seven
  obtain ⟨e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,f6⟩ := r6
  refine .ret ?_
  have whole : (⟨⟨e1,e2⟩,⟨e3,e4⟩,⟨e5,e6⟩,⟨e7,e8⟩,e9,e10,e11⟩ : Writers) = ⟨⟨s,i⟩,x1,x2,x3,x4,x5,x6⟩ := by
    refine Eq.trans is6 ?_
    rw [← is5]
    simp only [last,Writers.mk.injEq] at is1 is2 is3 is4 ⊢
    simp_all
  have at2 : a5 = w.referenced.words := by have := congrArg (·.referenced.words) is1; exact this
  have at3 : b7 = w.collectable.words := by
    have one := congrArg (·.collectable.words) is1
    have two := congrArg (·.collectable.words) is2
    exact two.trans one
  have at4 : c9 = w.pinned := by
    have one := congrArg (·.pinned) is1
    have two := congrArg (·.pinned) is2
    have three := congrArg (·.pinned) is3
    exact three.trans (two.trans one)
  have at5 : d10 = w.fdes := by
    have one := congrArg (·.fdes) is1
    have two := congrArg (·.fdes) is2
    have three := congrArg (·.fdes) is3
    have four := congrArg (·.fdes) is4
    exact four.trans (three.trans (two.trans one))
  show Appended w chunk ⟨⟨e1,e2⟩,⟨e3,e4⟩,⟨e5,e6⟩,⟨e7,e8⟩,e9,e10,e11⟩
  rw [whole]
  have same {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  rw [same] at count filled edges marks2 marks3 pinned words
  simp only [same] at new
  exact ⟨count,within inside,old,new,filled,fits1,edges,marks2.trans (by rw [at2]),marks3.trans (by rw [at3]),
    ⟨size2.trans (by rw [at2]),size3.trans (by rw [at3])⟩,pinned.trans (by rw [at4]),words.trans (by rw [at5])⟩

#print axioms replay_exact
end ReplayTables
