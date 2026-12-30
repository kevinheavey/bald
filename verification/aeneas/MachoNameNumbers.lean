import MachoNameInsert
import IteratorStream

/-! One thread numbers the names of all members in the order in which they come first, and finds them again. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_archive_numbers
open MachoNameTable MachoNameInsert
namespace MachoNameNumbers
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The slots of one thread -/

abbrev Row := alloc.vec.Vec Std.U64
abbrev row := alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots

variable {κ : Type}

/-- What the slots say, where all that they hold are numbers. -/
structure Says (N : Names κ) (hash : Nat → Nat) (v : Row) (A : Slots) : Prop where
  size : v.val.length = N.n
  slot : ∀ s < N.n, ∃ x, v.val[s]? = some x ∧ match A s with | none => x = table.EMPTY | some p => Held hash x p

variable {N : Names κ} {hash : Nat → Nat}

theorem Says.write {v : Row} {A : Slots} (h : Says N hash v A) {s : Std.Usize} {x : Std.U64} {p : Nat} (held : Held hash x p) :
    Says N hash (v.set s x) (Function.update A s.val (some p)) := by
  refine ⟨by simp [h.size],fun t lt => ?_⟩
  by_cases c : t = s.val
  · subst c; exact ⟨x,by simp [h.size,lt],by simpa using held⟩
  · obtain ⟨y,e,rest⟩ := h.slot t lt
    exact ⟨y,by simp [List.getElem?_set,Ne.symm c,e],by simpa [c] using rest⟩

theorem update_same {A : Slots} {s : Nat} {x : Option Nat} (h : A s = x) : Function.update A s x = A := by rw [← h,Function.update_eq_self]

/-- One thread's table is as `insert` needs it. -/
theorem contract (hashed : Hashed N hash) (limit : Nat) : Contract row N hash limit (fun A B => A = B) (Says N hash) where
  refl _ := rfl
  trans := Eq.trans
  safe e good u := e ▸ ⟨.refl,good,u⟩
  count {w A} m := ⟨_,rfl,by simp [m.size]⟩
  load {w A s} m _ u lt := by
    obtain ⟨x,e,what⟩ := m.slot s.val lt
    refine ⟨x,w,A,by simp [table.Slots.load,alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots.load,alloc.vec.Vec.index_usize,e],m,rfl,?_⟩
    cases a : A s.val with
    | none => simp only [a] at what; exact .inl what
    | some p => simp only [a] at what; exact .inr ⟨p,p,what,u _ _ lt a,rfl,Nat.le_refl _,rfl⟩
  claim {w A s new p} m _ u lt held := by
    obtain ⟨x,e,what⟩ := m.slot s.val lt
    cases a : A s.val with
    | none =>
      simp only [a] at what; subst what
      exact ⟨table.EMPTY,w.set s new,A,by simp [alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots.claim,alloc.vec.Vec.index_usize,alloc.vec.Vec.index_mut_usize,e],
        rfl,.inl ⟨rfl,a,m.write held⟩⟩
    | some q =>
      simp only [a] at what
      exact ⟨x,w,A,by simp [alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots.claim,alloc.vec.Vec.index_usize,e,what.not_empty],rfl,.inr ⟨q,what,a,m⟩⟩
  lower {w A s new p q} m _ u lt held a same := by
    obtain ⟨x,e,what⟩ := m.slot s.val lt
    simp only [a] at what
    have order : new.val < x.val ↔ p < q := by rw [held.2,what.2,MachoNameInsert.code,MachoNameInsert.code,hashed.same same]; omega
    by_cases l : p < q
    · refine ⟨w.set s new,A,q,by simp [alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots.lower,alloc.vec.Vec.index_usize,alloc.vec.Vec.index_mut_usize,e,order.mpr l],rfl,a,?_⟩
      rw [Nat.min_eq_right (by omega)]; exact m.write held
    · refine ⟨w,A,q,by simp [alloc.vec.VecU64.Insts.Bald_macho_archive_numbersTableSlots.lower,alloc.vec.Vec.index_usize,e,show ¬ new.val < x.val from fun h => l (order.mp h)],rfl,a,?_⟩
      rw [Nat.min_eq_left (by omega),update_same a]; exact m

/-! ## Names -/

/-- Names of Bald: each has a hash, and two are the same if their bytes are. -/
structure Named {T : Type} [DecidableEq T] (inst : table.Name T) (H : T → Nat) : Prop where
  hash : ∀ t, ∃ h, inst.hash t = ok h ∧ h.val = H t
  is : ∀ a b, inst.is a b = ok (decide (a = b))

variable {T : Type} [DecidableEq T] {inst : table.Name T} {H : T → Nat}

/-- The names of a table with the names `l`, and `d` for all other numbers. -/
@[reducible] def listed (n : Nat) (some_ : 0 < n) (H : T → Nat) (l : List T) (d : T) : Names T :=
  ⟨n,fun i => (l[i]?).getD d,fun i => H ((l[i]?).getD d),some_,fun e => congrArg H e⟩

theorem listed_hashed (named : Named inst H) {n : Nat} {some_ : 0 < n} {l : List T} {d : T} :
    Hashed (listed n some_ H l d) fun i => H ((l[i]?).getD d) where
  home _ := rfl
  small p := by
    obtain ⟨h,_,e⟩ := named.hash ((l[p]?).getD d)
    rw [← e]; have := h.bv.isLt; simpa using this
  same e := by simp only at e; rw [e]

/-- **A finished table.** Each name of the list has a slot with its number, and nothing else is there. -/
structure Table (n : Nat) (some_ : 0 < n) (H : T → Nat) (l : List T) (v : Row) (A : Slots) : Prop where
  good : ∀ d, Good (listed n some_ H l d) A
  under : ∀ s p, s < n → A s = some p → p < l.length
  rows : ∀ d, Says (listed n some_ H l d) (fun i => H ((l[i]?).getD d)) v A
  all : ∀ i < l.length, ∃ s < n, A s = some i

/-- What `number_all` has after the definitions `done`, each with its member. -/
structure Fits (n : Nat) (some_ : 0 < n) (H : T → Nat) (done_ : List (Nat × T)) (x : table.Numbered T) : Prop where
  names : x.names.val = firsts [] (done_.map (·.2))
  table : ∃ A, Table n some_ H x.names.val x.slots A
  ids : x.ids.val.map (·.val) = done_.map fun d => x.names.val.idxOf d.2
  definers : x.definers.val.map (·.val) = x.names.val.map fun t => ((done_.find? (·.2 == t)).map (·.1)).getD 0

theorem Fits.nodup {n : Nat} {some_ : 0 < n} {done_ : List (Nat × T)} {x : table.Numbered T} (h : Fits n some_ H done_ x) : x.names.val.Nodup := by
  have := firsts_nodup (done_.map (·.2)) [] .nil
  rw [h.names]; simpa using this

theorem Fits.mem {n : Nat} {some_ : 0 < n} {done_ : List (Nat × T)} {x : table.Numbered T} (h : Fits n some_ H done_ x) {t : T} :
    t ∈ x.names.val ↔ t ∈ done_.map (·.2) := by
  have := mem_firsts (n := t) (done_.map (·.2)) []
  rw [h.names]; simpa using this

theorem Fits.few {n : Nat} {some_ : 0 < n} {done_ : List (Nat × T)} {x : table.Numbered T} (h : Fits n some_ H done_ x) : x.names.val.length ≤ done_.length := by
  rw [show done_.length = (done_.map (·.2)).length by simp]
  exact List.Subperm.length_le (List.subperm_of_subset h.nodup fun _ m => h.mem.mp m)

omit [DecidableEq T] in
theorem listed_get {n : Nat} {some_ : 0 < n} {l : List T} {d t : T} {i : Nat} (h : l[i]? = some t) : (listed n some_ H l d).name i = t := by simp [h]

omit [DecidableEq T] in
/-- A name's slot, and its number. -/
theorem Table.find {n : Nat} {some_ : 0 < n} {l : List T} {v : Row} {A : Slots} (h : Table n some_ H l v A) {s i : Nat} (lt : s < n) (a : A s = some i) :
    ∃ x, v.val[s]? = some x ∧ ∃ k, table.number x = ok k ∧ k.val = i := by
  obtain ⟨t,_⟩ := List.getElem?_eq_some_iff.mp (List.getElem?_eq_getElem (h.under s i lt a))
  obtain ⟨x,e,what⟩ := (h.rows l[i]).slot s lt
  simp only [a] at what
  exact ⟨x,e,number_is what⟩

omit [DecidableEq T] in
/-- What a table says is the same for more names, as long as it has no others. -/
theorem listed_more {n : Nat} {some_ : 0 < n} {l l' : List T} {d d' : T} {w : Row} {B : Slots} {limit : Nat} (good : Good (listed n some_ H l d) B)
    (rows : Says (listed n some_ H l d) (fun i => H ((l[i]?).getD d)) w B) (u : ∀ s p, s < n → B s = some p → p < limit)
    (same : ∀ p < limit, (l'[p]?).getD d' = (l[p]?).getD d) :
    Good (listed n some_ H l' d') B ∧ Says (listed n some_ H l' d') (fun i => H ((l'[i]?).getD d')) w B := by
  refine ⟨good.congr u rfl fun p lt => ⟨same p lt,congrArg H (same p lt)⟩,rows.size,fun s lt => ?_⟩
  obtain ⟨x,e,what⟩ := rows.slot s lt
  refine ⟨x,e,?_⟩
  cases b : B s with
  | none => simpa [b] using what
  | some p =>
    simp only [b] at what ⊢
    exact ⟨what.1,by rw [what.2]; simp only [same p (u s p lt b)]⟩

/-- **One definition.** -/
theorem step_is (named : Named inst H) {n : Nat} {some_ : 0 < n} (pow : ∃ k, n = 2^k) (fits : n ≤ Std.Usize.max) {done_ : List (Nat × T)}
    (room : done_.length+1 < n) (small : done_.length+1 < 2^32) {x : table.Numbered T} (h : Fits n some_ H done_ x) (member : Std.Usize) {s : Slice T} {i : Nat} {t : T} {ts : List T} (at_ : s.val.drop i = t :: ts) :
    ∃ x', table.number_member_loop.body inst member ⟨s,i⟩ x = ok (cont (⟨s,i+1⟩,x')) ∧ s.val.drop (i+1) = ts ∧ Fits n some_ H (done_ ++ [(member.val,t)]) x' := by
  obtain ⟨item,rest,_⟩ := LoopRounds.item s i t ts at_
  obtain ⟨A,tab⟩ := h.table
  have few := h.few
  obtain ⟨hv,hash,hval⟩ := named.hash t
  have hashed := listed_hashed (n := n) (some_ := some_) (l := x.names.val) (d := t) named
  have last : (x.names.val[x.names.val.length]?).getD t = t := by simp
  obtain ⟨new,_,newval⟩ := entry_is (h := hv) (p := x.names.len) (by simp; omega)
  obtain ⟨mask,_,_,mval⟩ := Straight.minusSize (UScalar.ofNatCore n (by have : Std.Usize.max < 2^UScalarTy.Usize.numBits := by simp [Std.Usize.max,Std.Usize.numBits]
                                                                        omega) : Std.Usize) 1#usize (by simp; omega)
  have tells : ∀ j : Std.Usize, j.val < x.names.val.length → (table.number_member.closure.Insts.CoreOpsFunctionFnTupleUsizeBool inst).call (x.names,t) j =
      ok (decide ((listed n some_ H x.names.val t).name j.val = (listed n some_ H x.names.val t).name x.names.val.length)) := by
    intro j lt
    simp [table.number_member.closure.Insts.CoreOpsFunctionFnTupleUsizeBool,table.number_member.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call,
      alloc.vec.Vec.index_usize,List.getElem?_eq_getElem lt,named.is]
  obtain ⟨slot,w,B,run,rows,put⟩ := insert_is (contract hashed x.names.val.length) hashed (p := x.names.val.length) pow (mask := mask) (by rw [mval]; simp; omega) fits tells
    (by rw [hval,last]) ⟨by omega,by rw [newval,hval]; simp⟩ (show x.names.val.length < n by omega) (place := x.names.len) (by simp) (tab.rows t) (tab.good t) tab.under
  obtain ⟨lt,q,qle,bq,qname⟩ := put.entered
  simp only [last] at qname
  obtain ⟨y,yat,what⟩ := rows.slot slot.val lt
  simp only [bq] at what
  obtain ⟨id,number,idval⟩ := number_is what
  have room' : x.names.val.length < Std.Usize.max := by omega
  obtain ⟨ids,push3,ids3⟩ := Straight.result (alloc.vec.Vec.push_spec x.ids (UScalar.cast .U32 id) (by
    have := congrArg List.length h.ids; simp at this; simp; omega))
  have cast : (UScalar.cast .U32 id : Std.U32).val = q := by
    rw [UScalar.cast_val_eq,idval]; simp only [UScalarTy.U32_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)
  -- The slots are as before, or the name is new.
  have cases_ : B = A ∨ A slot.val = none ∧ B = Function.update A slot.val (some x.names.val.length) := by
    obtain ⟨C,rfl,⟨e,_⟩ | ⟨free,e⟩ | ⟨q',a,_,e⟩⟩ := put.how
    · exact .inl e
    · exact .inr ⟨free,e⟩
    · left; rw [e,Nat.min_eq_left (Nat.le_of_lt (tab.under _ _ lt a)),update_same a]
  rcases cases_ with rfl | ⟨free,eq⟩
  · have small' : q < x.names.val.length := tab.under _ _ lt bq
    have there : x.names.val[q]? = some t := by
      rw [List.getElem?_eq_getElem small'] at qname ⊢; simpa using qname
    have known : t ∈ x.names.val := List.mem_of_getElem? there
    refine ⟨{ x with slots := w, ids },?_,rest,?_,⟨B,⟨tab.good,tab.under,fun d => ?_,tab.all⟩⟩,?_,?_⟩
    · have ne : id ≠ x.names.len := fun e => by rw [e] at idval; simp at idval; omega
      simp [table.number_member_loop.body,item,hash,run,alloc.vec.Vec.index_usize,yat,number,ne,push3,lift]
    · rw [List.map_append,List.map_singleton,firsts_more,← h.names]; simp [known]
    · exact (listed_more (tab.good t) rows tab.under fun p lt => by simp [List.getElem?_eq_getElem lt]).2
    · have : q = x.names.val.idxOf t := by
        obtain ⟨_,e⟩ := List.getElem?_eq_some_iff.mp there
        rw [← e]; exact (h.nodup.idxOf_getElem q small').symm
      simp only [ids3,List.map_append,List.map_singleton,cast,h.ids,this]
    · rw [h.definers]
      refine List.map_congr_left fun t' m => ?_
      have : (done_.find? (·.2 == t')).isSome := by
        obtain ⟨d,dm,e⟩ := List.mem_map.mp (h.mem.mp m)
        exact List.find?_isSome.mpr ⟨d,dm,by simpa using e⟩
      rw [List.find?_append,Option.or_of_isSome this]
  · have : q = x.names.val.length := by rw [eq] at bq; simpa using bq.symm
    subst this
    have new : t ∉ x.names.val := by
      intro m
      obtain ⟨j,jl,e⟩ := List.getElem_of_mem m
      obtain ⟨s',lt',a⟩ := tab.all j jl
      have ne : s' ≠ slot.val := fun e => by rw [e,free] at a; cases a
      exact ne (put.good.apart lt' lt (by rw [eq]; simpa [ne] using a) bq (by simp only [List.getElem?_eq_getElem jl,e]; simp))
    obtain ⟨names,push1,names1⟩ := Straight.result (alloc.vec.Vec.push_spec x.names t (by first | exact room' | simpa using room'))
    obtain ⟨definers,push2,definers2⟩ := Straight.result (alloc.vec.Vec.push_spec x.definers member (by
      have := congrArg List.length h.definers; simp at this; simp; omega))
    have under : ∀ s p, s < n → B s = some p → p < x.names.val.length+1 := by
      intro s p l b
      rw [eq] at b
      by_cases c : s = slot.val
      · subst c; simp at b; omega
      · simp only [ne_eq,c,not_false_eq_true,Function.update_of_ne] at b; have := tab.under s p l b; omega
    have more := fun d => listed_more (l' := x.names.val ++ [t]) (d' := d) put.good rows under fun p lt => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp lt with l | rfl
      · simp [List.getElem?_append_left l,List.getElem?_eq_getElem l]
      · simp
    refine ⟨{ slots := w, names, definers, ids },?_,rest,?_,⟨B,⟨?_,?_,?_,?_⟩⟩,?_,?_⟩
    · have e : id = x.names.len := UScalar.eq_of_val_eq (by rw [idval]; simp)
      simp only [table.number_member_loop.body,item,hash,run,alloc.vec.Vec.index_slice_index,alloc.vec.Vec.index_usize,alloc.vec.Vec.getElem?_Nat_eq,yat,number,e,push1,push2,
        push3,lift,bind_ok,bind_tc_ok,uncurry,ite_true]
      rw [← e,push3]; simp
    · rw [List.map_append,List.map_singleton,firsts_more,← h.names,names1]; simp [new]
    · intro d; rw [names1]; exact (more d).1
    · intro s p l b; rw [names1]; simpa using under s p l b
    · intro d; rw [names1]; exact (more d).2
    · intro i li
      rw [names1,List.length_append,List.length_singleton] at li
      rcases Nat.lt_succ_iff_lt_or_eq.mp li with l | rfl
      · obtain ⟨s',lt',a⟩ := tab.all i l
        have ne : s' ≠ slot.val := fun e => by rw [e,free] at a; cases a
        exact ⟨s',lt',by rw [eq]; simpa [ne] using a⟩
      · exact ⟨_,lt,bq⟩
    · simp only [ids3,names1,List.map_append,List.map_singleton,cast,h.ids]
      congr 1
      · refine List.map_congr_left fun d m => ?_
        rw [List.idxOf_append_of_mem (h.mem.mpr (List.mem_map_of_mem m))]
      · rw [List.idxOf_append_of_notMem new]; simp
    · simp only [definers2,names1,List.map_append,List.map_singleton,h.definers]
      congr 1
      · refine List.map_congr_left fun t' m => ?_
        have : (done_.find? (·.2 == t')).isSome := by
          obtain ⟨d,dm,e⟩ := List.mem_map.mp (h.mem.mp m)
          exact List.find?_isSome.mpr ⟨d,dm,by simpa using e⟩
        rw [List.find?_append,Option.or_of_isSome this]
      · have : done_.find? (·.2 == t) = none := by
          rw [List.find?_eq_none]
          intro d m e
          exact new (h.mem.mpr (List.mem_map.mpr ⟨d,m,by simpa using e⟩))
        simp [this]

/-- The definitions of one member. -/
theorem member_is (named : Named inst H) {n : Nat} {some_ : 0 < n} (pow : ∃ k, n = 2^k) (fits : n ≤ Std.Usize.max) (member : Std.Usize) (s : Slice T) :
    ∀ (todo : List T) (i : Nat) (done_ : List (Nat × T)) (x : table.Numbered T), s.val.drop i = todo → done_.length + todo.length < n → done_.length + todo.length < 2^32 →
      Fits n some_ H done_ x → ∃ x', table.number_member_loop inst ⟨s,i⟩ x member = ok x' ∧ Fits n some_ H (done_ ++ todo.map (member.val,·)) x' := by
  intro todo
  induction todo with
  | nil =>
    intro i done_ x at_ _ _ h
    refine ⟨x,?_,by simpa using h⟩
    rw [table.number_member_loop]
    exact LoopRounds.last (by simp [table.number_member_loop.body,LoopRounds.noItem s i at_])
  | cons t todo ih =>
    intro i done_ x at_ room small h
    simp only [List.length_cons] at room small
    obtain ⟨x1,body,rest,h1⟩ := step_is named pow fits (by omega) (by omega) h member at_
    obtain ⟨x2,run,h2⟩ := ih (i+1) _ x1 rest (by simp; omega) (by simp; omega) h1
    refine ⟨x2,?_,by simpa using h2⟩
    rw [table.number_member_loop] at run ⊢
    rw [← run]
    exact LoopRounds.more body

/-- The definitions of all members, each with its member. -/
def definitions (members : List (Slice T)) : List (Nat × T) := members.zipIdx.flatMap fun (s,m) => s.val.map (m,·)

open core.iter.adapters.enumerate in
theorem members_is (named : Named inst H) {n : Nat} {some_ : 0 < n} (pow : ∃ k, n = 2^k) (fits : n ≤ Std.Usize.max) (members : Slice (Slice T)) :
    ∀ (todo : List (Slice T)) (i : Std.Usize) (done_ : List (Nat × T)) (x : table.Numbered T), members.val.drop i.val = todo →
      done_.length + (todo.flatMap (·.val)).length < n → done_.length + (todo.flatMap (·.val)).length < 2^32 → Fits n some_ H done_ x →
      ∃ x', table.number_all_loop inst ⟨⟨members,i.val⟩,i⟩ x = ok x' ∧ Fits n some_ H (done_ ++ (todo.zipIdx i.val).flatMap fun (s,m) => s.val.map (m,·)) x' := by
  intro todo
  induction todo with
  | nil =>
    intro i done_ x at_ _ _ h
    refine ⟨x,?_,by simpa using h⟩
    rw [table.number_all_loop]
    exact LoopRounds.last (by simp [table.number_all_loop.body,IteratorEnumerate.next,LoopRounds.noItem members i.val at_])
  | cons s todo ih =>
    intro i done_ x at_ room small h
    simp only [List.flatMap_cons,List.length_append] at room small
    obtain ⟨item,rest,_⟩ := LoopRounds.item members i.val s todo at_
    have inside : i.val < members.val.length := by
      by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at at_; cases at_
    obtain ⟨i',run,wrap,val⟩ := Straight.plusSize i 1#usize (by have := members.property; simp; omega)
    obtain ⟨x1,one,h1⟩ := member_is named pow fits i s s.val 0 done_ x (by simp) (by omega) (by omega) h
    have val' : i'.val = i.val+1 := by simpa using val
    obtain ⟨x2,all,h2⟩ := ih i' _ x1 (by rw [val']; exact rest)
      (by simp only [List.length_append,List.length_map]; omega) (by simp only [List.length_append,List.length_map]; omega) h1
    refine ⟨x2,?_,by rw [val'] at h2; simpa [List.zipIdx_cons] using h2⟩
    rw [table.number_all_loop] at all ⊢
    rw [← all]
    refine LoopRounds.more ?_
    rw [val']
    simp [table.number_all_loop.body,IteratorEnumerate.next,item,run,wrap,table.number_member,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,one,lift]

omit [DecidableEq T] in
theorem definitions_length : ∀ (l : List (Slice T)) (k : Nat), ((l.zipIdx k).flatMap fun (s,m) => s.val.map (m,·)).length = (l.flatMap (·.val)).length
  | [], _ => rfl
  | s :: l, k => by simp only [List.zipIdx_cons,List.flatMap_cons,List.length_append,List.length_map,definitions_length l (k+1)]

/-- **`number_all` numbers the names in the order in which they come first,** and knows the first member of each. -/
theorem number_all_is (named : Named inst H) {slots count : Std.Usize} (pow : ∃ k, slots.val = 2^k) (members : Slice (Slice T))
    (room : (definitions members.val).length < slots.val) (small : (definitions members.val).length < 2^32) :
    ∃ x, table.number_all inst members slots count = ok x ∧ Fits slots.val (by omega) H (definitions members.val) x := by
  have some_ : 0 < slots.val := by omega
  have size : (definitions members.val).length = (members.val.flatMap (·.val)).length := definitions_length _ _
  obtain ⟨v,make,vv,_⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU64 table.EMPTY slots (by rfl))
  obtain ⟨x,run,h⟩ := members_is (some_ := some_) named pow (by scalar_tac) members members.val 0#usize []
    { slots := v, names := .new T, definers := .new Std.Usize, ids := .new Std.U32 } (by simp) (by rw [← size]; simpa using room) (by rw [← size]; simpa using small)
    ⟨by simp [firsts],⟨fun _ => none,fun d s p _ a => by simp at a,fun s p _ a => by simp at a,
      fun d => ⟨by rw [vv]; simp,fun s lt => ⟨table.EMPTY,by rw [vv,List.getElem?_replicate]; simp [lt],rfl⟩⟩,fun i lt => by simp at lt⟩,by simp,by simp⟩
  refine ⟨x,?_,by simpa [definitions] using h⟩
  rw [← run]
  simp [table.number_all,make,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,
    alloc.vec.Vec.with_capacity]

/-! ## Finding names -/

/-- **`find` finds the number of a name,** or that there is none. -/
theorem find_is {F : Type} {fn : core.ops.function.Fn F Std.Usize Bool} {n : Nat} {some_ : 0 < n} (pow : ∃ k, n = 2^k) (fits : n ≤ Std.Usize.max) {l : List T}
    (nodup : l.Nodup) (few : l.length < n) {v : Row} {A : Slots} (tab : Table n some_ H l v A) {t : T} {h : Std.U64} (hv : h.val = H t) {is : F}
    (tells : ∀ (i : Std.Usize) (u : T), l[i.val]? = some u → fn.call is i = ok (decide (u = t))) {s : Slice Std.U64} (sv : s.val = v.val) :
    ∃ o, table.find fn s h is = ok o ∧ o.map (·.val) = l.idxOf? t := by
  let N := listed n some_ H l t
  have good : Good N A := tab.good t
  -- The search for `t` is that for a number after all others.
  have homes : N.home l.length = H t := by simp [N]
  have called : N.name l.length = t := by simp [N]
  have len : s.len.val = n := by rw [Slice.len_val,Slice.length,sv]; exact (tab.rows t).size
  obtain ⟨mask,run,wrap,mv⟩ := Straight.minusSize s.len 1#usize (by simp [len]; omega)
  have size : mask.val+1 = N.n := by change _ = n; rw [mv,len]; simp; omega
  have walk : ∀ (todo j : Nat) (p : Std.Usize), j + todo = n → p.val = N.spot l.length j → Passed N A l.length j →
      ∃ o, table.find_loop fn s h is mask p = ok o ∧ o.map (·.val) = l.idxOf? t := by
    intro todo
    induction todo with
    | zero =>
      intro j p sum _ passed
      exact (good.room tab.under few l.length fun i lt => (passed i (by rw [show j = n by omega]; exact lt)).imp fun _ x => x.1).elim
    | succ todo ih =>
      intro j p sum at_ passed
      have inside : p.val < n := at_ ▸ spot_lt (N := N) l.length j
      obtain ⟨x,e,what⟩ := (tab.rows t).slot p.val inside
      have get : s.val[p.val]? = some x := by rw [sv]; exact e
      cases a : A p.val with
      | none =>
        simp only [a] at what
        refine ⟨none,?_,?_⟩
        · rw [table.find_loop]
          exact LoopRounds.last (by simp [table.find_loop.body,Slice.index_usize,get,what])
        · symm; rw [Option.map_none,List.idxOf?_eq_none_iff]
          intro m
          obtain ⟨i,il,ie⟩ := List.getElem_of_mem m
          obtain ⟨s',lt',a'⟩ := tab.all i il
          exact good.absent passed (at_ ▸ a) lt' a' (by rw [called]; simp [N,List.getElem?_eq_getElem il,ie])
      | some q =>
        simp only [a] at what
        have ql := tab.under _ _ inside a
        have qe := List.getElem?_eq_getElem ql
        obtain ⟨k,number,kv⟩ := number_is what
        have call := tells k l[q] (by rw [kv]; exact qe)
        obtain ⟨b,c,eb,ec,wb,wc,bc⟩ := upper (v := x) (h := h)
        rw [what.2,code_upper what.1,hv] at bc
        simp only [qe,Option.getD_some] at bc
        obtain ⟨i,next,wnext,nv⟩ := next_is size fits pow at_
        by_cases same : l[q] = t
        · refine ⟨some k,?_,?_⟩
          · rw [table.find_loop]
            exact LoopRounds.last (by simp [table.find_loop.body,Slice.index_usize,get,what.not_empty,eb,ec,wb,wc,bc.mpr (by rw [same]),number,call,same,lift])
          · rw [Option.map_some,kv]; symm
            exact List.idxOf?_eq_some_iff.mpr ⟨ql,same,fun i il e => by
              have := (nodup.getElem_inj_iff (hi := by omega) (hj := ql)).mp (e.trans same.symm); omega⟩
        · obtain ⟨o,go,rest⟩ := ih (j+1) (i &&& mask) (by omega) nv fun k lt => by
            by_cases c : k = j
            · rw [c,← at_]; exact ⟨q,a,by rw [called]; simpa [N,qe] using same⟩
            · exact passed k (by omega)
          refine ⟨o,?_,rest⟩
          rw [table.find_loop] at go ⊢
          rw [← go]
          refine LoopRounds.more ?_
          by_cases c' : b = c <;>
            simp [table.find_loop.body,Slice.index_usize,get,what.not_empty,eb,ec,wb,wc,c',number,call,same,next,wnext,lift]
  have start : (UScalar.cast .Usize h &&& mask).val = N.spot l.length 0 := first_is size fits pow (by rw [hv,homes])
  obtain ⟨o,go,rest⟩ := walk n 0 _ (by omega) start (by intro i lt; omega)
  exact ⟨o,by simp [table.find,run,wrap,lift,go],rest⟩

/-- The search that `number_member` gives to `insert`, and with it any search that compares names, tells a name from others. -/
theorem fits_find {F : Type} {fn : core.ops.function.Fn F Std.Usize Bool} {n : Nat} {some_ : 0 < n} (pow : ∃ k, n = 2^k) (fits : n ≤ Std.Usize.max) {done_ : List (Nat × T)}
    (few : done_.length < n) {x : table.Numbered T} (all : Fits n some_ H done_ x) {t : T} {h : Std.U64} (hv : h.val = H t) {is : F}
    (tells : ∀ (i : Std.Usize) (u : T), x.names.val[i.val]? = some u → fn.call is i = ok (decide (u = t))) {s : Slice Std.U64} (sv : s.val = x.slots.val) :
    ∃ o, table.find fn s h is = ok o ∧ o.map (·.val) = x.names.val.idxOf? t := by
  obtain ⟨_,tab⟩ := all.table
  exact find_is pow fits all.nodup (Nat.lt_of_le_of_lt all.few few) tab hv tells sv

/-! ## Many threads -/

/-- **Whatever the order in which threads take their turns, each name ends up with one slot, which has the place of its first definition.** Each definition `p`
was inserted at some moment, which left the table `B p` and returned `slot p`. From then on, others changed the table to `last`. -/
theorem threads_is {κ : Type} {N : Names κ} {Other : Slots → Slots → Prop} {count : Nat} {last : Slots} {A B : Nat → Slots} {slot : Nat → Nat}
    (put : ∀ p < count, Put N Other (A p) p (slot p) (B p)) (later : ∀ p < count, Grows N (B p) last) (good : Good N last) :
    ∀ p < count, (∀ q < count, slot p = slot q ↔ N.name p = N.name q) ∧
      ∃ r, last (slot p) = some r ∧ r ≤ p ∧ N.name r = N.name p ∧ ∀ q < r, N.name q ≠ N.name p :=
  entered_all good fun p lt => (put p lt).entered.grows (later p lt)

#print axioms contract
#print axioms step_is
#print axioms number_all_is
#print axioms find_is
#print axioms fits_find
#print axioms threads_is
end MachoNameNumbers
