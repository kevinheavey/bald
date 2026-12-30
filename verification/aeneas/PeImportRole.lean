import PeNameSort
import ParseRun

/-! Which DLL a piece of an import table belongs to and where it goes among the DLL's pieces, by the names that its object has, and the numbers that Bald sorts
the pieces by. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_section_order
open PartialLoop (bound returns pushed)
open ParseRun (same)
open PeNameSort (bytes text_is)
namespace PeImportRole
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! ## The DLL and the place -/

/-- The head that a map has for a symbol. -/
def headOf (m : std.collections.hash.map.HashMap (alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8)) (n : List Std.U8) : Option (List Std.U8) :=
  (m.entries.find? fun e => decide (e.1.val = n)).map (·.2.val)

/-- What an object's names say: the first head that `.idata$7` leads to or that it wants, then the first symbol of a late head that it wants, and then the first
end that it defines. -/
def place (names : import_role.Names) (leads wanted defined : List (List Std.U8)) : Option (List Std.U8 × Nat) :=
  let head := fun (n : List Std.U8) => if ∃ h ∈ names.heads.keys, h.val = n then some n else none
  ((leads.findSome? head <|> wanted.findSome? head <|> wanted.findSome? (headOf names.late)).map (·,1)) <|> (defined.findSome? (headOf names.tails)).map (·,2)

private theorem same_bytes (a b : Slice Std.U8) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = ok (decide (a = b)) := by
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = _
  rw [core.slice.cmp.PartialEqSlice.eq_u8,ok.injEq]
  refine Bool.eq_iff_iff.mpr ?_
  rw [beq_iff_eq,decide_eq_true_eq,(List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h).eq_iff]
  exact ⟨Slice.ext _ _,fun h => by rw [h]⟩

private theorem borrowed (v : alloc.vec.Vec Std.U8) : (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global).borrow v = ok (alloc.vec.Vec.deref v) := rfl

private theorem viewed (v : alloc.vec.Vec Std.U8) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

private theorem known (s : std.collections.hash.set.HashSet (alloc.vec.Vec Std.U8)) (n : Slice Std.U8) :
    std.collections.hash.set.HashSet.contains (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s n =
      ok (decide (∃ h ∈ s.keys, h.val = n.val)) := by
  rw [std.collections.hash.set.HashSet.contains.spec _ _ s n alloc.vec.Vec.deref (fun x _ => borrowed x) fun x => same_bytes x n,ok.injEq]
  refine decide_eq_decide.mpr ?_
  simp only [List.mem_map]
  exact exists_congr fun h => and_congr_right fun _ => ⟨fun e => by rw [← viewed h,e],fun e => Slice.ext _ _ ((viewed h).trans e)⟩

private theorem found (m : std.collections.hash.map.HashMap (alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8)) (n : Slice Std.U8) :
    ∃ o, std.collections.hash.map.HashMap.get (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n = ok o ∧
      o.map (·.val) = headOf m n.val := by
  refine ⟨_,std.collections.hash.map.HashMap.get.spec _ _ m n alloc.vec.Vec.deref (fun e _ => borrowed e.1) fun x => same_bytes n x,?_⟩
  unfold headOf
  rw [Option.map_map]
  have : (fun e : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 => decide (n = alloc.vec.Vec.deref e.1)) = fun e => decide (e.1.val = n.val) := by
    funext e
    exact decide_eq_decide.mpr ⟨fun h => by rw [h,viewed],fun h => Slice.ext _ _ (h.symm.trans (viewed e.1).symm)⟩
  rw [this]
  rfl

/-- A loop that looks at one name after another, and stops at the first with a DLL. -/
def scan {A C : Type} (look : Slice Std.U8 → Result (Option A)) (fin : Option A → C) (it : core.slice.iter.Iter (Slice Std.U8)) :
    Result (ControlFlow (core.slice.iter.Iter (Slice Std.U8)) C) := do
  let (o,rest) ← core.slice.iter.IteratorSliceIter.next it
  match o with
  | none => ok (done (fin none))
  | some n => do
    let found ← look n
    match found with
    | none => ok (cont rest)
    | some a => ok (done (fin (some a)))

theorem scan_ok {A B C : Type} {look : Slice Std.U8 → Result (Option A)} {fin : Option A → C} {tells : List Std.U8 → Option B} {f : A → B}
    (each : ∀ n o, look n = ok o → o.map f = tells n.val) {s : Slice (Slice Std.U8)} {out} (ran : loop (scan look fin) ⟨s,0⟩ = ok out) :
    ∃ o, out = fin o ∧ o.map f = (s.val.map (·.val)).findSome? tells := by
  refine returns (fun it => it.slice = s ∧ (s.val.map (·.val)).findSome? tells = ((s.val.drop it.i).map (·.val)).findSome? tells)
    (fun out => ∃ o, out = fin o ∧ o.map f = (s.val.map (·.val)).findSome? tells) ?_ ⟨rfl,rfl⟩ ran
  rintro it r ⟨whole,inv⟩ ran
  unfold scan at ran
  obtain ⟨⟨o,rest⟩,took,ran⟩ := bound ran
  obtain ⟨still,ended,here⟩ := PartialLoop.next_element _ took
  cases o with
  | none =>
    cases same ran
    have := (ended rfl).1
    rw [whole] at this
    rw [inv,List.drop_eq_nil_of_le this]
    exact ⟨none,rfl,rfl⟩
  | some n =>
    obtain ⟨at_,step⟩ := here n rfl
    rw [whole] at at_ still
    dsimp only at still step ran
    obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
    rw [List.drop_eq_getElem_cons lt,is,List.map_cons,List.findSome?_cons] at inv
    obtain ⟨o,looked,ran⟩ := bound ran
    have tells_ := each n o looked
    cases o with
    | none =>
      cases same ran
      refine ⟨still,?_⟩
      rw [inv,← tells_,step]
      rfl
    | some a =>
      cases same ran
      rw [inv,← tells_]
      exact ⟨some a,rfl,rfl⟩

private theorem copied (s : Slice Std.U8) : ∃ v, alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v ∧ v.val = s.val := by
  obtain ⟨v,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  subst e
  exact ⟨⟨s⟩,by simp [alloc.slice.Slice.to_vec,run],rfl⟩

private theorem cloned (v : alloc.vec.Vec Std.U8) : ∃ w, alloc.vec.CloneVec.clone core.clone.CloneU8 v = ok w ∧ w.val = v.val := by
  obtain ⟨w,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) (fun _ _ => rfl))
  subst e
  exact ⟨v,by simp [alloc.vec.CloneVec.clone,run],rfl⟩

private theorem member : import_role.MEMBER.val = 1 := by unfold import_role.MEMBER; rfl
private theorem tail : import_role.TAIL.val = 2 := by unfold import_role.TAIL; rfl

/-- A name that is a head itself. -/
private def isHead (names : import_role.Names) (n : Slice Std.U8) : Result (Option (alloc.vec.Vec Std.U8 × Std.U8)) := do
  let b ← std.collections.hash.set.HashSet.contains (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global) (Slice.Insts.CoreCmpEq core.cmp.EqU8) names.heads n
  if b then do
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 n
    ok (some (v,import_role.MEMBER))
  else ok none

/-- A name that shows the head. -/
private def hasHead (m : std.collections.hash.map.HashMap (alloc.vec.Vec Std.U8) (alloc.vec.Vec Std.U8)) (role : Std.U8) (n : Slice Std.U8) :
    Result (Option (alloc.vec.Vec Std.U8 × Std.U8)) := do
  let o ← std.collections.hash.map.HashMap.get (alloc.vec.Vec.Insts.CoreBorrowBorrowSlice Std.U8 alloc.alloc.Global) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n
  match o with
  | none => ok none
  | some h => do
    let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 h
    ok (some (v,role))

private def plain (r : alloc.vec.Vec Std.U8 × Std.U8) : List Std.U8 × Nat := (r.1.val,r.2.val)

private theorem isHead_ok (names : import_role.Names) (n o) (ran : isHead names n = ok o) :
    o.map plain = (if ∃ h ∈ names.heads.keys, h.val = n.val then some n.val else none).map (·,1) := by
  unfold isHead at ran
  rw [known,bind_ok] at ran
  by_cases is : ∃ h ∈ names.heads.keys, h.val = n.val
  · rw [ite_eq_left (by simpa using is)] at ran
    obtain ⟨v,run,e⟩ := copied n
    rw [run,bind_ok] at ran
    cases same ran
    rw [ite_eq_left is]
    simp [plain,e,member]
  · rw [ite_eq_right (by simpa using is)] at ran
    cases same ran
    rw [ite_eq_right is]
    rfl

private theorem hasHead_ok (m) (role : Std.U8) (n o) (ran : hasHead m role n = ok o) : o.map plain = (headOf m n.val).map (·,role.val) := by
  unfold hasHead at ran
  obtain ⟨x,run,is⟩ := found m n
  rw [run,bind_ok] at ran
  rw [← is]
  cases x with
  | none => cases same ran; rfl
  | some h =>
    obtain ⟨v,run,e⟩ := cloned h
    dsimp only at ran
    rw [run,bind_ok] at ran
    cases same ran
    simp [plain,e]

/-- **Bald reads the DLL and the place of a piece off its names as `place` says.** -/
theorem role_ok {names : import_role.Names} {leads wanted defined : Slice (Slice Std.U8)} {out} (ran : import_role.role names leads wanted defined = ok out) :
    out.map (fun r => (r.1.val,r.2.val)) = place names (leads.val.map (·.val)) (wanted.val.map (·.val)) (defined.val.map (·.val)) := by
  have zero : import_role.role_loop0.body names = scan (isHead names) fun o => (names,o.map some) := by
    funext it
    unfold import_role.role_loop0.body scan isHead
    congr 1
    funext ⟨o,rest⟩
    cases o with
    | none => rfl
    | some n =>
      obtain ⟨v,run,_⟩ := copied n
      simp only [known,bind_ok]
      by_cases is : ∃ h ∈ names.heads.keys, h.val = n.val <;> simp [is,run]
  have one : import_role.role_loop1.body names = scan (isHead names) fun o => (names,o.map some) := zero
  have two : import_role.role_loop2.body names = scan (hasHead names.late import_role.MEMBER) fun o => (names,o.map some) := by
    funext it
    unfold import_role.role_loop2.body scan hasHead
    congr 1
    funext ⟨o,rest⟩
    cases o with
    | none => rfl
    | some n =>
      obtain ⟨x,run,_⟩ := found names.late n
      dsimp only
      refine (Straight.pass run _).trans (.trans ?_ (congrArg (· >>= _) (Straight.pass run _)).symm)
      cases x with
      | none => simp
      | some h =>
        obtain ⟨v,run,_⟩ := cloned h
        simp [run]
  have three : import_role.role_loop3.body names = scan (hasHead names.tails import_role.TAIL) fun o => o.map some := by
    funext it
    unfold import_role.role_loop3.body scan hasHead
    congr 1
    funext ⟨o,rest⟩
    cases o with
    | none => rfl
    | some n =>
      obtain ⟨x,run,_⟩ := found names.tails n
      dsimp only
      refine (Straight.pass run _).trans (.trans ?_ (congrArg (· >>= _) (Straight.pass run _)).symm)
      cases x with
      | none => simp
      | some h =>
        obtain ⟨v,run,_⟩ := cloned h
        simp [run]
  have apart {α β γ : Type} (g : β → γ) (t : α → Option β) : ∀ l : List α, l.findSome? (fun a => (t a).map g) = (l.findSome? t).map g := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.findSome?_cons,List.findSome?_cons,ih]; cases t a <;> rfl
  have L0 (l : Slice (Slice Std.U8)) {r} (ran : import_role.role_loop0 ⟨l,0⟩ names = ok r) : ∃ o : Option (alloc.vec.Vec Std.U8 × Std.U8), r = (names,o.map some) ∧
      o.map plain = ((l.val.map (·.val)).findSome? fun n => if ∃ h ∈ names.heads.keys, h.val = n then some n else none).map (·,1) := by
    unfold import_role.role_loop0 at ran
    rw [show (fun it => import_role.role_loop0.body names it) = _ from zero] at ran
    obtain ⟨o,is,all⟩ := scan_ok (f := plain) (tells := fun n => (if ∃ h ∈ names.heads.keys, h.val = n then some n else none).map (·,1)) (isHead_ok names) ran
    exact ⟨o,is,all.trans (apart _ _ _)⟩
  have L2 (l : Slice (Slice Std.U8)) {r} (ran : import_role.role_loop2 ⟨l,0⟩ names = ok r) : ∃ o : Option (alloc.vec.Vec Std.U8 × Std.U8), r = (names,o.map some) ∧
      o.map plain = ((l.val.map (·.val)).findSome? (headOf names.late)).map (·,1) := by
    unfold import_role.role_loop2 at ran
    rw [show (fun it => import_role.role_loop2.body names it) = _ from two] at ran
    obtain ⟨o,is,all⟩ := scan_ok (f := plain) (tells := fun n => (headOf names.late n).map (·,import_role.MEMBER.val)) (hasHead_ok names.late import_role.MEMBER) ran
    rw [member] at all
    exact ⟨o,is,all.trans (apart _ _ _)⟩
  have L3 (l : Slice (Slice Std.U8)) {r} (ran : import_role.role_loop3 ⟨l,0⟩ names = ok r) : ∃ o : Option (alloc.vec.Vec Std.U8 × Std.U8), r = o.map some ∧
      o.map plain = ((l.val.map (·.val)).findSome? (headOf names.tails)).map (·,2) := by
    unfold import_role.role_loop3 at ran
    rw [show (fun it => import_role.role_loop3.body names it) = _ from three] at ran
    obtain ⟨o,is,all⟩ := scan_ok (f := plain) (tells := fun n => (headOf names.tails n).map (·,import_role.TAIL.val)) (hasHead_ok names.tails import_role.TAIL) ran
    rw [tail] at all
    exact ⟨o,is,all.trans (apart _ _ _)⟩
  unfold import_role.role at ran
  unfold place
  dsimp only
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,run,ran⟩ := bound ran
  obtain ⟨o0,rfl,is0⟩ := L0 leads run
  generalize (leads.val.map (·.val)).findSome? _ = A at is0
  cases o0 with
  | some a =>
    cases same ran
    cases A with
    | none => cases is0
    | some x => exact is0.trans rfl
  | none =>
    cases A with
    | some x => cases is0
    | none =>
      obtain ⟨_,e,ran⟩ := bound ran
      cases same e
      obtain ⟨_,run,ran⟩ := bound ran
      obtain ⟨o1,rfl,is1⟩ := L0 wanted run
      generalize (wanted.val.map (·.val)).findSome? (fun n => if ∃ h ∈ names.heads.keys, h.val = n then some n else none) = B at is1
      cases o1 with
      | some a =>
        cases same ran
        cases B with
        | none => cases is1
        | some x => exact is1.trans rfl
      | none =>
        cases B with
        | some x => cases is1
        | none =>
          obtain ⟨_,e,ran⟩ := bound ran
          cases same e
          obtain ⟨_,run,ran⟩ := bound ran
          obtain ⟨o2,rfl,is2⟩ := L2 wanted run
          generalize (wanted.val.map (·.val)).findSome? (headOf names.late) = C at is2
          cases o2 with
          | some a =>
            cases same ran
            cases C with
            | none => cases is2
            | some x => exact is2.trans rfl
          | none =>
            cases C with
            | some x => cases is2
            | none =>
              obtain ⟨_,e,ran⟩ := bound ran
              cases same e
              obtain ⟨_,run,ran⟩ := bound ran
              obtain ⟨o3,rfl,is3⟩ := L3 defined run
              generalize (defined.val.map (·.val)).findSome? (headOf names.tails) = D at is3
              cases o3 <;> cases same ran <;> exact is3.trans rfl

/-! ## The numbers -/

/-- What the numbers stand for: the key, if there is one, and the place among the pieces with that key. -/
def about (keys : List (Option (alloc.vec.Vec Std.U8))) (roles : List Std.U8) (i : Nat) : Option (List Nat) × Nat :=
  ((keys[i]?.join).map fun k => bytes k.val,(roles[i]?.map (·.val)).getD 0)

/-- By key and then by place. An object without a key comes first. -/
def before (a b : Option (List Nat) × Nat) : Ordering := (compare a.1 b.1).then (compare a.2 b.2)

/-- The numbers are in this order. -/
structure Ranked (keys : List (Option (alloc.vec.Vec Std.U8))) (roles : List Std.U8) (ranks : List Std.Usize) : Prop where
  all : ranks.length = keys.length
  order : ∀ i j a b, ranks[i]? = some a → ranks[j]? = some b → compare a.val b.val = before (about keys roles i) (about keys roles j)

private theorem partly (a b : Slice Std.U8) : Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp core.cmp.PartialOrdU8 a b = ok (some (compare (bytes a.val) (bytes b.val))) := by
  have go : ∀ (l : List (Std.U8 × Std.U8)) (o : Ordering), l.foldlM (fun (known : Option Ordering) (p : Std.U8 × Std.U8) =>
      if known = some .eq then core.cmp.PartialOrdU8.partial_cmp p.1 p.2 else ok known) (some o) = ok (some (o.then (l.foldr (fun p rest => (compare p.1.val p.2.val).then rest) .eq))) := by
    intro l
    induction l with
    | nil => intro o; cases o <;> rfl
    | cons p l ih =>
      intro o
      rw [List.foldlM_cons,List.foldr_cons]
      cases o with
      | eq =>
        rw [ite_eq_left rfl,show core.cmp.PartialOrdU8.partial_cmp p.1 p.2 = ok (some (compare p.1.val p.2.val)) from rfl,bind_tc_ok,ih]
        rfl
      | lt => rw [ite_eq_right (by simp),bind_tc_ok,ih]; rfl
      | gt => rw [ite_eq_right (by simp),bind_tc_ok,ih]; rfl
  have ends : ∀ (l : List (Std.U8 × Std.U8)) (c : Ordering), l.foldr (fun p rest => (compare p.1.val p.2.val).then rest) c =
      (l.foldr (fun p rest => (compare p.1.val p.2.val).then rest) .eq).then c := by
    intro l c
    induction l with
    | nil => rfl
    | cons p l ih => rw [List.foldr_cons,List.foldr_cons,ih,Ordering.then_assoc]
  rw [← text_is]
  unfold Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp PeNameOrder.text
  rw [go,bind_ok,ends _ (compare a.val.length b.val.length)]
  generalize (List.zip a.val b.val).foldr (fun p rest => (compare p.1.val p.2.val).then rest) Ordering.eq = o
  cases o <;> rfl

private theorem less (a b : Slice Std.U8) : (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8)).partialOrdInst.lt a b = ok (compare (bytes a.val) (bytes b.val) == .lt) := by
  change core.cmp.PartialOrd.lt_body (Slice.Insts.CoreCmpPartialOrdSlice.partial_cmp core.cmp.PartialOrdU8) a b = _
  unfold core.cmp.PartialOrd.lt_body
  rw [partly]
  cases compare (bytes a.val) (bytes b.val) <;> simp

private theorem more {T : Type} {P Q : T → Bool} : ∀ {S : List T}, (∀ x ∈ S, P x = true → Q x = true) → (∃ a ∈ S, P a = false ∧ Q a = true) → S.countP P < S.countP Q
  | [], _, ⟨_,mem,_⟩ => by cases mem
  | x :: S, le, ⟨a,mem,no,yes⟩ => by
    have rest : S.countP P ≤ S.countP Q := List.countP_mono_left fun y hy => le y (List.mem_cons_of_mem _ hy)
    rw [List.countP_cons,List.countP_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · simp only [no,yes,Bool.false_eq_true,ite_false,ite_true]
      omega
    · have := more (fun y hy => le y (List.mem_cons_of_mem _ hy)) ⟨a,mem,no,yes⟩
      have first := le x List.mem_cons_self
      cases p : P x with
      | true => simp only [first p,ite_true]; omega
      | false => simp only [Bool.false_eq_true,ite_false]; split <;> omega

/-- More keys are before a later one. -/
private theorem counts {S : List (List Nat)} {a b : List Nat} (ma : a ∈ S) (mb : b ∈ S) :
    compare (S.countP fun x => compare x a == .lt) (S.countP fun x => compare x b == .lt) = compare a b := by
  have up {a b : List Nat} (ma : a ∈ S) (h : compare a b = .lt) : (S.countP fun x => compare x a == .lt) < S.countP fun x => compare x b == .lt := by
    refine more (fun x _ hx => ?_) ⟨a,ma,?_,?_⟩
    · have hx : compare x a = .lt := by simpa using hx
      simpa using Std.TransCmp.lt_trans hx h
    · simp
    · simpa using h
  cases h : compare a b with
  | lt => exact Nat.compare_eq_lt.mpr (up ma h)
  | gt => exact Nat.compare_eq_gt.mpr (up mb (by rw [Std.OrientedCmp.eq_swap (cmp := compare),h]; rfl))
  | eq =>
    have : a = b := by simpa using h
    rw [this]
    exact Nat.compare_eq_eq.mpr rfl

/-- A sum that has room, with or without overflow checks. -/
private theorem sum {a b c : Std.Usize} (h : a + b = ok c ∨ ok (Std.Usize.wrapping_add a b) = ok c) (room : a.val+b.val ≤ Std.Usize.max) : c.val = a.val+b.val := by
  rcases h with h | h
  · exact ParseRun.plus h
  · rw [← same h,Std.Usize.wrapping_add_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    simp only [UScalar.size_def,Std.Usize.max,Std.Usize.numBits_def] at room ⊢
    omega

private theorem triple {a c : Std.Usize} (h : a * 3#usize = ok c ∨ ok (Std.Usize.wrapping_mul a 3#usize) = ok c) (room : a.val*3 ≤ Std.Usize.max) : c.val = a.val*3 := by
  rcases h with h | h
  · exact ParseRun.times h
  · rw [← same h,Std.Usize.wrapping_mul_val_eq]
    refine Nat.mod_eq_of_lt ?_
    have := Nat.two_pow_pos UScalarTy.Usize.numBits
    simp only [UScalar.size_def,Std.Usize.max,Std.Usize.numBits_def] at room ⊢
    change a.val*3 < _
    omega

private theorem digits {x y r u : Nat} (hr : r ≤ 2) (hu : u ≤ 2) : compare (3*x+r) (3*y+u) = (compare x y).then (compare r u) := by
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]; rfl
  · rw [Nat.compare_eq_eq.mpr rfl]
    change _ = compare r u
    rcases Nat.lt_trichotomy r u with k | rfl | k
    · rw [Nat.compare_eq_lt.mpr k,Nat.compare_eq_lt.mpr (by omega)]
    · exact (Nat.compare_eq_eq.mpr rfl).trans (Nat.compare_eq_eq.mpr rfl).symm
    · rw [Nat.compare_eq_gt.mpr k,Nat.compare_eq_gt.mpr (by omega)]
  · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]; rfl

/-- The number of one object: how many keys are before its own. -/
private theorem number_ok {c : alloc.vec.Vec (Slice Std.U8)} {key : Option (alloc.vec.Vec Std.U8)} {role : Std.U8} {out}
    (ran : import_role.ranks.closure.Insts.CoreOpsFunctionFnTuplePairShared3OptionVecU8Shared4U8Usize.call c (key,role) = ok out)
    (sorted : (c.val.map fun s => bytes s.val).Pairwise fun a b => (compare a b).isLE = true) (small : role.val ≤ 2) (room : 3*c.val.length+5 ≤ Std.Usize.max) :
    out.val = 3*(key.elim 0 fun k => 1+(c.val.map fun s => bytes s.val).countP fun x => compare x (bytes k.val) == .lt)+role.val := by
  have three_ : (3#usize).val = 3 := rfl
  have one_ : (1#usize).val = 1 := rfl
  unfold import_role.ranks.closure.Insts.CoreOpsFunctionFnTuplePairShared3OptionVecU8Shared4U8Usize.call at ran
  dsimp only at ran
  obtain ⟨n,first,ran⟩ := bound ran
  have before_ : n.val = (key.elim 0 fun k => 1+(c.val.map fun s => bytes s.val).countP fun x => compare x (bytes k.val) == .lt) ∧ n.val ≤ c.val.length+1 := by
    cases key with
    | none => cases same first; exact ⟨rfl,Nat.zero_le _⟩
    | some k =>
      dsimp only at first
      obtain ⟨i,found,first⟩ := bound first
      let P := fun s : Slice Std.U8 => compare (bytes s.val) (bytes k.val) == .lt
      have low := PeNameSort.first_ones P c.val (by
        rw [List.pairwise_map] at sorted
        refine sorted.imp fun {a b} h hb => ?_
        have hb : compare (bytes b.val) (bytes k.val) = .lt := by simpa [P] using hb
        simpa [P] using Std.TransCmp.lt_of_isLE_of_lt h hb)
      have le : c.val.countP P ≤ c.val.length := List.countP_le_length
      obtain ⟨j,run,is⟩ := Straight.result (core.slice.Slice.partition_point.spec
        import_role.ranks.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared9Shared7SliceU8Bool (alloc.vec.Vec.deref c) (alloc.vec.Vec.deref k) (c.val.countP P)
        (by simpa [alloc.vec.Vec.deref] using le) fun i hi => by
          have hi' : i < c.val.length := by simpa [alloc.vec.Vec.deref] using hi
          have at_ : (alloc.vec.Vec.deref c).val[i] = c.val[i] := by simp [alloc.vec.Vec.deref]
          rw [at_,← low i hi']
          refine (Straight.pass (PeNameSort.names _ _) _).trans ?_
          simp [core.cmp.Ordering.Insts.CoreCmpPartialEqOrdering.eq,P,viewed]
          rfl)
      cases same (run.symm.trans found)
      have total := sum (a := 1#usize) (b := i) (by first | exact .inl first | exact .inr first) (by omega)
      rw [is,one_] at total
      refine ⟨?_,by omega⟩
      rw [total,Option.elim_some,List.countP_map]
      rfl
  obtain ⟨m,mul,ran⟩ := bound ran
  have mul := triple (by first | exact .inl mul | exact .inr mul) (by omega)
  obtain ⟨r,cast_,ran⟩ := bound ran
  have cast_ : r.val = role.val := by
    rw [← same cast_]
    exact core.convert.num.FromUsizeU8.from_val_eq role
  have total := sum (by first | exact .inl ran | exact .inr ran) (by omega)
  rw [total,mul,cast_,before_.1]
  omega

/-- The order in which Bald sorts keys. -/
theorem bytes_order : core.slice.Slice.SortOrder (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8)) fun a b => compare (bytes a.val) (bytes b.val) == .lt :=
  ⟨less,fun a b h => by
    have h : compare (bytes a.val) (bytes b.val) = .lt := by simpa using h
    change (compare (bytes b.val) (bytes a.val) == .lt) = false
    rw [Std.OrientedCmp.eq_swap (cmp := compare),h]; rfl,fun a b c h k => by
    have turn (x y : Slice Std.U8) : (compare (bytes y.val) (bytes x.val) == .lt) = false ↔ (compare (bytes x.val) (bytes y.val)).isLE = true := by
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := bytes y.val)]
      cases compare (bytes x.val) (bytes y.val) <;> simp
    change (compare (bytes c.val) (bytes a.val) == .lt) = false
    exact (turn a c).mpr (Std.TransCmp.isLE_trans ((turn a b).mp h) ((turn b c).mp k))⟩

/-- **The numbers are in the order of the keys, and of the places where two keys are the same.** -/
theorem ranks_ok {par : bald_par.Par} {keys : Slice (Option (alloc.vec.Vec Std.U8))} {roles : Slice Std.U8} {out} (ran : import_role.ranks par keys roles = ok out)
    (paired : roles.val.length = keys.val.length) (three : ∀ r ∈ roles.val, r.val ≤ 2) (room : 3*keys.val.length+5 ≤ Std.Usize.max) :
    (out.val = [] ∧ ∀ k ∈ keys.val, k = none) ∨ Ranked keys.val roles.val out.val := by
  unfold import_role.ranks at ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨v,looped,ran⟩ := bound ran
  have listed : v.val.map (·.val) = (keys.val.filterMap id).map (·.val) := by
    unfold import_role.ranks_loop at looped
    refine returns (fun s => s.1.slice = keys ∧ s.2.val.map (·.val) = ((keys.val.take s.1.i).filterMap id).map (·.val))
      (fun v => v.val.map (·.val) = (keys.val.filterMap id).map (·.val)) ?_ ⟨rfl,by simp⟩ looped
    rintro ⟨it,v⟩ r ⟨whole,inv⟩ ran
    dsimp only at whole inv
    unfold import_role.ranks_loop.body at ran
    obtain ⟨⟨o,rest⟩,took,ran⟩ := bound ran
    obtain ⟨still,ended,here⟩ := PartialLoop.next_element _ took
    cases o with
    | none =>
      cases same ran
      have := (ended rfl).1
      rw [whole] at this
      rwa [List.take_of_length_le this] at inv
    | some k =>
      obtain ⟨at_,step⟩ := here k rfl
      rw [whole] at at_ still
      dsimp only at still step ran
      have longer : keys.val.take (it.i+1) = keys.val.take it.i ++ [k] := by rw [List.take_add_one,at_]; rfl
      cases k with
      | none =>
        cases same ran
        refine ⟨still,?_⟩
        dsimp only
        rw [step,longer,inv]
        simp
      | some k =>
        obtain ⟨w,put,ran⟩ := bound ran
        cases same ran
        refine ⟨still,?_⟩
        dsimp only
        rw [step,longer,pushed _ put,List.map_append,inv]
        simp [viewed]
  have few : v.val.length ≤ keys.val.length := by
    have := congrArg List.length listed
    simp only [List.length_map] at this
    rw [this]
    exact List.length_filterMap_le _ _
  obtain ⟨b,e,ran⟩ := bound ran
  have e : b = v.val.isEmpty := by
    have : alloc.vec.Vec.is_empty v = ok v.val.isEmpty := by cases l : v.val <;> simp [alloc.vec.Vec.is_empty,l]
    exact same (e.symm.trans this)
  subst e
  cases empty : v.val.isEmpty with
  | true =>
    rw [ite_eq_left empty] at ran
    cases same ran
    refine .inl ⟨by simp,fun k mem => ?_⟩
    rw [List.isEmpty_iff] at empty
    rw [empty] at listed
    cases k with
    | none => rfl
    | some k =>
      have : k.val ∈ (keys.val.filterMap id).map (·.val) := List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      rw [← listed] at this
      cases this
  | false =>
    right
    rw [ite_eq_right (by simp [empty])] at ran
    obtain ⟨⟨s,back⟩,e,ran⟩ := bound ran
    cases same e
    obtain ⟨t,sorted_,ran⟩ := bound ran
    have order := core.slice.Slice.sort_unstable.spec (Shared0A.Insts.CoreCmpOrd (Slice.Insts.CoreCmpOrd core.cmp.OrdU8)) v.slice
      (fun a b => compare (bytes a.val) (bytes b.val) == .lt) bytes_order
    obtain ⟨t',run,perm,down⟩ := Straight.result order
    cases same (run.symm.trans sorted_)
    have down : (t.val.map fun s => bytes s.val).Pairwise fun a b => (compare a b).isLE = true := by
      rw [List.pairwise_map]
      refine down.imp fun {a b} h => ?_
      have h : (compare (bytes b.val) (bytes a.val) == .lt) = false := h
      rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := bytes b.val)] at h
      cases e : compare (bytes a.val) (bytes b.val) <;> rw [e] at h <;> simp_all
    have size : t.val.length = v.val.length := perm.length_eq
    -- Every key is in the list.
    have inside (k : alloc.vec.Vec Std.U8) (mem : some k ∈ keys.val) : bytes k.val ∈ t.val.map fun s => bytes s.val := by
      have : k.val ∈ v.val.map (·.val) := by
        rw [listed]
        exact List.mem_map_of_mem (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)
      obtain ⟨s,ms,e⟩ := List.mem_map.mp this
      exact List.mem_map.mpr ⟨s,perm.mem_iff.mpr ms,by rw [e]⟩
    obtain ⟨it,e,ran⟩ := bound ran
    obtain rfl : (⟨par,keys⟩ : rayon.slice.Iter _) = it := same (show ok (⟨par,keys⟩ : rayon.slice.Iter (Option (alloc.vec.Vec Std.U8))) = ok it from e)
    obtain ⟨z,zipped,ran⟩ := bound ran
    have mine := ParLaws.gives_iter par keys
    obtain ⟨par',zipped'⟩ := ParLaws.zip_ok (left := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Option (alloc.vec.Vec Std.U8)))
      (into := SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT Std.U8)
      (right := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Std.U8) (out := inferInstance) (z := roles)
      (fun par => (⟨par,roles⟩ : rayon.slice.Iter Std.U8)) mine fun _ => rfl
    obtain rfl := same (zipped'.symm.trans zipped)
    obtain ⟨m,mapped,ran⟩ := bound ran
    obtain rfl := same (show ok (⟨⟨⟨par,keys⟩,⟨par',roles⟩⟩,({slice := t} : alloc.vec.Vec _)⟩ : rayon.iter.map.Map (rayon.iter.zip.Zip (rayon.slice.Iter (Option (alloc.vec.Vec Std.U8)))
      (rayon.slice.Iter Std.U8)) (alloc.vec.Vec (Slice Std.U8))) = ok m from mapped)
    have calls := PeNameSort.each_at (ParLaws.collect_map (ParLaws.gives_zip (left := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Option (alloc.vec.Vec Std.U8)))
      (right := rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT Std.U8) mine (ParLaws.gives_iter par' roles)) _ _ ran)
    have long : out.val.length = keys.val.length := by rw [← calls.length_eq,List.length_zip,paired,Nat.min_self]
    have at_ (i : Nat) (a : Std.Usize) (h : out.val[i]? = some a) : ∃ k r, keys.val[i]? = some k ∧ roles.val[i]? = some r ∧ k ∈ keys.val ∧ r.val ≤ 2 ∧
        a.val = 3*(k.elim 0 fun k => 1+(t.val.map fun s => bytes s.val).countP fun x => compare x (bytes k.val) == .lt)+r.val := by
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
      have lk : i < keys.val.length := long ▸ lt
      have lr : i < roles.val.length := paired ▸ lk
      have call := (List.forall₂_iff_get.mp calls).2 i (by rw [List.length_zip]; omega) lt
      simp only [List.get_eq_getElem,List.getElem_zip,is] at call
      refine ⟨_,_,List.getElem?_eq_getElem lk,List.getElem?_eq_getElem lr,List.getElem_mem lk,three _ (List.getElem_mem lr),?_⟩
      exact number_ok call down (three _ (List.getElem_mem lr)) (by change 3*t.val.length+5 ≤ _; omega)
    refine ⟨long,fun i j a b ha hb => ?_⟩
    obtain ⟨k,r,hk,hr,mk,small,va⟩ := at_ i a ha
    obtain ⟨l,u,hl,hu,ml,small',vb⟩ := at_ j b hb
    simp only [about,hk,hr,hl,hu,Option.join_some,Option.map_some,Option.getD_some,before]
    rw [va,vb,digits small small']
    congr 1
    cases k with
    | none =>
      cases l with
      | none => rfl
      | some l => exact Nat.compare_eq_lt.mpr (by simp)
    | some k =>
      cases l with
      | none => exact Nat.compare_eq_gt.mpr (by simp)
      | some l =>
        have := counts (inside k mk) (inside l ml)
        simp only [Option.elim_some,Option.map_some]
        refine Eq.trans ?_ (this.trans rfl)
        rcases Nat.lt_trichotomy ((t.val.map fun s => bytes s.val).countP fun x => compare x (bytes k.val) == .lt)
          ((t.val.map fun s => bytes s.val).countP fun x => compare x (bytes l.val) == .lt) with h | h | h
        · rw [Nat.compare_eq_lt.mpr h,Nat.compare_eq_lt.mpr (by omega)]
        · rw [h]; exact (Nat.compare_eq_eq.mpr rfl).trans (Nat.compare_eq_eq.mpr rfl).symm
        · rw [Nat.compare_eq_gt.mpr h,Nat.compare_eq_gt.mpr (by omega)]

#print axioms scan_ok
#print axioms role_ok
#print axioms ranks_ok
end PeImportRole
