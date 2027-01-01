import PeWritten
import PeLinkRoom

/-! What Bald does to the placements of all objects is what the claim's steps do to a layout. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_pe_placements PartialLoop
open PeMoves PeSpots PeWritten
open PeLink.Meaning (Key Need Packed)
open PeLink.Meaning.Packed (Step Steps)
namespace PeSteps

/-- What a section of an object is: one whose bytes stay together or not (`Key.hidden`), or one that has no place of its own yet, although Bald already keeps a row for it. -/
inductive Role where
  | whole
  | hidden
  | absent
  deriving DecidableEq

/-- A layout: `spot` for the sections of the objects, `own` for all else. -/
noncomputable def layout (role : Nat → Nat → Role) (all : List Placements) (outs : List (Nat × Nat)) (own : Key → Option (Nat × Nat)) : Packed where
  outs := outs
  spot
    | .part o n => if role o n = .whole then spot all (o,n) else none
    | .hidden o n => if role o n = .hidden then spot all (o,n) else none
    | k => own k

variable {need : Key → Need} {role : Nat → Nat → Role} {all all' : List Placements} {outs outs' : List (Nat × Nat)} {own own' : Key → Option (Nat × Nat)}

/-- What changes the place of each section by `g`, and that of all else too, changes the layout by `g`. -/
theorem layout_map (g : Nat × Nat → Nat × Nat) (sections_ : ∀ at_, spot all' at_ = (spot all at_).map g) (rest : ∀ k, own' k = (own k).map g) (k : Key) :
    (layout role all' outs' own').spot k = ((layout role all outs own).spot k).map g := by
  cases k <;> simp only [layout,sections_,rest] <;> split <;> simp

/-- The objects one by one. -/
theorem each_object {op : Placements → Result Placements} {g : Nat → Nat × Nat → Nat × Nat} (does : ∀ p, Gives (op p) fun q => ∀ n, place q n = (place p n).map (g n))
    (run : List.Forall₂ (fun p q => op p = ok q) all all') (at_ : Nat × Nat) : spot all' at_ = (spot all at_).map (g at_.2) := by
  unfold spot
  induction run generalizing at_ with
  | nil => simp
  | @cons p q ps qs here _ ih =>
    obtain ⟨o,n⟩ := at_
    cases o with
    | zero => simpa using does p q here n
    | succ o => simpa using ih (o,n)

/-- The same if the call may fail. -/
theorem each_some {op : Placements → Result (core.result.Result Unit bald_failure.Failure × Placements)} {g : Nat → Nat × Nat → Nat × Nat} (does : ∀ p, Gives (op p) fun r => r.1 = .Ok () → ∀ n, place r.2 n = (place p n).map (g n))
    (run : List.Forall₂ (fun p q => op p = ok (.Ok (),q)) all all') (at_ : Nat × Nat) : spot all' at_ = (spot all at_).map (g at_.2) := by
  unfold spot
  induction run generalizing at_ with
  | nil => simp
  | @cons p q ps qs here _ ih =>
    obtain ⟨o,n⟩ := at_
    cases o with
    | zero => simpa using does p _ here rfl n
    | succ o => simpa using ih (o,n)

/-- **Room in the middle.** `insert_ok` gives the section its new size. -/
theorem shift_step {out : Std.U32} {start by_ : Std.U64} (run : List.Forall₂ (fun p q => p.shift out start by_ = ok (.Ok (),q)) all all')
    (rest : ∀ k, own' k = (own k).map fun (o,q) => if o = out.val ∧ start.val ≤ q then (o,q+by_.val) else (o,q)) {n g n' g' : Nat} (at_ : outs[out.val]? = some (n,g))
    (down : ∀ k p, (layout role all outs own).spot k = some (out.val,p) → p < start.val → p+(need k).size ≤ start.val ∨ (need k).size = 0) (offset : g ∣ by_.val) (fits : n+by_.val ≤ n')
    (keeps : g ∣ g') : Step need (layout role all outs own) (layout role all' (outs.set out.val (n',g')) own') := by
  have same := layout_map (role := role) (outs := outs) (outs' := outs.set out.val (n',g')) _ (fun at_ => each_some (g := fun _ => _) (fun p => shift_place p out start by_) run at_) rest
  let moves : Key → Bool := fun k => ((layout role all outs own).spot k).any fun x => decide (start.val ≤ x.2)
  let up (j : Key) (x : Nat × Nat) : Nat × Nat := if x.1 = out.val ∧ moves j = true then (x.1,x.2+by_.val) else x
  have : layout role all' (outs.set out.val (n',g')) own' = {outs := outs.set out.val (n',g'), spot := fun j => ((layout role all outs own).spot j).map (up j)} := by
    refine congrArg (Packed.mk _) (funext fun k => (same k).trans ?_)
    cases e : (layout role all outs own).spot k with
    | none => rfl
    | some x => simp [moves,up,e]
  rw [this]
  exact .shift moves at_ (fun k p h m => by simpa [moves,h] using m) (fun k p h m => down k p h (by simpa [moves,h] using m)) offset fits keeps

/-- **One section behind another.** `section_ok` says where it begins, and what is left of it. -/
theorem join_step {source target : Std.U32} {by_ : Std.U64} (run : List.Forall₂ (fun p q => p.join source target by_ = ok (.Ok (),q)) all all')
    (rest : ∀ k, own' k = (own k).map fun (o,q) => if o = source.val then (target.val,by_.val+q) else (o,q)) (ne : source ≠ target) {n g m f n' g' : Nat} {o : Nat × Nat}
    (hs : outs[source.val]? = some (n,g)) (hd : outs[target.val]? = some (m,f)) (after : m ≤ by_.val) (offset : g ∣ by_.val) (fits : by_.val+n ≤ n') (aligned : g ∣ g') (keeps : f ∣ g') :
    Step need (layout role all outs own) (layout role all' ((outs.set target.val (n',g')).set source.val o) own') := by
  have same := layout_map (role := role) (outs := outs) (outs' := (outs.set target.val (n',g')).set source.val o) _ (fun at_ => each_some (g := fun _ => _) (fun p => join_place p source target by_) run at_) rest
  let to_ (x : Nat × Nat) : Nat × Nat := if x.1 = source.val then (target.val,by_.val+x.2) else x
  have : layout role all' ((outs.set target.val (n',g')).set source.val o) own' = {outs := (outs.set target.val (n',g')).set source.val o, spot := fun j => ((layout role all outs own).spot j).map to_} :=
    congrArg (Packed.mk _) (funext same)
  rw [this]
  exact .merge (fun e => ne (UScalar.eq_of_val_eq e)) hs hd after offset fits aligned keeps

/-! ## Many merges at once -/

/-- A section has one end. -/
theorem trail_one {moves : List (Option (Std.U32 × Std.U64))} {o t u : Std.U32} {n m : Nat} (h : Trail moves o t n) (k : Trail moves o u m) : t = u ∧ n = m := by
  induction h generalizing u m with
  | stays here =>
    cases k with
    | stays => exact ⟨rfl,rfl⟩
    | goes into => rw [here] at into; cases into
  | goes into _ ih =>
    cases k with
    | stays here => rw [here] at into; cases into
    | goes into' on' =>
      cases into.symm.trans into'
      obtain ⟨rfl,rfl⟩ := ih on'
      exact ⟨rfl,rfl⟩

/-- Before one more merge, a trail ended where that merge begins, or it is the same. -/
theorem trail_before {moves : List (Option (Std.U32 × Std.U64))} {s d : Std.U32} {by_ : Std.U64} (hs : moves[s.val]? = some none) (hd : moves[d.val]? = some none) (ne : s ≠ d)
    {o t : Std.U32} {n : Nat} (h : Trail (moves.set s.val (some (d,by_))) o t n) : ∃ p m, Trail moves o p m ∧ (t,n) = if p = s then (d,by_.val+m) else (p,m) := by
  have away : ∀ {q : Std.U32}, q ≠ s → (moves.set s.val (some (d,by_)))[q.val]? = moves[q.val]? := fun ne => by
    rw [List.getElem?_set_ne]; exact fun e => ne (UScalar.eq_of_val_eq e.symm)
  have here : (moves.set s.val (some (d,by_)))[s.val]? = some (some (d,by_)) := by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hs).1]
  induction h with
  | @stays o at_ =>
    have no : o ≠ s := fun e => by rw [e,here] at at_; cases at_
    exact ⟨o,0,.stays ((away no).symm.trans at_),by rw [ite_eq_right no]⟩
  | @goes o t p b n into on ih =>
    by_cases e : o = s
    · subst e
      cases here.symm.trans into
      obtain ⟨rfl,rfl⟩ := trail_one on (.stays ((away (Ne.symm ne)).trans hd))
      exact ⟨o,0,.stays hs,by simp⟩
    · obtain ⟨p',m,before,is⟩ := ih
      refine ⟨p',b.val+m,.goes ((away e).symm.trans into) before,?_⟩
      split at is <;> cases is
      · rename_i c; rw [ite_eq_left c]; exact Prod.ext rfl (by omega)
      · rename_i c; rw [ite_eq_right c]

/-- `y` is `y0` after the merges `moves`. -/
structure Follows (moves : List (Option (Std.U32 × Std.U64))) (y0 y : Packed) : Prop where
  none_ : ∀ k, y0.spot k = none → y.spot k = none
  some_ : ∀ k (a : Std.U32) q, y0.spot k = some (a.val,q) → ∀ t n, Trail moves a t n → y.spot k = some (t.val,n+q)

theorem Follows.start (moves : List (Option (Std.U32 × Std.U64))) (none_ : ∀ m ∈ moves, m = none) (y : Packed) : Follows moves y y where
  none_ _ h := h
  some_ k a q h t n trail := by
    cases trail with
    | stays => simpa using h
    | goes into => cases none_ _ (List.mem_of_getElem? into)

/-- **One merge more** is one step, and `moves` gets it. -/
theorem Follows.merge {moves : List (Option (Std.U32 × Std.U64))} {y0 y : Packed} (h : Follows moves y0 y) {s d : Std.U32} {by_ : Std.U64} (hs : moves[s.val]? = some none)
    (hd : moves[d.val]? = some none) (ne : s ≠ d) {n g m f n' g' : Nat} {o : Nat × Nat} (os : y.outs[s.val]? = some (n,g)) (od : y.outs[d.val]? = some (m,f)) (after : m ≤ by_.val)
    (offset : g ∣ by_.val) (fits : by_.val+n ≤ n') (aligned : g ∣ g') (keeps : f ∣ g') :
    ∃ z, Step need y z ∧ z.outs = (y.outs.set d.val (n',g')).set s.val o ∧ Follows (moves.set s.val (some (d,by_))) y0 z := by
  refine ⟨_,.merge (fun e => ne (UScalar.eq_of_val_eq e)) os od after offset fits aligned keeps,rfl,fun k e => ?_,fun k a q e t n trail => ?_⟩
  · simp [h.none_ k e]
  · obtain ⟨p,m,before,is⟩ := trail_before hs hd ne trail
    dsimp only
    rw [h.some_ k a q e p m before]
    split at is <;> cases is
    · rename_i c; subst c; simp [Nat.add_assoc]
    · rename_i c
      have c : t.val ≠ s.val := fun e => c (UScalar.eq_of_val_eq e)
      simp [c]

/-- **`Placements::send` does all of them at once.** `moved` has where each section went, and `rest` says the same of all that no object has. -/
theorem Follows.send {moves : List (Option (Std.U32 × Std.U64))} {y : Packed} (h : Follows moves (layout role all outs own) y) {moved : Slice (Std.U32 × Std.U64)}
    (trails : ∀ (o : Std.U32) (t : Std.U32 × Std.U64), moved.val[o.val]? = some t → Trail moves o t.1 t.2.val)
    (run : List.Forall₂ (fun p q => p.send moved = ok (.Ok (),q)) all all') (rest : ∀ k, (∀ o n, k ≠ .part o n ∧ k ≠ .hidden o n) → own' k = y.spot k) : layout role all' y.outs own' = y := by
  have moved_ : ∀ at_ : Nat × Nat, (spot all at_ = none → spot all' at_ = none) ∧
      ∀ o q, spot all at_ = some (o,q) → ∃ (a t : Std.U32) (n : Nat), a.val = o ∧ Trail moves a t n ∧ spot all' at_ = some (t.val,q+n) := by
    unfold spot
    clear h rest
    induction run with
    | nil => simp
    | @cons p q ps qs here _ ih =>
      rintro ⟨o,n⟩
      cases o with
      | zero => simpa using send_place p moved moves trails _ here rfl n
      | succ o => simpa using ih (o,n)
  have part : ∀ at_ k, (layout role all outs own).spot k = spot all at_ → spot all' at_ = y.spot k := fun at_ k e => by
    cases was : spot all at_ with
    | none => rw [(moved_ at_).1 was,h.none_ k (e.trans was)]
    | some x =>
      obtain ⟨o,q⟩ := x
      obtain ⟨a,t,n,rfl,trail,now⟩ := (moved_ at_).2 o q was
      rw [now,h.some_ k a q (e.trans was) t n trail,Nat.add_comm]
  refine congrArg (Packed.mk y.outs) (funext fun k => ?_)
  cases k with
  | part o n =>
    dsimp only
    split
    · rename_i c; exact part _ _ (by simp [layout,c])
    · rename_i c; exact (h.none_ _ (by simp [layout,c])).symm
  | hidden o n =>
    dsimp only
    split
    · rename_i c; exact part _ _ (by simp [layout,c])
    · rename_i c; exact (h.none_ _ (by simp [layout,c])).symm
  | _ => exact rest _ (by simp)

/-! ## Several breaks -/

/-- How far something at `q` goes up if the breaks before these moved all by `e`. -/
def upTo (e : Nat) : List (Std.U64 × Std.U64) → Nat → Nat
  | [], _ => 0
  | b :: bs, q => if b.1.val ≤ q then (b.2.val-e)+upTo b.2.val bs q else 0

/-- Each break moves at least as far as the one before. -/
def Climbs (e : Nat) : List (Std.U64 × Std.U64) → Prop
  | [] => True
  | b :: bs => e ≤ b.2.val ∧ Climbs b.2.val bs

private theorem upTo_before {e : Nat} {bs : List (Std.U64 × Std.U64)} {q : Nat} (h : ∀ b ∈ bs, q < b.1.val) : upTo e bs q = 0 := by
  cases bs with
  | nil => rfl
  | cons b bs => exact ite_eq_right (by have := h b (by simp); omega)

private theorem upTo_far : ∀ {bs : List (Std.U64 × Std.U64)} {e q : Nat}, bs.Pairwise (fun a b => a.1.val ≤ b.1.val) → Climbs e bs →
    (∃ b ∈ bs, b.1.val ≤ q) → e+upTo e bs q = far bs q
  | [], _, _, _, _, h => by simp at h
  | b :: bs, e, q, sorted, climbs, h => by
    have sorted := List.pairwise_cons.mp sorted
    have in_ : b.1.val ≤ q := by
      obtain ⟨c,m,le⟩ := h
      rcases List.mem_cons.mp m with rfl | m
      · exact le
      · exact Nat.le_trans (sorted.1 c m) le
    have := climbs.1
    unfold upTo
    rw [ite_eq_left in_]
    unfold far
    rw [List.filter_cons_of_pos (by simpa using in_)]
    by_cases more : ∃ c ∈ bs, c.1.val ≤ q
    · have ih := upTo_far sorted.2 climbs.2 more
      unfold far at ih
      obtain ⟨c,m,le⟩ := more
      obtain ⟨d,ds,e_⟩ := List.exists_cons_of_ne_nil (l := bs.filter fun b => decide (b.1.val ≤ q)) (List.ne_nil_of_mem (List.mem_filter.mpr ⟨m,by simpa using le⟩))
      rw [e_] at ih ⊢
      rw [List.getLast?_cons_cons,← ih]
      omega
    · have none_ : bs.filter (fun b => decide (b.1.val ≤ q)) = [] := List.filter_eq_nil_iff.mpr fun c m => by simpa using fun le => more ⟨c,m,le⟩
      rw [none_,upTo_before fun c m => Nat.lt_of_not_le fun le => more ⟨c,m,le⟩]
      simp; omega

/-- How far the end goes. -/
def last (e : Nat) (bs : List (Std.U64 × Std.U64)) : Nat := (bs.getLast?).elim e (·.2.val)

private theorem last_cons (e : Nat) (b : Std.U64 × Std.U64) (bs : List (Std.U64 × Std.U64)) : last e (b :: bs) = last b.2.val bs := by
  cases bs with
  | nil => rfl
  | cons c bs => unfold last; rw [List.getLast?_cons_cons]; cases h : (c :: bs).getLast? with
    | none => simp at h
    | some d => rfl

private theorem last_from : ∀ {bs : List (Std.U64 × Std.U64)} {e : Nat}, Climbs e bs → e ≤ last e bs
  | [], e, _ => Nat.le_refl e
  | b :: bs, e, h => by rw [last_cons]; exact Nat.le_trans h.1 (last_from h.2)

private theorem snoc {u v w : Packed} (h : Steps need u v) (one : Step need v w) : Steps need u w := by
  induction h with
  | none _ => exact .step one (.none _)
  | step first _ ih => exact .step first (ih one)

/-- **`spread` is one `shift` for each break,** from the last to the first. -/
theorem spread_steps {out n g : Nat} : ∀ {bs : List (Std.U64 × Std.U64)} {e : Nat} {y : Packed}, bs.Pairwise (fun a b => a.1.val ≤ b.1.val) → Climbs e bs → y.outs[out]? = some (n,g) →
    g ∣ e → (∀ b ∈ bs, g ∣ b.2.val) → (∀ k p, y.spot k = some (out,p) → ∀ b ∈ bs, p < b.1.val → p+(need k).size ≤ b.1.val ∨ (need k).size = 0) →
    Steps need y {outs := y.outs.set out (n+(last e bs-e),g), spot := fun k => (y.spot k).map fun x => if x.1 = out then (x.1,x.2+upTo e bs x.2) else x}
  | [], e, y, _, _, at_, _, _, _ => by
    have : ({outs := y.outs.set out (n+(last e []-e),g), spot := fun k => (y.spot k).map fun x => if x.1 = out then (x.1,x.2+upTo e [] x.2) else x} : Packed) = y := by
      obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
      cases y with
      | mk outs spot =>
        congr 1
        · simp [last,← is]
        · funext k; simp [upTo]
    rw [this]; exact .none y
  | b :: bs, e, y, sorted, climbs, at_, de, dvd, down => by
    have sorted := List.pairwise_cons.mp sorted
    have rest := spread_steps (y := y) sorted.2 climbs.2 at_ (dvd b (by simp)) (fun c m => dvd c (by simp [m])) (fun k p h c m => down k p h c (by simp [m]))
    have at' : (y.outs.set out (n+(last b.2.val bs-b.2.val),g))[out]? = some (n+(last b.2.val bs-b.2.val),g) := List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1
    -- What a later break moved is behind this one as before.
    have behind : ∀ p, p < b.1.val → upTo b.2.val bs p = 0 := fun p lt => upTo_before fun c m => Nat.lt_of_lt_of_le lt (sorted.1 c m)
    let y' : Packed := {outs := y.outs.set out (n+(last b.2.val bs-b.2.val),g), spot := fun k => (y.spot k).map fun x => if x.1 = out then (x.1,x.2+upTo b.2.val bs x.2) else x}
    let moves : Key → Bool := fun k => (y'.spot k).any fun x => decide (b.1.val ≤ x.2)
    have one : Step need y' _ := .shift (by_ := b.2.val-e) (n' := n+(last e (b :: bs)-e)) (g' := g) (start := b.1.val) moves at' (fun k p h m => by simpa [moves,h] using m) (fun k p h m => by
        have lt : p < b.1.val := by simpa [moves,h] using m
        obtain ⟨⟨i,q⟩,hq,is⟩ := Option.map_eq_some_iff.mp h
        dsimp only at is
        split at is <;> cases is
        · have q0 := behind q (by omega)
          rw [q0] at lt ⊢
          exact down k q hq b (by simp) lt
        · rename_i c; exact absurd rfl c) (Nat.dvd_sub (dvd b (by simp)) de)
      (by rw [last_cons]; have := climbs.1; have := last_from climbs.2; omega) (Nat.dvd_refl g)
    refine snoc rest (?_ : Step need y' _)
    convert one using 2
    · simp [y',List.set_set]
    · funext k
      cases h : y.spot k with
      | none => simp [y',h]
      | some x =>
        obtain ⟨i,q⟩ := x
        by_cases c : i = out
        · subst c
          by_cases le : b.1.val ≤ q
          · have : b.1.val ≤ q+upTo b.2.val bs q := by omega
            simp [y',moves,h,upTo,le,this]; omega
          · have := behind q (by omega)
            simp [y',moves,h,upTo,le,this]
        · simp [y',moves,h,c]

private theorem far_none {bs : List (Std.U64 × Std.U64)} {q : Nat} (h : ∀ b ∈ bs, q < b.1.val) : far bs q = 0 := by
  unfold far
  rw [List.filter_eq_nil_iff.mpr fun b m => by simpa using h b m]
  rfl

/-- **What `spread` does to all objects.** `rest` says the same of all else. -/
theorem spread_all {out : Std.U32} {breaks : Slice (Std.U64 × Std.U64)} (sorted : breaks.val.Pairwise fun a b => a.1.val ≤ b.1.val)
    (run : List.Forall₂ (fun p q => p.spread out breaks = ok (.Ok (),q)) all all') (rest : ∀ k, own' k = (own k).map fun (o,q) => if o = out.val then (o,q+far breaks.val q) else (o,q))
    (climbs : Climbs 0 breaks.val) {n g : Nat} (at_ : outs[out.val]? = some (n,g)) (dvd : ∀ b ∈ breaks.val, g ∣ b.2.val)
    (down : ∀ k p, (layout role all outs own).spot k = some (out.val,p) → ∀ b ∈ breaks.val, p < b.1.val → p+(need k).size ≤ b.1.val ∨ (need k).size = 0) :
    Steps need (layout role all outs own) (layout role all' (outs.set out.val (n+last 0 breaks.val,g)) own') := by
  have same := layout_map (role := role) (outs := outs) (outs' := outs.set out.val (n+last 0 breaks.val,g)) _ (fun at_ => each_some (g := fun _ => _) (fun p => spread_place p out breaks sorted) run at_) rest
  have := spread_steps (need := need) (y := layout role all outs own) sorted climbs at_ (Nat.dvd_zero g) dvd down
  convert this using 2
  · simp [layout]
  funext k
  refine (same k).trans (congrArg (Option.map · _) (funext fun x => ?_))
  have : upTo 0 breaks.val x.2 = far breaks.val x.2 := by
    by_cases some_ : ∃ b ∈ breaks.val, b.1.val ≤ x.2
    · rw [← upTo_far sorted climbs some_,Nat.zero_add]
    · have none_ : ∀ b ∈ breaks.val, x.2 < b.1.val := fun b m => Nat.lt_of_not_le fun le => some_ ⟨b,m,le⟩
      rw [upTo_before none_,far_none none_]
  rw [this]

/-! ## A section packed again, and folded sections -/

/-- **Each thing in a section gets a new place in another.** `pack_ok` says where. -/
theorem relocate_step {F : Type} {fn : core.ops.function.Fn F Std.U64 (Option Std.U64)} {f : F} {to_ : Std.U64 → Option Std.U64} (call : ∀ o, fn.call f o = ok (to_ o)) {source target : Std.U32}
    (run : List.Forall₂ (fun p q => p.relocate fn source target f = ok q) all all') {goes : Nat → Option Nat} (is : ∀ a, (to_ a).map (·.val) = goes a.val)
    (rest : ∀ k, own' k = (own k).map fun (o,q) => if o = source.val then (goes q).elim (o,q) fun b => (target.val,b) else (o,q)) (ne : source ≠ target)
    (every : ∀ k p, (layout role all outs own).spot k = some (source.val,p) → (goes p).isSome = true) {n g m f' n' g' : Nat} {o : Nat × Nat}
    (hs : outs[source.val]? = some (n,g)) (hd : outs[target.val]? = some (m,f'))
    (room : ∀ k p b, (layout role all outs own).spot k = some (source.val,p) → goes p = some b → m ≤ b ∧ b+(need k).size ≤ n' ∧ (need k).align ∣ b ∧ (need k).align ∣ g') (more : m ≤ n') (keeps : f' ∣ g')
    (order : ∀ k k' p p' b b', (layout role all outs own).spot k = some (source.val,p) → (layout role all outs own).spot k' = some (source.val,p') → goes p = some b → goes p' = some b' →
      (need k).size ≠ 0 → (need k').size ≠ 0 → p+(need k).size ≤ p' → b+(need k).size ≤ b') :
    Step need (layout role all outs own) (layout role all' ((outs.set target.val (n',g')).set source.val o) own') := by
  let go (x : Nat × Nat) : Nat × Nat := if x.1 = source.val then (goes x.2).elim x fun b => (target.val,b) else x
  have moved : ∀ at_, spot all' at_ = (spot all at_).map go := by
    unfold spot
    clear every room order
    induction run with
    | nil => simp
    | @cons p q ps qs here _ ih =>
      rintro ⟨i,n⟩
      cases i with
      | zero =>
        obtain ⟨none_,some_⟩ := relocate_place call p source target _ here n
        cases e : place p n with
        | none => simpa [e] using none_ e
        | some x =>
          obtain ⟨a,av,now⟩ := some_ x.1 x.2 e
          have : goes x.2 = (to_ a).map (·.val) := by rw [is,av]
          simp only [List.getElem?_cons_zero,Option.bind_some,e,now,Option.map_some,go,this]
          cases to_ a <;> rfl
      | succ i => simpa using ih (i,n)
  have same := layout_map (role := role) (outs := outs) (outs' := (outs.set target.val (n',g')).set source.val o) go moved rest
  let there : Key → Nat := fun k => ((layout role all outs own).spot k).elim 0 fun x => (goes x.2).getD 0
  let to' (j : Key) (x : Nat × Nat) : Nat × Nat := if x.1 = source.val then (target.val,there j) else x
  have : layout role all' ((outs.set target.val (n',g')).set source.val o) own' = {outs := (outs.set target.val (n',g')).set source.val o, spot := fun j => ((layout role all outs own).spot j).map (to' j)} := by
    refine congrArg (Packed.mk _) (funext fun k => (same k).trans ?_)
    cases e : (layout role all outs own).spot k with
    | none => rfl
    | some x =>
      by_cases c : x.1 = source.val
      · obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (every k x.2 (by rw [e,← c]))
        simp [go,to',there,e,c,hb]
      · simp [go,to',c]
  rw [this]
  have there_ : ∀ {k p}, (layout role all outs own).spot k = some (source.val,p) → goes p = some (there k) := fun {k p} h => by
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (every k p h)
    simp [there,h,hb]
  exact .repack there (fun e => ne (UScalar.eq_of_val_eq e)) hs hd (fun k p h => room k p _ h (there_ h)) more keeps
    fun k k' p p' h h' full full' le => order k k' p p' _ _ h h' (there_ h) (there_ h') full full' le

/-- What keeps the place of each section that counts keeps the layout. -/
theorem layout_same (same : ∀ o n, role o n ≠ .absent → spot all' (o,n) = spot all (o,n)) : layout role all' outs own = layout role all outs own := by
  refine congrArg (Packed.mk _) (funext fun k => ?_)
  cases k with
  | part o n =>
    dsimp only
    split
    · rename_i c; exact same o n (by simp [c])
    · rfl
  | hidden o n =>
    dsimp only
    split
    · rename_i c; exact same o n (by simp [c])
    · rfl
  | _ => rfl

/-- The sections `rows` have a place too. -/
def with_ (role : Nat → Nat → Role) (rows : List (Nat × Nat)) (o n : Nat) : Role := if (o,n) ∈ rows then .whole else role o n

/-- **Folded sections get the places of others.** Each row has one, and the one that it is equal to. -/
theorem fold_steps : ∀ {rows : List ((Nat × Nat) × (Nat × Nat))} {role : Nat → Nat → Role}, (rows.map (·.1)).Nodup → (∀ r ∈ rows, role r.1.1 r.1.2 = .absent) →
    (∀ r ∈ rows, role r.2.1 r.2.2 = .whole ∧ (spot all r.2).isSome = true ∧ spot all r.1 = spot all r.2) →
    (∀ r ∈ rows, (need (.part r.1.1 r.1.2)).size = (need (.part r.2.1 r.2.2)).size ∧ (need (.part r.1.1 r.1.2)).align ∣ (need (.part r.2.1 r.2.2)).align ∧
      (need (.part r.1.1 r.1.2)).shared = true ∧ (need (.part r.2.1 r.2.2)).shared = true) →
    Steps need (layout role all outs own) (layout (with_ role (rows.map (·.1))) all outs own)
  | [], role, _, _, _, _ => by
    have : with_ role (List.map (·.1) ([] : List ((Nat × Nat) × (Nat × Nat)))) = role := by funext o n; simp [with_]
    rw [this]; exact .none _
  | ((o,n),(o',n')) :: rows, role, once, absent, there, alike => by
    obtain ⟨whole,some_,same⟩ := there _ (List.mem_cons_self ..)
    obtain ⟨size,align,sj,sk⟩ := alike _ (List.mem_cons_self ..)
    have gone := absent _ (List.mem_cons_self ..)
    dsimp only at whole some_ same size align sj sk gone
    obtain ⟨⟨i,p⟩,at_⟩ := Option.isSome_iff_exists.mp some_
    have ne : (o',n') ≠ (o,n) := fun e => by cases e; rw [whole] at gone; cases gone
    simp only [List.map_cons,List.nodup_cons] at once
    -- One section more.
    have one : layout (with_ role [(o,n)]) all outs own = {layout role all outs own with spot := fun l => if l = .part o n then some (i,p) else (layout role all outs own).spot l} := by
      refine congrArg (Packed.mk _) (funext fun k => ?_)
      cases k with
      | part a b =>
        by_cases e : (a,b) = (o,n)
        · cases e; simp [with_,same.trans at_]
        · have e' : ¬(Key.part a b = Key.part o n) := fun h => e (by cases h; rfl)
          simp only [with_,List.mem_singleton,e,e',ite_false,layout]
      | hidden a b =>
        by_cases e : (a,b) = (o,n)
        · cases e; simp [with_,layout,gone]
        · simp only [with_,List.mem_singleton,e,ite_false,layout]; simp
      | _ => simp [layout]
    have first : Step need (layout role all outs own) (layout (with_ role [(o,n)]) all outs own) := by
      rw [one]
      exact .fold (k := .part o' n') (by simp [layout,gone]) (by simp [layout,whole,at_]) size align sj sk
    have more := fold_steps (rows := rows) (role := with_ role [(o,n)]) once.2
      (fun r m => by
        have : r.1 ≠ (o,n) := fun e => once.1 (e ▸ List.mem_map_of_mem m)
        simp [with_,this,absent r (List.mem_cons_of_mem _ m)])
      (fun r m => by
        obtain ⟨w,rest⟩ := there r (List.mem_cons_of_mem _ m)
        refine ⟨?_,rest⟩
        unfold with_
        split
        · rfl
        · exact w)
      (fun r m => alike r (List.mem_cons_of_mem _ m))
    have end_ : with_ (with_ role [(o,n)]) (rows.map (·.1)) = with_ role (List.map (·.1) (((o,n),(o',n')) :: rows)) := by
      funext a b
      simp only [with_,List.map_cons,List.mem_cons]
      by_cases e : (a,b) ∈ rows.map (·.1) <;> by_cases e' : (a,b) = (o,n) <;> simp [e,e']
    exact .step first (end_ ▸ more)

#print axioms shift_step
#print axioms spread_all
#print axioms relocate_step
#print axioms fold_steps
#print axioms Follows.merge
#print axioms Follows.send
#print axioms join_step
end PeSteps
