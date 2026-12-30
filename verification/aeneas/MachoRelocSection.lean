import IteratorStream
import LoopRounds
import MachoRelocNames
import MachoLinkInPlace

/-! Bald relocates a section with one relocation after another, in place. If it does each as the claim asks, the finished
section is the one that the claim computes from the contents of the object file. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open bald_macho_reloc_field LinkBytes
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoLink.InPlace (Want Apart Done Writes)
namespace MachoRelocSection
open MachoRelocBytes MachoRelocNames

variable {N E L T I : Type} {arm : Bool} {find : Names N E} {asks : section.Link L N E} {link : L} {sites : section.Sites T N E}
  {place : section.Place}
  {it : core.iter.traits.iterator.Iterator I PairedRelocation}

/-- A round of a loop that fails. -/
private theorem fails_at {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {e : Error} (h : body x = fail e) : loop body x = fail e := by
  rw [loop.eq_1]; simp [h]

/-- The second half of a pair, which is relocated with the first. -/
def second (x : PairedRelocation) : Bool := match x.pairing with | .Minuend => true | _ => false

/-- A field that was not refused holds what the claim asks for. -/
theorem written {now next : Slice Std.U8} {x : CoreLink.Result MachoLink.Reloc.Output}
    (does : Does (E := E) now next (.Ok ()) x) : ∃ o, x = .ok o ∧ Writes (bytes now.val) (bytes next.val) o := by
  unfold Does at does
  split at does
  · rename_i ps
    refine ⟨_,rfl,?_⟩
    have := does.2
    simp only [stores,← MachoLink.InPlace.le_fixed] at this
    exact this
  · obtain ⟨_,v,put,holds⟩ := does
    refine ⟨_,rfl,v,?_,holds⟩
    rw [MachoLink.InPlace.le_fixed]; exact put
  · obtain ⟨e,h⟩ := does; cases h

/-- Only the bytes that belong to `w` differ. -/
structure Frame (w : Want) (now next : Slice Std.U8) : Prop where
  size : next.val.length = now.val.length
  others : ∀ j, ¬w.touches j → (bytes next.val).data[j]? = (bytes now.val).data[j]?

/-- What Bald does for one item, in the section `now` and the state `v`. -/
def one (arm : Bool) (find : Names N E) (asks : section.Link L N E) (link : L) (sites : section.Sites T N E) (place : section.Place)
    (now : Slice Std.U8) (v : T) (x : PairedRelocation) : Result (core.result.Result Unit E × Slice Std.U8 × T) := do
  let addend ← if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64
  match x.pairing with
  | .Single => section.single arm find asks sites now link v x.index x.reloc addend place
  | .Subtrahend other => do
    let (r,next) ← section.pair find asks now link x.reloc other addend
    ok (r,next,v)
  | .Minuend => ok (.Ok (),now,v)

/-- Bald notes an error to report it in the end. The proofs know beforehand whether it will (`Noted`). In a link where it will not, a place that
notes one is never reached: there the translated Rust fails with `undef`, and nothing is said about it. -/
def Unreached {A : Type} (Noted : Prop) (m : Result A) : Prop := ¬Noted ∧ m = fail .undef

/-- Bald relocates `x` as `w` asks, wherever the bytes that matter are still those of the object file. `Kept` holds of the
state of the link in between. -/
def Meets (one : Slice Std.U8 → T → PairedRelocation → Result (core.result.Result Unit E × Slice Std.U8 × T)) (Kept : T → Prop)
    (Noted : Prop) (data : Slice Std.U8) (x : PairedRelocation) (w : Want) : Prop :=
  ∀ now v, Kept v → now.val.length = data.val.length →
    (∀ j, w.touches j → (bytes now.val).data[j]? = (bytes data.val).data[j]?) →
    Unreached Noted (one now v x) ∨ ∃ r next v', one now v x = ok (r,next,v') ∧ Kept v' ∧
      (r = .Ok () → (Noted ∧ Frame w now next) ∨ Does (E := E) now next (.Ok ()) (w.out (bytes now.val)))

theorem addend_is (x : PairedRelocation) : ∃ a, bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x = ok a ∧ a.val = (x.explicit_addend.map (·.value.val)).getD 0 := by
  unfold bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend
  cases x.explicit_addend <;> exact ⟨_,rfl,rfl⟩

/-- Bald takes the second half of a pair for done. -/
theorem second_is {x : PairedRelocation} (h : second x = true) (now : Slice Std.U8) (v : T) :
    one arm find asks link sites place now v x = ok (.Ok (),now,v) := by
  have minuend : x.pairing = .Minuend := by unfold second at h; split at h <;> first | assumption | cases h
  obtain ⟨a,added,_⟩ := addend_is x
  cases arm <;> simp only [one,added,minuend,ite_true,Bool.false_eq_true,ite_false,bind_ok]

theorem bound {A B : Type} {m : Result A} {f : A → Result B} {y : B} (h : (m >>= f) = ok y) : ∃ a, m = ok a ∧ f a = ok y := by
  cases m with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem fails {A B : Type} {m : Result A} {f : A → B} {e : Error} (h : (m >>= fun a => ok (f a)) = fail e) : m = fail e := by
  cases m with
  | ret a => simp at h
  | div => simp at h
  | vis i k =>
    rw [Result.fail_eq_vis] at h ⊢
    rw [bind_tc_vis] at h
    cases Result.vis.injEq h
    congr 1
    funext x
    exact x.elim

/-- The loop only goes on after a success. -/
def goes_on {J : Type} (j : J) (r : core.result.Result Unit E) (next : Slice Std.U8) (w : T) :
    ControlFlow (J × Slice Std.U8 × T) (core.result.Result Unit E × Slice Std.U8 × T) :=
  match r with
  | .Ok _ => .cont (j,next,w)
  | .Err e => .done (.Err e,next,w)

/-- A round of the loop. -/
theorem round {i j : I} {x : PairedRelocation} (step : it.next i = ok (some x,j)) {now next : Slice Std.U8} {v w : T} {r}
    (did : one arm find asks link sites place now v x = ok (r,next,w)) :
    section.apply_loop.body arm find asks sites it link place i now v =
      ok (goes_on j r next w) := by
  have branch {m : Result (core.result.Result Unit E × Slice Std.U8 × T)} (did : m = ok (r,next,w)) : (do
      let (r,out1,sites1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (ControlFlow.cont (j,out1,sites1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame E) residual
        ok (ControlFlow.done (r1,out1,sites1))) =
      ok (goes_on j r next w) := by
    subst did
    cases r <;> simp only [bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,goes_on]
  obtain ⟨a,added,_⟩ := addend_is x
  have adds : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64) = ok (if arm then a else 0#i64) := by cases arm <;> simp [added]
  unfold one at did
  unfold section.apply_loop.body
  rw [adds] at did
  rw [step]
  simp only [bind_ok,uncurry,adds] at did ⊢
  cases p : x.pairing with
  | Single => rw [p] at did; dsimp only at did ⊢; exact branch did
  | Subtrahend other =>
    rw [p] at did
    simp only at did ⊢
    obtain ⟨⟨r',next'⟩,ran,did⟩ := bound did
    obtain ⟨rfl,rfl,rfl⟩ : r' = r ∧ next' = next ∧ v = w := by simpa using did
    rw [ran]
    cases r' <;> simp only [bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from,goes_on]
  | Minuend =>
    rw [p] at did
    obtain ⟨rfl,rfl,rfl⟩ : .Ok () = r ∧ now = next ∧ v = w := by simpa using did
    rfl

/-- A round that fails. -/
theorem round_stops {i j : I} {x : PairedRelocation} (step : it.next i = ok (some x,j)) {now : Slice Std.U8} {v : T}
    (did : one arm find asks link sites place now v x = fail .undef) :
    section.apply_loop.body arm find asks sites it link place i now v = fail .undef := by
  obtain ⟨a,added,_⟩ := addend_is x
  have adds : (if arm then bald_macho_reloc.bald_macho_read.pairs.PairedRelocation.addend x else ok 0#i64) = ok (if arm then a else 0#i64) := by cases arm <;> simp [added]
  unfold one at did
  unfold section.apply_loop.body
  rw [adds] at did
  rw [step]
  simp only [bind_ok,uncurry,adds] at did ⊢
  cases p : x.pairing with
  | Single => rw [p] at did; dsimp only at did ⊢; rw [did]; simp
  | Subtrahend other =>
    rw [p] at did
    simp only at did ⊢
    rw [fails (m := section.pair find asks now link x.reloc other (if arm then a else 0#i64)) (f := fun y => (y.1,y.2,v)) did]
    simp
  | Minuend => rw [p] at did; simp at did

/-- What holds between two relocations: all before are done, or there is an error to report and the rest is as it was. -/
def Between (Noted : Prop) (data : Slice Std.U8) (wants : List Want) (now : Slice Std.U8) : Prop :=
  Done (bytes data.val) wants (bytes now.val) ∨
    Noted ∧ now.val.length = data.val.length ∧
      ∀ j, (∀ w ∈ wants, ¬w.touches j) → (bytes now.val).data[j]? = (bytes data.val).data[j]?

theorem loop_is {Kept : T → Prop} {Noted : Prop} {data : Slice Std.U8} {i : I} {items : List PairedRelocation}
    (reads : IteratorStream.Reads it.next i items) :
    ∀ {done_ wants : List Want} {now : Slice Std.U8} {v : T},
      List.Forall₂ (Meets (one arm find asks link sites place) Kept Noted data) (items.filter fun x => !second x) wants →
      (done_ ++ wants).Pairwise Apart → Kept v → Between Noted data done_ now →
      Unreached Noted (section.apply_loop arm find asks sites it i now link v place) ∨
      ∃ r after v', section.apply_loop arm find asks sites it i now link v place = ok (r,after,v') ∧ Kept v' ∧
        (r = .Ok () → Between Noted data (done_ ++ wants) after) := by
  induction reads with
  | @nil i j stop =>
    intro done_ wants now v each _ kept so_far
    cases each
    rw [List.append_nil]
    exact .inr ⟨.Ok (),now,v,LoopRounds.last (by simp only [section.apply_loop.body,stop,bind_ok,uncurry]),kept,fun _ => so_far⟩
  | @cons i j x items step rest ih =>
    intro done_ wants now v each apart kept so_far
    have goes {next : Slice Std.U8} {w' : T} (did : one arm find asks link sites place now v x = ok (.Ok (),next,w')) :
        section.apply_loop arm find asks sites it i now link v place = section.apply_loop arm find asks sites it j next link w' place :=
      LoopRounds.more (round step did)
    by_cases again : second x = true
    · rw [List.filter_cons_of_neg (by simp [again])] at each
      rw [goes (second_is again now v)]
      exact ih each apart kept so_far
    · rw [List.filter_cons_of_pos (by simpa using again)] at each
      cases each with
      | @cons _ w _ wants meets each =>
        have far : ∀ u ∈ done_, Apart u w := fun u mem => (List.pairwise_append.mp apart).2.2 u mem w (.head _)
        rw [show done_ ++ w :: wants = (done_ ++ [w]) ++ wants by simp] at apart ⊢
        have fresh : now.val.length = data.val.length ∧
            ∀ j, w.touches j → (bytes now.val).data[j]? = (bytes data.val).data[j]? := by
          rcases so_far with h | ⟨_,size,others⟩
          · exact ⟨by simpa using h.size,h.fresh far⟩
          · exact ⟨size,fun j here => others j fun u mem there => far u mem j ⟨there,here⟩⟩
        rcases meets now v kept fresh.1 fresh.2 with ⟨no,failed⟩ | ⟨r,next,w',did,kept',does⟩
        · exact .inl ⟨no,fails_at (round_stops step failed)⟩
        cases r with
        | Err e =>
          exact .inr ⟨.Err e,next,w',LoopRounds.last (round step did),kept',nofun⟩
        | Ok u =>
          have then_ : Between Noted data (done_ ++ [w]) next := by
            have grown {j : Nat} (no : ∀ u ∈ done_ ++ [w], ¬u.touches j) : ¬w.touches j ∧ ∀ u ∈ done_, ¬u.touches j :=
              ⟨no w (List.mem_append_right _ (.head _)),fun u mem => no u (List.mem_append_left _ mem)⟩
            have others : ∀ j, (∀ u ∈ done_, ¬u.touches j) → (bytes now.val).data[j]? = (bytes data.val).data[j]? := by
              rcases so_far with h | ⟨_,_,h⟩
              · exact h.others
              · exact h
            rcases does rfl with ⟨noted,frame⟩ | does
            · exact .inr ⟨noted,frame.size.trans fresh.1,fun j no => (frame.others j (grown no).1).trans (others j (grown no).2)⟩
            · obtain ⟨o,given,writes⟩ := written does
              rcases so_far with h | ⟨noted,_,_⟩
              · exact .inl (h.one far given writes)
              · have alone := (Done.none (bytes now.val)).one (w := w) nofun given writes
                refine .inr ⟨noted,?_,fun j no => ?_⟩
                · have := alone.size
                  simp only [bytes_size] at this
                  exact this.trans fresh.1
                · exact (alone.others j fun u mem => by rw [List.mem_singleton.mp mem]; exact (grown no).1).trans (others j (grown no).2)
          rw [goes did]
          exact ih each apart kept' then_

/-- **A section.** The relocations that `items` gives, and that the claim reads as `wants`, leave the section that the claim
computes, unless Bald reports an error. -/
theorem relocates {Kept : T → Prop} {Noted : Prop} {data : Slice Std.U8} {i : I} {items : List PairedRelocation} {wants : List Want} {v : T}
    (reads : IteratorStream.Reads it.next i items)
    (each : List.Forall₂ (Meets (one arm find asks link sites place) Kept Noted data) (items.filter fun x => !second x) wants)
    (apart : wants.Pairwise Apart) (kept : Kept v) :
    Unreached Noted (section.apply arm find asks sites it data link v i place) ∨
    ∃ r after v', section.apply arm find asks sites it data link v i place = ok (r,after,v') ∧ Kept v' ∧
      (r = .Ok () → ¬Noted → Done (bytes data.val) wants (bytes after.val)) := by
  rcases loop_is (done_ := []) reads each apart kept (.inl (.none _)) with no | ⟨r,after,v',run,kept',rest⟩
  · exact .inl no
  exact .inr ⟨r,after,v',run,kept',fun ok_ no => (rest ok_).resolve_right fun h => no h.1⟩

#print axioms relocates

end MachoRelocSection
