import WriteOperation
import PatchedLink

/-! **The operations of a patch leave the file of a full link.** `PatchedLink` says what a full link writes. Here each of its
pieces is brought up to date by one operation of Bald's plan, or by none if its bytes are the old ones (`Serves`).
`operations_exact` runs `write_operation` for each and gets the file that the full link of the new inputs writes, but for its
build ID.

What `Serves` asks of a plan is what `build_patch_file` and `validate_patch_plan` check. That they do is not proved here. -/
open Aeneas Aeneas.Std Result bald_output_patch_windows bald_output_patch_windows.bald_output_patch_validate WindowGaps WriteOperation
open PatchedLink (Piece Written Keeps Apart Steady Mends Untouched Restored Resized)
namespace PatchedFile
variable {σ : Type} [Foreign σ]

abbrev Op {σ : Type} [Foreign σ] := ValidatedPatchOperation (σ := σ)

/-- One operation after the other. -/
inductive Runs (fill : Filling) (sections : List (Std.Usize × Std.Usize)) (n : Nat) : Image → List (Op (σ := σ)) → Image → Prop
  | nil (m) : Runs fill sections n m [] m
  | cons {m m' m'' op ops} (does : Does fill sections n m op m') (rest : Runs fill sections n m' ops m'') : Runs fill sections n m (op :: ops) m''

/-- How the plan brings a piece `p` of the old link to the piece `q` of the new one, in the old file `m`. -/
inductive Serves (fill : Filling) (sections : List (Std.Usize × Std.Usize)) (n : Nat) (m : Image) (p q : Piece Std.U8) : Option (Op (σ := σ)) → Prop
  /-- Outside its windows, the old file has the new bytes already. -/
  | none (window) (steady : Steady p q window)
      (same : ∀ k, k < q.bytes.length → ¬ window k → m (q.start + k) = q.bytes[k]?) : Serves fill sections n m p q none
  /-- The new bytes are copied around the windows. -/
  | window (w : ValidatedWindowPatch) (l : Windows) (steady : Steady p q (Inside l)) (shows : CopyWindow.Shows w.windows l)
      (windows : Ordered q.bytes.length 0 l) (start : w.output.start.val = q.start) (stop : w.output.end.val = q.start + q.bytes.length)
      (input : w.input.val = q.bytes) (tail : w.slot.end.val = w.output.end.val) (room : q.start + q.bytes.length ≤ q.stop) (inside : w.output.end.val ≤ n) :
      Serves fill sections n m p q (some (.Window w))
  /-- Only parts of the new bytes are copied. The file has the others, outside of the windows. -/
  | gaps (g : ValidatedGapsPatch) (window) (steady : Steady p q window) (stop : g.output.end.val = q.start + q.bytes.length)
      (tail : g.slot.end.val = g.output.end.val) (room : q.start + q.bytes.length ≤ q.stop) (inside : g.output.end.val ≤ n)
      (copies : ∀ c ∈ g.copies.val, Even n c ∧ q.start ≤ c.output.start.val ∧ c.output.end.val ≤ q.start + q.bytes.length ∧
        ∀ j, c.output.start.val ≤ j → j < c.output.end.val → ¬ window (j - q.start) ∧ c.input.val[j - c.output.start.val]? = q.bytes[j - q.start]?)
      (others : ∀ k, k < q.bytes.length → ¬ window k → (∀ c ∈ g.copies.val, ¬ (c.output.start.val ≤ q.start + k ∧ q.start + k < c.output.end.val)) →
        m (q.start + k) = q.bytes[k]?) :
      Serves fill sections n m p q (some (.Gaps g))
  /-- The size of a symbol is written anew. -/
  | field (w : ValidatedWrite) (steady : Steady p q fun _ => False) (short : Short n w) (start : w.output.start.val = q.start)
      (stop : w.output.end.val = q.start + q.bytes.length) (room : q.start + q.bytes.length ≤ q.stop) (bytes : stored w = q.bytes) :
      Serves fill sections n m p q (some (.FieldWrite w))
  /-- The section has another size in the same room. All of it is copied, and `writes` has what relocations leave. -/
  | resize (r : ValidatedResizePatch) (start : r.output.start.val = q.start) (stop : r.output.end.val = q.start + q.bytes.length)
      (input : r.input.val = q.bytes) (slot : r.slot.end.val = q.stop) (room : q.start + q.bytes.length ≤ q.stop) (inside : q.stop ≤ n)
      (code : q.start + q.bytes.length < q.stop → Coded sections (q.start + q.bytes.length) q.stop)
      (writes : ∀ w ∈ r.writes.val, Short n w ∧ q.start ≤ w.output.start.val ∧ w.output.end.val ≤ q.start + q.bytes.length)
      (fields : ∀ k, k < q.bytes.length → written r.writes.val (fun _ => none) (q.start + k) = q.field k) :
      Serves fill sections n m p q (some (.Resize r))

/-! ### One operation -/

theorem filled_nothing (fill : Filling) (sections : List (Std.Usize × Std.Usize)) (a : Nat) (m : Image) : filled fill sections a a m = m := by
  funext j
  exact ite_eq_right (by omega)

theorem placed_exact {q : Piece Std.U8} (cs : List ValidatedCopy) (m : Image) (j : Nat)
    (new : ∀ c ∈ cs, c.output.start.val ≤ j → j < c.output.end.val → c.input.val[j - c.output.start.val]? = q.bytes[j - q.start]?) :
    ((∃ c ∈ cs, c.output.start.val ≤ j ∧ j < c.output.end.val) → placed cs m j = q.bytes[j - q.start]?) ∧
    ((∀ c ∈ cs, ¬ (c.output.start.val ≤ j ∧ j < c.output.end.val)) → placed cs m j = m j) := by
  induction cs generalizing m with
  | nil => exact ⟨fun ⟨_,h,_⟩ => by simp at h,fun _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨hit,miss⟩ := ih (copied c.output.start.val c.output.end.val c.input.val m) fun d h => new d (List.mem_cons_of_mem _ h)
    have step : placed (c :: cs) m = placed cs (copied c.output.start.val c.output.end.val c.input.val m) := rfl
    rw [step]
    refine ⟨fun some_ => ?_,fun none_ => ?_⟩
    · by_cases later : ∃ d ∈ cs, d.output.start.val ≤ j ∧ j < d.output.end.val
      · exact hit later
      · rw [miss fun d h x => later ⟨d,h,x⟩]
        obtain ⟨d,mem,x⟩ := some_
        rcases List.mem_cons.mp mem with rfl | mem
        · rw [copied,ite_eq_left x]; exact new d List.mem_cons_self x.1 x.2
        · exact absurd ⟨d,mem,x⟩ later
    · rw [miss fun d h => none_ d (List.mem_cons_of_mem _ h),copied,ite_eq_right (none_ c List.mem_cons_self)]

/-- Writes decide a byte on their own, or leave it alone. -/
theorem written_exact (ws : List ValidatedWrite) (n : Nat) (short : ∀ w ∈ ws, Short n w) (m : Image) (j : Nat) :
    written ws m j = (written ws (fun _ => none) j).or (m j) := by
  suffices go : ∀ (ws : List ValidatedWrite) (_ : ∀ w ∈ ws, Short n w) (a b : Image), (a j = (b j).or (m j)) → written ws a j = (written ws b j).or (m j) from
    go ws short m _ (by simp)
  intro ws
  induction ws with
  | nil => exact fun _ _ _ h => h
  | cons w ws ih =>
    intro short a b h
    refine ih (fun v x => short v (List.mem_cons_of_mem _ x)) (copied _ _ (stored w) a) (copied _ _ (stored w) b) ?_
    unfold copied
    by_cases c : w.output.start.val ≤ j ∧ j < w.output.end.val
    · obtain ⟨_,eight,_⟩ := short w List.mem_cons_self
      have all : w.bytes.val.length = 8 := by simp
      have there : j - w.output.start.val < (stored w).length := by unfold stored; rw [List.length_take]; omega
      rw [ite_eq_left c,ite_eq_left c,List.getElem?_eq_getElem there]; rfl
    · rw [ite_eq_right c,ite_eq_right c]; exact h

theorem written_outside (ws : List ValidatedWrite) (m : Image) (j : Nat) (h : ∀ w ∈ ws, ¬ (w.output.start.val ≤ j ∧ j < w.output.end.val)) : written ws m j = m j := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    refine (ih _ fun v x => h v (List.mem_cons_of_mem _ x)).trans ?_
    exact ite_eq_right (h w List.mem_cons_self)

/-- A view shows one list of windows. -/
theorem shows_one {v : CopyWindow.View} {l l' : Windows} (h : CopyWindow.Shows v l) (h' : CopyWindow.Shows v l') : l = l' := by
  obtain ⟨⟨a,ra,la⟩,ga⟩ := h
  obtain ⟨⟨b,rb,lb⟩,gb⟩ := h'
  obtain rfl : a = b := ok_injective (ra.symm.trans rb)
  refine List.ext_getElem? fun i => ?_
  by_cases c : i < l.length
  · have top : i < 2 ^ UScalarTy.Usize.numBits := by have : a.val < 2 ^ UScalarTy.Usize.numBits := a.hBounds; omega
    obtain ⟨o,r1,e1⟩ := ga ⟨BitVec.ofNat _ i⟩
    obtain ⟨o',r2,e2⟩ := gb ⟨BitVec.ofNat _ i⟩
    obtain rfl : o = o' := ok_injective (r1.symm.trans r2)
    have is : (⟨BitVec.ofNat _ i⟩ : Std.Usize).val = i := Nat.mod_eq_of_lt top
    rw [is] at e1 e2
    exact e1.symm.trans e2
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- An operation that serves a piece mends it, and writes nothing outside of its room. -/
theorem mends {fill : Filling} {sections : List (Std.Usize × Std.Usize)} {n : Nat} {m m' : Image} {p q : Piece Std.U8} {op : Op (σ := σ)}
    (serves : Serves fill sections n m p q (some op)) (does : Does fill sections n m op m') :
    Mends fill m m' p q ∧ ∀ j, ¬ q.Has j → m' j = m j := by
  classical
  cases serves with
  | window w l steady shows windows start stop input tail room inside =>
    cases does with
    | window _ l' shows' windows' order input' _ slot =>
      obtain rfl := shows_one shows shows'
      rw [tail,filled_nothing]
      refine ⟨.restored (Inside l) steady fun j has => ⟨fun a b => ?_,fun c => ?_⟩,fun j c => ?_⟩
      · unfold Piece.Has at has
        rw [around,ite_eq_left ⟨by omega,by omega,by rw [start]; exact b⟩,input,start]
      · rw [around,ite_eq_right fun x => c ⟨by omega,by rw [← start]; exact x.2.2⟩]
      · unfold Piece.Has at c
        rw [around,ite_eq_right fun x => c ⟨by omega,by omega⟩]
  | gaps g window steady stop tail room inside copies others =>
    cases does with
    | gaps _ _ _ =>
      rw [tail,filled_nothing]
      have new := fun j => placed_exact (q := q) g.copies.val m j fun c mem a b => ((copies c mem).2.2.2 j a b).2
      refine ⟨.restored window steady fun j has => ⟨fun a b => ?_,fun c => ?_⟩,fun j c => ?_⟩
      · by_cases hit : ∃ c ∈ g.copies.val, c.output.start.val ≤ j ∧ j < c.output.end.val
        · exact (new j).1 hit
        · unfold Piece.Has at has
          rw [(new j).2 fun c mem x => hit ⟨c,mem,x⟩]
          have := others (j - q.start) (by omega) b fun c mem x => hit ⟨c,mem,by omega⟩
          rwa [show q.start + (j - q.start) = j by omega] at this
      · refine (new j).2 fun d mem x => c ⟨?_,((copies d mem).2.2.2 j x.1 x.2).1⟩
        have := (copies d mem).2.2.1; omega
      · refine (new j).2 fun d mem x => c ?_
        obtain ⟨_,a,b,_⟩ := copies d mem
        unfold Piece.Has; omega
  | field w steady short start stop room bytes =>
    cases does with
    | field _ _ =>
      refine ⟨.restored _ steady fun j has => ⟨fun a b => ?_,fun c => ?_⟩,fun j c => ?_⟩
      · unfold Piece.Has at has
        rw [copied,ite_eq_left (by omega),bytes,start]
      · rw [copied,ite_eq_right fun x => c ⟨by omega,id⟩]
      · unfold Piece.Has at c
        rw [copied,ite_eq_right fun x => c ⟨by omega,by omega⟩]
  | resize r start stop input slot room inside code writes fields =>
    cases does with
    | resize _ order input' _ _ short =>
      have hit (j : Nat) : written r.writes.val (filled fill sections r.output.end.val r.slot.end.val (copied r.output.start.val r.output.end.val r.input.val m)) j =
          (written r.writes.val (fun _ => none) j).or (filled fill sections r.output.end.val r.slot.end.val (copied r.output.start.val r.output.end.val r.input.val m) j) :=
        written_exact _ n short _ j
      have far (j : Nat) (h : j < q.start ∨ q.start + q.bytes.length ≤ j) (m : Image) : written r.writes.val m j = m j :=
        written_outside _ m j fun w mem x => by have := writes w mem; omega
      refine ⟨.resized ⟨fun k v lt f => ?_,fun k lt f => ?_,fun j a b => ?_⟩,fun j c => ?_⟩
      · rw [hit,fields k lt,f]; rfl
      · rw [hit,fields k lt,f,Option.none_or,filled,ite_eq_right (by omega),copied,ite_eq_left (by omega),input,start,Nat.add_sub_cancel_left]
      · rw [far j (.inr a),filled,ite_eq_left (by omega),stop,slot,ite_eq_left (code (by omega))]
      · unfold Piece.Has at c
        rw [far j (by omega),filled,ite_eq_right (by omega),copied,ite_eq_right (by omega)]

/-- **One operation on its own.** It leaves the bytes of the new link in the room of its piece and writes nothing else. This does not need
the rest of the file to be that of a full link, nor `Keeps`. -/
theorem one_exact {old new : Written Std.U8} (fills : new.fill = old.fill) {sections : List (Std.Usize × Std.Usize)} {n : Nat} {m m' : Image}
    {p q : Piece Std.U8} {op : Op (σ := σ)} (stop : q.stop = p.stop) (was : ∀ j, p.Has j → m j = old.byte p j)
    (serves : Serves new.fill sections n m p q (some op)) (does : Does new.fill sections n m op m') :
    (∀ j, q.Has j → m' j = new.byte q j) ∧ ∀ j, ¬ q.Has j → m' j = m j :=
  ⟨(mends serves does).1.exact fills stop was,(mends serves does).2⟩

/-! ### All operations -/

/-- Whether a plan serves a piece depends only on the bytes in its room. -/
theorem serves_same {fill : Filling} {sections : List (Std.Usize × Std.Usize)} {n : Nat} {m m' : Image} {p q : Piece Std.U8} {op : Option (Op (σ := σ))}
    (room : q.start + q.bytes.length ≤ q.stop) (same : ∀ j, q.Has j → m' j = m j) (serves : Serves fill sections n m p q op) : Serves fill sections n m' p q op := by
  have there : ∀ k, k < q.bytes.length → m' (q.start + k) = m (q.start + k) := fun k lt => same _ ⟨by omega,by omega⟩
  cases serves with
  | none w s h => exact .none w s fun k lt o => (there k lt).trans (h k lt o)
  | window w l a b c d e f g h i => exact .window w l a b c d e f g h i
  | gaps g w a b c d e f h => exact .gaps g w a b c d e f fun k lt o x => (there k lt).trans (h k lt o x)
  | field w a b c d e f => exact .field w a b c d e f
  | resize r a b c d e f g h i => exact .resize r a b c d e f g h i

theorem mends_same {fill : Filling} {a b a' b' : Image} {p q : Piece Std.U8} (before : ∀ j, q.Has j → a' j = a j) (after : ∀ j, q.Has j → b' j = b j)
    (room : q.start + q.bytes.length ≤ q.stop) (h : Mends fill a b p q) : Mends fill a' b' p q := by
  cases h with
  | untouched w s d => exact .untouched w s fun j x => ⟨by rw [before j x,after j x]; exact (d j x).1,by rw [before j x]; exact (d j x).2⟩
  | restored w s d => exact .restored w s fun j x => ⟨by rw [after j x]; exact (d j x).1,by rw [before j x,after j x]; exact (d j x).2⟩
  | resized d =>
    have there : ∀ k, k < q.bytes.length → b' (q.start + k) = b (q.start + k) := fun k lt => after _ ⟨by omega,by omega⟩
    exact .resized ⟨fun k v lt f => (there k lt).trans (d.fields k v lt f),fun k lt f => (there k lt).trans (d.copied k lt f),
      fun j lo hi => (after j ⟨by omega,hi⟩).trans (d.filled j lo hi)⟩

/-- A piece before and after the edit, and the operation for it. -/
abbrev Step {σ : Type} [Foreign σ] := (Piece Std.U8 × Piece Std.U8) × Option (Op (σ := σ))

theorem all_mended {fill : Filling} {sections : List (Std.Usize × Std.Usize)} {n : Nat} (steps : List (Step (σ := σ)))
    (rooms : ∀ s ∈ steps, s.1.2.start + s.1.2.bytes.length ≤ s.1.2.stop)
    (apart : steps.Pairwise fun s t => s.1.2.stop ≤ t.1.2.start ∨ t.1.2.stop ≤ s.1.2.start) :
    ∀ {m m' : Image}, (∀ s ∈ steps, Serves fill sections n m s.1.1 s.1.2 s.2) → Runs fill sections n m (steps.filterMap (·.2)) m' →
      (∀ s ∈ steps, Mends fill m m' s.1.1 s.1.2) ∧ ∀ j, (∀ s ∈ steps, ¬ s.1.2.Has j) → m' j = m j := by
  induction steps with
  | nil =>
    intro m m' _ runs
    cases runs
    exact ⟨fun _ h => by simp at h,fun _ _ => rfl⟩
  | cons s steps ih =>
    intro m m' serves runs
    obtain ⟨⟨p,q⟩,op⟩ := s
    obtain ⟨far,apart'⟩ := List.pairwise_cons.mp apart
    have rooms' := fun t h => rooms t (List.mem_cons_of_mem _ h)
    have here := serves _ List.mem_cons_self
    have miss : ∀ t ∈ steps, ∀ j, t.1.2.Has j → ¬ q.Has j := fun t h j a b => by
      have := far t h
      unfold Piece.Has at a b
      dsimp only at this; omega
    have hidden : ∀ j, q.Has j → ∀ t ∈ steps, ¬ t.1.2.Has j := fun j a t h b => miss t h j b a
    cases op with
    | none =>
      obtain ⟨mended,rest⟩ := ih rooms' apart' (fun t h => serves t (List.mem_cons_of_mem _ h)) runs
      refine ⟨fun t mem => ?_,fun j no => rest j fun t h => no t (List.mem_cons_of_mem _ h)⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · cases here with
        | none w steady same =>
          refine .untouched w steady fun j has => ⟨rest j (hidden j has),fun lt o => ?_⟩
          have := same (j - q.start) (by unfold Piece.Has at has; dsimp only at has lt ⊢; omega) o
          rwa [show q.start + (j - q.start) = j by unfold Piece.Has at has; dsimp only at has; omega] at this
      · exact mended t mem
    | some op =>
      cases runs with
      | @cons _ m1 _ _ _ does runs =>
        obtain ⟨one,quiet⟩ := mends here does
        obtain ⟨mended,rest⟩ := ih rooms' apart' (fun t h => serves_same (rooms' t h) (fun j a => quiet j (miss t h j a)) (serves t (List.mem_cons_of_mem _ h))) runs
        refine ⟨fun t mem => ?_,fun j no => (rest j fun t h => no t (List.mem_cons_of_mem _ h)).trans (quiet j (no _ List.mem_cons_self))⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact mends_same (fun _ _ => rfl) (fun j has => rest j (hidden j has)) (rooms _ List.mem_cons_self) one
        · exact mends_same (fun j a => (quiet j (miss t mem j a)).symm) (fun _ _ => rfl) (rooms' t mem) (mended t mem)

/-- An operation that serves a piece passes the checks of `Does`. -/
theorem serves_does {fill : Filling} {sections : List (Std.Usize × Std.Usize)} {n : Nat} {m : Image} {p q : Piece Std.U8} {op : Op (σ := σ)}
    (serves : Serves fill sections n m p q (some op)) : ∃ m', Does fill sections n m op m' := by
  cases serves with
  | window w l _ shows windows start stop input tail _ inside =>
    have size : w.output.end.val - w.output.start.val = q.bytes.length := by omega
    exact ⟨_,.window w l shows (by rw [size]; exact windows) (by omega) (by rw [size,input]) inside (by omega)⟩
  | gaps g _ _ _ tail _ inside copies _ => exact ⟨_,.gaps g (fun c h => (copies c h).1) (by omega)⟩
  | field w _ short _ _ _ _ => exact ⟨_,.field w short⟩
  | resize r start stop input slot room inside _ writes _ =>
    exact ⟨_,.resize r (by omega) (by rw [input]; omega) (by omega) (by omega) fun w h => (writes w h).1⟩

/-- So all of them can run, one after the other. -/
theorem serves_runs {fill : Filling} {sections : List (Std.Usize × Std.Usize)} {n : Nat} (steps : List (Step (σ := σ)))
    (rooms : ∀ s ∈ steps, s.1.2.start + s.1.2.bytes.length ≤ s.1.2.stop)
    (apart : steps.Pairwise fun s t => s.1.2.stop ≤ t.1.2.start ∨ t.1.2.stop ≤ s.1.2.start) :
    ∀ {m : Image}, (∀ s ∈ steps, Serves fill sections n m s.1.1 s.1.2 s.2) → ∃ m', Runs fill sections n m (steps.filterMap (·.2)) m' := by
  induction steps with
  | nil => exact fun _ => ⟨_,.nil _⟩
  | cons s steps ih =>
    intro m serves
    obtain ⟨⟨p,q⟩,op⟩ := s
    obtain ⟨far,apart'⟩ := List.pairwise_cons.mp apart
    have rooms' := fun t h => rooms t (List.mem_cons_of_mem _ h)
    cases op with
    | none => exact ih rooms' apart' fun t h => serves t (List.mem_cons_of_mem _ h)
    | some op =>
      have here := serves _ List.mem_cons_self
      obtain ⟨m1,does⟩ := serves_does here
      obtain ⟨m',rest⟩ := ih rooms' apart' fun t h => serves_same (rooms' t h) (fun j a => (mends here does).2 j fun b => by
        have : q.stop ≤ t.1.2.start ∨ t.1.2.stop ≤ q.start := far t h
        have b : q.start ≤ j ∧ j < q.stop := b
        have a : t.1.2.start ≤ j ∧ j < t.1.2.stop := a
        omega) (serves t (List.mem_cons_of_mem _ h))
      exact ⟨m',.cons does rest⟩

variable [ForeignCalls σ]

/-- Bald applies the operations in their order. -/
def apply (slack : Slack) (map : Slice Std.U8) (ops : List (Op (σ := σ))) : Result (Slice Std.U8) := ops.foldlM (fun map op => write_operation map op slack) map

theorem apply_exact {fill : Filling} {n : Nat} {slack : Slack} (fills : Fills slack fill) {m m' : Image} {ops : List (Op (σ := σ))}
    (runs : Runs fill slack.exec_ranges.val n m ops m') : ∀ {map : Slice Std.U8}, Holds n m map → ∃ out, apply slack map ops = ok out ∧ Holds n m' out := by
  induction runs with
  | nil => exact fun h => ⟨_,rfl,h⟩
  | cons does _ ih =>
    intro map h
    obtain ⟨mid,run,h'⟩ := operation_exact h slack fill fills _ does
    obtain ⟨out,rest,is⟩ := ih h'
    exact ⟨out,by unfold apply at rest ⊢; rw [List.foldlM_cons]; exact (Straight.pass run _).trans rest,is⟩

/-- **The patched file is the one of a full link.** The old file is what a full link of the old inputs wrote, the edit keeps the
layout, and the plan serves every piece. Then the operations leave a file that is, once its build ID is computed again, what a
full link of the new inputs writes. -/
theorem operations_exact {old new : Written Std.U8} {steps : List (Step (σ := σ))} (keeps : Keeps old new (steps.map (·.1))) (apart : Apart old)
    (rooms : ∀ s ∈ steps, s.1.2.start + s.1.2.bytes.length ≤ s.1.2.stop) {slack : Slack} (fills : Fills slack new.fill)
    {map : Slice Std.U8} (full : Holds map.val.length old.image map)
    (serves : ∀ s ∈ steps, Serves new.fill slack.exec_ranges.val map.val.length old.image s.1.1 s.1.2 s.2) :
    ∃ out, apply slack map (steps.filterMap (·.2)) = ok out ∧ PatchedLink.stamped new.zero new.stamp (out.val[·]?) = new.image := by
  have pieces : new.pieces = steps.map (·.1.2) := by rw [keeps.after]; simp [List.map_map,Function.comp_def]
  have apart' : steps.Pairwise fun s t => s.1.2.stop ≤ t.1.2.start ∨ t.1.2.stop ≤ s.1.2.start := by
    have := apart.pieces
    rw [keeps.before,List.map_map,List.pairwise_map] at this
    refine this.imp_of_mem fun {s t} a b h => ?_
    have x := keeps.rooms _ (List.mem_map_of_mem a)
    have y := keeps.rooms _ (List.mem_map_of_mem b)
    simp only [Function.comp_apply] at h
    omega
  obtain ⟨m,runs⟩ := serves_runs steps rooms apart' serves
  obtain ⟨out,run,is⟩ := apply_exact fills runs full
  obtain ⟨mended,rest⟩ := all_mended steps rooms apart' serves runs
  refine ⟨out,run,?_⟩
  have bytes : (out.val[·]?) = m := funext is.2
  rw [bytes]
  refine PatchedLink.patched keeps apart rfl (fun x listed => ?_) fun j no _ => rest j fun s h => no _ (by rw [pieces]; exact List.mem_map_of_mem h)
  obtain ⟨s,mem,rfl⟩ := List.mem_map.mp listed
  exact mended s mem

#print axioms operations_exact
#print axioms one_exact

end PatchedFile
