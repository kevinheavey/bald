import WasmLinkValidRead
import WasmLinkValidMove

/-! A function body is a list of tokens: an instruction, or a part of one that holds others, such as `block t` or `end`. The tree
that the decoder builds depends on its tokens alone (`code_step`). So two bodies whose tokens differ only in indices give
trees that differ only in indices (`Step.moved`). -/
namespace WasmLink
open CoreLink Tables

inductive Token where
  | «end»
  | block (type : BlockType)
  | loop (type : BlockType)
  | «if» (type : BlockType)
  | «else»
  | «try» (type : BlockType)
  | «catch» (tag : Option Nat)
  | delegate (label : Nat)
  | tryTable (type : BlockType) (catches : List Catch)
  | op (op : Op)

/-- What follows the first byte of a token. -/
def tokenAfter : Nat → Get Token
  | 0x0b => pure .end
  | 0x02 => do return .block (← readBlockType)
  | 0x03 => do return .loop (← readBlockType)
  | 0x04 => do return .if (← readBlockType)
  | 0x06 => do return .try (← readBlockType)
  | 0x05 => pure .else
  | 0x07 => do return .catch (some (← Decode.u32))
  | 0x19 => pure (.catch none)
  | 0x18 => do return .delegate (← Decode.u32)
  | 0x1f => do
    let t ← readBlockType
    return .tryTable t (← Decode.vector readCatch).toList
  | x => do return .op (← readOp x)

def readToken : Get Token := do tokenAfter (← Decode.byte)

theorem Local.tokenAfter (x : Nat) : Local (tokenAfter x) := by
  unfold WasmLink.tokenAfter
  split
  all_goals first
    | with_reducible exact .pure _
    | with_reducible exact .bind .blockType fun _ => .pure _
    | with_reducible exact .bind .u32 fun _ => .pure _
    | with_reducible exact .bind .blockType fun _ => .bind (.vector .catch) fun _ => .pure _
    | with_reducible exact .bind (.op _) fun _ => .pure _

theorem Local.token : Local readToken := .bind .nat fun x => .tokenAfter x

/-- Where the decoder is: the finished instructions of the innermost open body, and the bodies around it. -/
structure Place where
  now : Decode.Pieces
  outer : List (Decode.Frame × Decode.Pieces)

/-- What a token does: it ends the code, or the decoder goes on somewhere. -/
def Place.step (s : Place) : Token → Option (Sum Code Place)
  | .end => match s.outer with
    | [] => some (.inl s.now.close)
    | (frame, before)::outer => some (.inr ⟨frame.finish s.now.close::before, outer⟩)
  | .block t => some (.inr ⟨[], (.block t, s.now)::s.outer⟩)
  | .loop t => some (.inr ⟨[], (.loop t, s.now)::s.outer⟩)
  | .if t => some (.inr ⟨[], (.thenBody t, s.now)::s.outer⟩)
  | .try t => some (.inr ⟨[], (.tryBody t, s.now)::s.outer⟩)
  | .tryTable t cs => some (.inr ⟨[], (.tryTable t cs, s.now)::s.outer⟩)
  | .else => match s.outer with
    | (.thenBody t, before)::outer => some (.inr ⟨[], (.elseBody t s.now.close, before)::outer⟩)
    | _ => none
  | .catch tag => match s.outer with
    | (frame, before)::outer => (Decode.nextHandler tag s.now frame).map fun frame => .inr ⟨[], (frame, before)::outer⟩
    | [] => none
  | .delegate l => match s.outer with
    | (.tryBody t, before)::outer => some (.inr ⟨.tryDelegate t s.now.close l::before, outer⟩)
    | _ => none
  | .op x => some (.inr ⟨.op x::s.now, s.outer⟩)

theorem token_get {b p t q} : readToken b p = .ok (t, q) ↔ ∃ x m, Decode.byte b p = .ok (x, m) ∧ tokenAfter x b m = .ok (t, q) := get_bind

/-- `f` goes on from a token that is known. -/
private theorem one {P : Token → Nat → Prop} {g : Result (Token × Nat)} (h : g = .ok (t, m)) : (∃ u n, g = .ok (u, n) ∧ P u n) ↔ P t m := by
  constructor
  · rintro ⟨u, n, e, k⟩
    cases h.symm.trans e
    exact k
  · exact fun k => ⟨t, m, h, k⟩

private theorem none_ {P : Token → Nat → Prop} {g : Result (Token × Nat)} (h : g = .error e) : (∃ u n, g = .ok (u, n) ∧ P u n) ↔ False := by
  subst h; simp

/-- The decoder reads a token and does what it says. -/
theorem code_step {fuel : Nat} {s : Place} {b p c q} : Decode.code (fuel+1) s.now s.outer b p = .ok (c, q) ↔
    ∃ t m, readToken b p = .ok (t, m) ∧ ((s.step t = some (.inl c) ∧ m = q) ∨
      ∃ s', s.step t = some (.inr s') ∧ Decode.code fuel s'.now s'.outer b m = .ok (c, q)) := by
  obtain ⟨now, outer⟩ := s
  rw [Decode.code]
  cases hb : Decode.byte b p with
  | error e => rw [none_ (show readToken b p = .error e by simp only [readToken, bind, hb])]; dsimp only; rw [hb]; simp
  | ok x =>
    obtain ⟨x, m⟩ := x
    rw [show readToken b p = tokenAfter x b m by simp only [readToken, bind, hb]]
    dsimp only
    rw [hb]
    split
    · contradiction
    · rename_i h
      cases h
      rw [one (show tokenAfter 0x0b b _ = .ok (.end, _) from rfl)]
      cases outer <;> simp [Place.step]
    iterate 4
      · rename_i h
        cases h
        unfold Decode.code.enter
        cases hr : readBlockType b _ with
        | error e => rw [none_ (e := e) (by simp only [tokenAfter, bind, hr])]; simp
        | ok y => rw [one (m := y.2) (by simp only [tokenAfter, bind, hr]; rfl)]; simp [Place.step]
    · rename_i h
      cases h
      rw [one (show tokenAfter 0x05 b _ = .ok (.else, _) from rfl)]
      simp only [Place.step]
      split <;> simp
    · rename_i h
      cases h
      cases hr : Decode.u32 b _ with
      | error e => rw [none_ (e := e) (by simp only [tokenAfter, bind, hr])]; simp
      | ok y =>
        rw [one (m := y.2) (by simp only [tokenAfter, bind, hr]; rfl)]
        unfold Decode.code.clause
        cases outer with
        | nil => simp [Place.step]
        | cons f outer =>
          simp only [Place.step]
          cases h : Decode.nextHandler (some y.1) now f.1 <;> simp
    · rename_i h
      cases h
      rw [one (show tokenAfter 0x19 b _ = .ok (.catch none, _) from rfl)]
      unfold Decode.code.clause
      cases outer with
      | nil => simp [Place.step]
      | cons f outer =>
        simp only [Place.step]
        cases h : Decode.nextHandler none now f.1 <;> simp
    · rename_i h
      cases h
      cases hr : Decode.u32 b _ with
      | error e => rw [none_ (e := e) (by simp only [tokenAfter, bind, hr])]; simp
      | ok y =>
        obtain ⟨l, n⟩ := y
        rw [one (m := n) (by simp only [tokenAfter, bind, hr]; rfl)]
        simp only [Place.step]
        split
        · simp_all
        · rename_i h; cases h; simp
        · split
          · rename_i no; exact (no _ _ _ _ _ rfl rfl).elim
          · simp
    · rename_i h
      cases h
      cases hr : readBlockType b _ with
      | error e => rw [none_ (e := e) (by simp only [tokenAfter, bind, hr])]; simp
      | ok y =>
        dsimp only
        cases hc : Decode.vector readCatch b _ with
        | error e => rw [none_ (e := e) (by simp only [tokenAfter, bind, hr, hc])]; simp
        | ok z => rw [one (m := z.2) (by simp only [tokenAfter, bind, hr, hc]; rfl)]; simp [Place.step]
    · rename_i h
      cases h
      have : tokenAfter x = do return .op (← readOp x) := by
        unfold tokenAfter
        split <;> first | rfl | simp_all
      rw [this]
      cases hr : readOp x b _ with
      | error e => rw [none_ (e := e) (by simp only [bind, hr])]; simp
      | ok y => rw [one (m := y.2) (by simp only [bind, hr]; rfl)]; simp [Place.step]

/-! ## Renumbered tokens -/

section
open Decode

inductive Token.Moved (C D : Context) : Token → Token → Prop
  | «end» : Token.Moved C D .end .end
  | «else» : Token.Moved C D .else .else
  | block : t.Moved C D u → Token.Moved C D (.block t) (.block u)
  | loop : t.Moved C D u → Token.Moved C D (.loop t) (.loop u)
  | «if» : t.Moved C D u → Token.Moved C D (.if t) (.if u)
  | «try» : t.Moved C D u → Token.Moved C D (.try t) (.try u)
  | «catch» : TagMoved C D x y → Token.Moved C D (.catch x) (.catch y)
  | delegate : Token.Moved C D (.delegate l) (.delegate l)
  | tryTable : t.Moved C D u → CatchesMoved C D cs ds → Token.Moved C D (.tryTable t cs) (.tryTable u ds)
  | op : x.Moved C D y → Token.Moved C D (.op x) (.op y)

inductive PiecesMoved (C D : Context) : Pieces → Pieces → Prop
  | nil : PiecesMoved C D [] []
  | cons : (∀ a b, Code.Moved C D a b → Code.Moved C D (f a) (g b)) → PiecesMoved C D fs gs → PiecesMoved C D (f::fs) (g::gs)

theorem PiecesMoved.close {C D fs gs} (h : PiecesMoved C D fs gs) : Code.Moved C D fs.close gs.close := by
  suffices ∀ a b, Code.Moved C D a b → Code.Moved C D (fs.foldl (fun rest f => f rest) a) (gs.foldl (fun rest f => f rest) b) from
    this _ _ .nil
  induction h with
  | nil => exact fun _ _ k => k
  | cons x _ ih => exact fun _ _ k => ih _ _ (x _ _ k)

inductive ClausesMoved (C D : Context) : List (Option Nat × Code) → List (Option Nat × Code) → Prop
  | nil : ClausesMoved C D [] []
  | cons : TagMoved C D x y → Code.Moved C D a b → ClausesMoved C D cs ds → ClausesMoved C D ((x, a)::cs) ((y, b)::ds)

theorem ClausesMoved.handlers {C D cs ds} (h : ClausesMoved C D cs ds) : Handlers.Moved C D (handlers cs) (handlers ds) := by
  suffices ∀ a b, Handlers.Moved C D a b → Handlers.Moved C D (cs.foldl (fun rest (tag, body) => .on tag body rest) a)
      (ds.foldl (fun rest (tag, body) => .on tag body rest) b) from this _ _ .nil
  induction h with
  | nil => exact fun _ _ k => k
  | cons x c _ ih => exact fun _ _ k => ih _ _ (.on x c k)

inductive FrameMoved (C D : Context) : Decode.Frame → Decode.Frame → Prop
  | block : t.Moved C D u → FrameMoved C D (.block t) (.block u)
  | loop : t.Moved C D u → FrameMoved C D (.loop t) (.loop u)
  | thenBody : t.Moved C D u → FrameMoved C D (.thenBody t) (.thenBody u)
  | elseBody : t.Moved C D u → Code.Moved C D a b → FrameMoved C D (.elseBody t a) (.elseBody u b)
  | tryTable : t.Moved C D u → CatchesMoved C D cs ds → FrameMoved C D (.tryTable t cs) (.tryTable u ds)
  | tryBody : t.Moved C D u → FrameMoved C D (.tryBody t) (.tryBody u)
  | handler : t.Moved C D u → Code.Moved C D a b → ClausesMoved C D cs ds → TagMoved C D x y →
      FrameMoved C D (.handler t a cs x) (.handler u b ds y)

theorem FrameMoved.finish {C D f g a b c d} (h : FrameMoved C D f g) (k : Code.Moved C D a b) (r : Code.Moved C D c d) :
    Code.Moved C D (f.finish a c) (g.finish b d) := by
  cases h with
  | block t => exact .block t k r
  | loop t => exact .loop t k r
  | thenBody t => exact .cond t k .nil r
  | elseBody t y => exact .cond t y k r
  | tryTable t cs => exact .tryTable t cs k r
  | tryBody t => exact .tryCatch t k .nil r
  | handler t i cs x => exact .tryCatch t i (ClausesMoved.handlers (.cons x k cs)) r

theorem TagMoved.both {C D x y} (h : TagMoved C D x y) : (x = none ∧ y = none) ∨ ∃ a b, x = some a ∧ y = some b := by
  cases x <;> cases y <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨_, _, rfl, rfl⟩ | cases h

theorem nextHandler_moved {C D f g h fs gs x y} (m : FrameMoved C D f g) (t : TagMoved C D x y) (p : PiecesMoved C D fs gs)
    (k : nextHandler x fs f = some h) : ∃ i, nextHandler y gs g = some i ∧ FrameMoved C D h i := by
  cases m with
  | tryBody u => cases k; exact ⟨_, rfl, .handler u p.close .nil t⟩
  | handler u b cs t' =>
    rcases t'.both with ⟨rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · cases k
    · cases k; exact ⟨_, rfl, .handler u b (.cons t' p.close cs) t⟩
  | _ => cases k

inductive OuterMoved (C D : Context) : List (Decode.Frame × Pieces) → List (Decode.Frame × Pieces) → Prop
  | nil : OuterMoved C D [] []
  | cons : FrameMoved C D f g → PiecesMoved C D fs gs → OuterMoved C D o p → OuterMoved C D ((f, fs)::o) ((g, gs)::p)

structure Place.Moved (C D : Context) (s u : Place) : Prop where
  now : PiecesMoved C D s.now u.now
  outer : OuterMoved C D s.outer u.outer

inductive NextMoved (C D : Context) : Sum Code Place → Sum Code Place → Prop
  | done : Code.Moved C D a b → NextMoved C D (.inl a) (.inl b)
  | on : s.Moved C D u → NextMoved C D (.inr s) (.inr u)

theorem Place.step_moved {C D : Context} {s u : Place} {x y : Token} (h : s.Moved C D u) (t : x.Moved C D y) {n} (k : s.step x = some n) :
    ∃ m, u.step y = some m ∧ NextMoved C D n m := by
  obtain ⟨now, outer⟩ := s
  obtain ⟨now', outer'⟩ := u
  obtain ⟨hn, ho⟩ := h
  dsimp only at hn ho
  cases t with
  | «end» =>
    cases ho with
    | nil => cases k; exact ⟨_, rfl, .done hn.close⟩
    | cons f p o => cases k; exact ⟨_, rfl, .on ⟨.cons (fun _ _ r => f.finish hn.close r) p, o⟩⟩
  | «else» =>
    cases ho with
    | nil => cases k
    | cons f p o => cases f <;> cases k; exact ⟨_, rfl, .on ⟨.nil, .cons (.elseBody ‹_› hn.close) p o⟩⟩
  | block t => cases k; exact ⟨_, rfl, .on ⟨.nil, .cons (.block t) hn ho⟩⟩
  | loop t => cases k; exact ⟨_, rfl, .on ⟨.nil, .cons (.loop t) hn ho⟩⟩
  | «if» t => cases k; exact ⟨_, rfl, .on ⟨.nil, .cons (.thenBody t) hn ho⟩⟩
  | «try» t => cases k; exact ⟨_, rfl, .on ⟨.nil, .cons (.tryBody t) hn ho⟩⟩
  | tryTable t cs => cases k; exact ⟨_, rfl, .on ⟨.nil, .cons (.tryTable t cs) hn ho⟩⟩
  | «catch» x =>
    cases ho with
    | nil => cases k
    | cons f p o =>
      simp only [step, Option.map_eq_some_iff] at k ⊢
      obtain ⟨g, hg, rfl⟩ := k
      obtain ⟨i, hi, m⟩ := nextHandler_moved f x hn hg
      exact ⟨_, ⟨i, hi, rfl⟩, .on ⟨.nil, .cons m p o⟩⟩
  | delegate =>
    cases ho with
    | nil => cases k
    | cons f p o => cases f <;> cases k; exact ⟨_, rfl, .on ⟨.cons (fun _ _ r => .tryDelegate ‹_› hn.close r) p, o⟩⟩
  | op x => cases k; exact ⟨_, rfl, .on ⟨.cons (fun _ _ r => .op x r) hn, ho⟩⟩

end

end WasmLink
