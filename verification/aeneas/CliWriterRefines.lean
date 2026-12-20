import CliBytesRefines
/-! Fold the extracted writer transitions and compare their output with
the canonical, independently invertible encodings. The outer quote and
LF framing and the expansion of a Windows run are explicit here. -/
open Aeneas Aeneas.Std Result alloc.vec bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted

def octet (x : Std.U8) : UInt8 := ⟨x.bv⟩

private theorem octet_eq (x y : Std.U8) : octet x = octet y ↔ x = y := by
  constructor
  · exact fun h => UScalar.eq_of_val_eq (congrArg UInt8.toNat h)
  · exact congrArg octet

private theorem slash_eq (x : Std.U8) : octet x = slash ↔ x = 92#u8 := octet_eq x _
private theorem quote_eq (x : Std.U8) : octet x = quote ↔ x = 34#u8 := octet_eq x _

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private theorem addSlash (v : Vec Std.U8) (b : Std.U8)
    (room : v.val.length + 2 ≤ Std.Usize.max) :
    ∃ u, (do let t ← v.push 92#u8; t.push b) = ok u ∧ u.val = v.val ++ [92#u8, b] := by
  obtain ⟨t, first, ht⟩ := returned (Vec.push_spec v 92#u8 (by omega))
  obtain ⟨u, second, hu⟩ := returned (Vec.push_spec t b (by rw [ht]; simp; omega))
  exact ⟨u, by simp [first, second], by simp [hu, ht]⟩

private theorem posixOne (v : Vec Std.U8) (b : Std.U8)
    (room : v.val.length + 2 ≤ Std.Usize.max) :
    ∃ u, posix_byte v b = ok u ∧
      u.val = v.val ++ (if b = 92#u8 ∨ b = 34#u8 then [92#u8,b] else [b]) := by
  unfold posix_byte
  split
  · simp only [bind_ok, ↓reduceIte]
    exact addSlash v 92#u8 room
  · simp only [bind_ok, ↓reduceIte]
    exact addSlash v 34#u8 room
  · rename_i h92 h34
    have ne : ¬(b = 92#u8 ∨ b = 34#u8) := fun h => h.elim h92 h34
    obtain ⟨u, run, data⟩ := returned (Vec.push_spec v b (by omega))
    exact ⟨u, by simp [run], by rw [ite_eq_right ne, data]⟩

def writePosix (v : Vec Std.U8) : List Std.U8 → Result (Vec Std.U8)
  | [] => ok v
  | b :: bs => do
    let u ← posix_byte v b
    writePosix u bs

theorem posix_body (v : Vec Std.U8) (bs : List Std.U8)
    (room : v.val.length + 2 * bs.length ≤ Std.Usize.max) :
    ∃ u, writePosix v bs = ok u ∧
      u.val.map octet ++ [quote, lf] = v.val.map octet ++ emitPosix (bs.map octet) := by
  induction bs generalizing v with
  | nil => exact ⟨v, rfl, rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at room
    obtain ⟨u, call, hu⟩ := posixOne v b (by omega)
    have room' : u.val.length + 2 * bs.length ≤ Std.Usize.max := by
      rw [hu]
      split <;> simp <;> omega
    obtain ⟨r, run, hr⟩ := ih u room'
    refine ⟨r, by simp [writePosix, call, run], ?_⟩
    rw [hr, hu, List.map_cons, emitPosix]
    simp only [slash_eq, quote_eq]
    split <;> simp [show octet 92#u8 = slash by rfl]

def writeWindows (n : Std.Usize) : List Std.U8 → Result Bytes
  | [] => do
    let (m, b) ← WindowsWriter.close ⟨n⟩
    ok (slashes m.val ++ [octet b, lf])
  | b :: bs => do
    let (chunk, state) ← WindowsWriter.byte ⟨n⟩ b
    let rest ← writeWindows state.pending bs
    match chunk with
    | none => ok rest
    | some (m, c) => ok (slashes m.val ++ octet c :: rest)

theorem windows_body (n : Std.Usize) (bs : List Std.U8)
    (room : 2 * (n.val + bs.length) ≤ Std.Usize.max) :
    writeWindows n bs = ok (emitWindows n.val (bs.map octet)) := by
  induction bs generalizing n with
  | nil =>
    obtain ⟨m, mul, hm⟩ := returned (Usize.mul_spec (x := n) (y := 2#usize) (by scalar_tac))
    simp [writeWindows, WindowsWriter.close, mul, hm, Nat.mul_comm, emitWindows]
    rfl
  | cons b bs ih =>
    rw [List.length_cons] at room
    rw [writeWindows, List.map_cons, emitWindows]
    simp only [slash_eq, quote_eq]
    by_cases slash : b = 92#u8
    · obtain ⟨m, add, hm⟩ := returned (Usize.add_spec (x := n) (y := 1#usize) (by scalar_tac))
      have call := ih m (by rw [hm]; scalar_tac)
      simp [WindowsWriter.byte, slash, add, call, hm]
    have call := ih 0#usize (by scalar_tac)
    have take : core.mem.take core.default.DefaultUsize n = ok (n, 0#usize) := by
      simp [core.mem.take]
      rfl
    by_cases quote : b = 34#u8
    · obtain ⟨m, mul, hm⟩ := returned (Usize.mul_spec (x := n) (y := 2#usize) (by scalar_tac))
      obtain ⟨k, add, hk⟩ := returned (Usize.add_spec (x := m) (y := 1#usize) (by scalar_tac))
      simp [WindowsWriter.byte, take, quote, mul, add, hk, hm, Nat.mul_comm, call]
    · simp [WindowsWriter.byte, take, slash, quote, call]

def frame (win : Bool) (bs : List Std.U8) : Result Bytes := do
  if win then
    let body ← writeWindows 0#usize bs
    ok (quote :: body)
  else
    let body ← writePosix (Vec.new _) bs
    ok (quote :: (body.val.map octet ++ [quote, lf]))

private theorem word (win : Bool) (bs : List Std.U8)
    (room : 2 * bs.length ≤ Std.Usize.max) :
    frame win bs = ok (emit win (bs.map octet)) := by
  cases win
  · obtain ⟨v, call, out⟩ := posix_body (Vec.new _) bs (by simpa using room)
    simp [frame, call, out, emit]
  · have call := windows_body 0#usize bs (by simpa using room)
    simp [frame, call, emit]

def writeArgs (win : Bool) : List (List Std.U8) → Result Bytes
  | [] => ok []
  | b :: bs => do
    let w ← frame win b
    let rest ← writeArgs win bs
    ok (w ++ rest)

theorem emit_args (win : Bool) (args : List (List Std.U8))
    (room : ∀ b ∈ args, 2 * b.length ≤ Std.Usize.max) :
    writeArgs win args = ok ((args.map (List.map octet)).flatMap (emit win)) := by
  induction args with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.forall_mem_cons] at room
    simp [writeArgs, word win b room.1, ih room.2]

/-- Only the per-word temporary and arithmetic are bounded. The combined
wire and the canonical reader are lists, with no allocation model. -/
theorem recover (win : Bool) (args : List (List Std.U8))
    (room : ∀ b ∈ args, 2 * b.length ≤ Std.Usize.max) :
    ∃ raw, writeArgs win args = ok raw ∧
      readAll win raw.length raw = some (args.map (List.map octet)) :=
  ⟨_, emit_args win args room, CliResponse.roundtrip _ _⟩

end CliResponse.Extracted
