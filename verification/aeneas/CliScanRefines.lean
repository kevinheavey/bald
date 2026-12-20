import CliScan
import CliDriver

/-! The scanner can be verified without enumerating the option tables.
The arity function may inspect the head and one following word.
The marker scan is discharged in CliDarwinRefines. -/
open Aeneas Aeneas.Std Result bald_driver_options
namespace CliDriver.Extracted

def origin : Origin → ProgramDriver
  | .native => .Native
  | .bfd => .Gnu
  | .ld => .Ld
  | .elf => .Elf
  | .macho => .Macho
  | .coff => .Coff

def driver : Grammar → Driver
  | .native => .Native
  | .bfd => .Gnu
  | .ld => .Ld
  | .gnuPe => .GnuPe
  | .elf => .Elf
  | .mingw => .Mingw
  | .macho => .Macho
  | .coff => .Coff

theorem base (o : Origin) (pe : Bool) :
    (origin o).grammar pe = ok (driver (grammar o pe false)) := by
  cases o <;> cases pe <;> rfl

theorem llvm_syntax (g : Grammar) : (driver g).llvm = ok (llvm g) := by
  cases g <;> rfl

theorem selection {σ : Type} [scan.Arity σ] (o : Origin) (args : Slice Str) (pe marker : Bool)
    (detected : scan.macho_options args = ok marker) :
    scan.selected_driver (origin o) args pe = ok (driver (grammar o pe marker)) := by
  cases o <;> cases pe <;> cases marker <;>
    simp [scan.selected_driver, base, driver, grammar, Driver.Insts.CoreCmpPartialEqDriver.eq,
      Discriminant.read_discriminant, Driver.read_discriminant, detected]

private theorem returned {α : Type} {m : Result α} {P : α → Prop} (h : WP.spec m P) :
    ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

/-- Head is in bounds. Arity itself can be arbitrarily large up to usize::MAX. -/
theorem bounds (head limit arity : Std.Usize) (h : head.val < limit.val) :
    ∃ r, bald_driver_option_bounds.value_range head limit arity = ok r ∧
      head + 1#usize = ok r.start ∧ r.start.val = head.val + 1 ∧
      r.end.val = r.start.val + min arity.val (limit.val - r.start.val) := by
  obtain ⟨start, add, hs⟩ := returned (Usize.add_spec (x := head) (y := 1#usize) (by scalar_tac))
  change start.val = head.val + 1 at hs
  obtain ⟨n, sub, hn, _⟩ := returned (Usize.sub_spec (x := limit) (y := start) (by scalar_tac))
  let width := core.cmp.impls.OrdUsize.min arity n
  have hw : width.val = min arity.val (limit.val - start.val) := by simp [width, hn]
  obtain ⟨stop, finish, ht⟩ :=
    returned (Usize.add_spec (x := start) (y := width) (by scalar_tac))
  refine ⟨⟨start, stop⟩, ?_, add, hs, by rw [ht, hw]⟩
  simp only [bald_driver_option_bounds.value_range, add, sub, lift, bind_ok]
  rw [finish]
  simp

variable {σ : Type} [scan.Arity σ]

abbrev advance :=
  scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next

private theorem peek (args : Slice Str) (i : Std.Usize) :
    core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) args i =
      ok (args.val.drop i.val).head? := by
  rw [List.head?_drop]
  simp [core.slice.Slice.get]

theorem start (args : Slice Str) (d : Driver) :
    scan.Options.new args d = ok ⟨args, 0#usize, d⟩ := rfl

theorem exhausted (s : scan.Options) (h : s.args.val.drop s.at.val = []) :
    advance s = ok (none, s) := by
  simp [advance, scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next,
    peek, h]

theorem stop (s : scan.Options) (rest : List Str)
    (h : s.args.val.drop s.at.val = toStr "--" :: rest) :
    advance s = ok (none, { s with «at» := Slice.len s.args }) := by
  simp [advance, scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next,
    peek, h]

/-- Every call returning a group consumes one head and exactly the
supplied prefix of its values. This also proves strict progress, correct
lookahead, handling of a short final group and the exact restart suffix. -/
theorem owned (s : scan.Options) (w : Str) (ws : List Str) (arity : Std.Usize)
    (h : s.args.val.drop s.at.val = w :: ws) (head : w ≠ toStr "--")
    (count : scan.operand_count s.driver w ws.head? = ok arity) :
    ∃ values i,
      advance s = ok (some (w, values), { s with «at» := i }) ∧
      values.val = ws.take arity.val ∧
      i.val = s.at.val + 1 + min arity.val ws.length ∧
      s.args.val.drop i.val = ws.drop arity.val := by
  have len := congrArg List.length h
  simp only [List.length_drop, List.length_cons] at len
  have lt : s.at.val < (Slice.len s.args).val := by simp; omega
  obtain ⟨r, rangeEq, inc, hs, he⟩ := bounds _ _ arity lt
  have rest : s.args.val.drop r.start.val = ws := by
    rw [hs, ← List.drop_drop, h]; rfl
  have size := congrArg List.length rest
  simp only [List.length_drop] at size
  have width : r.end.val = r.start.val + min arity.val ws.length := by
    simpa [size] using he
  obtain ⟨chunk, read, val, _⟩ := returned
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec r s.args
      (by scalar_tac) (by scalar_tac))
  have next : s.args.val[r.start.val]? = ws.head? := by rw [← List.head?_drop, rest]
  refine ⟨chunk, r.end, ?_, ?_, by omega, ?_⟩
  · simp [advance, scan.Options.Insts.CoreIterTraitsIteratorIteratorPairSharedArgStrSharedASliceSharedArgStr.next,
      peek, h, head, inc, next, count, rangeEq, read]
  · rw [val]
    rw [List.slice, rest, width, Nat.add_sub_cancel_left]
    by_cases full : arity.val ≤ ws.length
    · rw [Nat.min_eq_left full]
    · rw [Nat.min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  · rw [width, ← List.drop_drop, rest]
    by_cases full : arity.val ≤ ws.length
    · rw [Nat.min_eq_left full]
    · rw [Nat.min_eq_right (by omega), List.drop_length, List.drop_eq_nil_of_le (by omega)]

/-- Run the extracted iterator until it stops. Exhausting the explicit
call budget would be a failure. One more call than the input length is
always sufficient, even when every option takes zero operands. -/
def collect (s : scan.Options) : Nat → Result (List (Str × List Str))
  | 0 => fail .panic
  | fuel + 1 => do
    let (group, next) ← advance s
    match group with
    | none => ok []
    | some (w, values) =>
      let rest ← collect next fuel
      ok ((w, values.val) :: rest)

def encoded (word : String → Str) (g : CliGroups.Group) :=
  (word g.head, g.values.map word)

/-- Transport the string specification to arbitrary representations that
recognize exactly the same separator and agree about arity on each head
and its lookahead. Count the final, unsuccessful next call as well. -/
theorem partition (word : String → Str) (arity : CliGroups.Arity)
    (sep : ∀ x, word x = toStr "--" ↔ x = "--") (d : Driver)
    (agree : ∀ (x : String) (y : Option String), ∃ n : Std.Usize,
      scan.operand_count d (word x) (y.map word) = ok n ∧ n.val = arity x y)
    (ws : List String) (s : scan.Options) (fuel : Nat) (driverEq : s.driver = d)
    (args : s.args.val.drop s.at.val = ws.map word) (enough : ws.length < fuel) :
    collect s fuel = ok ((CliGroups.split arity ws).options.map (encoded word)) := by
  induction ws using CliGroups.split.induct arity generalizing s fuel with
  | case1 =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [collect, exhausted s args, CliGroups.split]
      simp
  | case2 xs =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.map_cons, (sep "--").mpr rfl] at args
      rw [collect, stop s _ args, CliGroups.stop]
      simp
  | case3 x xs head n ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨width, count, size⟩ := agree x xs.head?
      rw [← driverEq, ← List.head?_map] at count
      rw [List.map_cons] at args
      obtain ⟨vs, i, call, vals, _, rest⟩ :=
        owned s _ _ width args (mt (sep x).mp head) count
      rw [size, ← List.map_drop] at rest
      rw [size, ← List.map_take] at vals
      have room : (xs.drop n).length < fuel := by
        rw [List.length_cons] at enough
        rw [List.length_drop]
        omega
      have more := ih {s with «at» := i} fuel driverEq rest room
      rw [collect, call, CliGroups.split, ite_eq_right head]
      simp [more, encoded, vals]
      rfl

end CliDriver.Extracted
