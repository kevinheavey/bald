import LinkResolveContract
import LinkAudit
import LinkLayoutClosure

/-!
A single jump that the fixture's function "target" left where it was.
The direct reconstruction is a logical reference image. To check the
physical file, redirect each call to that entry, retain every other
field, pointers to the function among them, and include the five jump
bytes in the separation check.
-/
namespace LinkObjects
open LinkPlan LinkLayout LinkResolve Relr.Elf Relr.Store Relr.Mapping

namespace Forward

def name := key ("target".toList.map Char.toNat)

def executable (b : ByteArray) (addr size : Nat) : Option Nat := do
  let start := number b 32 8
  let ps := (List.range (number b 56 2)).map (fun i => header b 8 (start + i*56))
  let off ← mapRange ps b.size addr size
  let idx ← ps.findIdx? (hit addr)
  guard (number b (start + idx*56 + 4) 4 == 5)
  return off

structure Thunk where
  winner : Defn
  addr : Nat
  off : Nat

def usesOf (j : Job) := sites j.source (oracle j.source.input)
def directField (j : Job) (l : Layout) := place l (oracle j.source.input)

/-- Where the file's first call of the function goes. -/
def callee (j : Job) (l : Layout) (b : ByteArray) : Option Nat := do
  let call ← (usesOf j).find? (fun a =>
    a.key == some name && a.kind == .plt32 && a.addend == -4)
  return (destination ⟨b.size, [], bytes b⟩ (directField j l call)).toNat

def inferThunk (j : Job) (l : Layout) (b : ByteArray) : Option Thunk := do
  let win ← oracle j.source.input name
  let addr ← callee j l b
  return ⟨win, addr, ← executable b addr 5⟩

def field (j : Job) (l : Layout) (w : Thunk) (a : Site) : Field :=
  let f := directField j l a
  if a.key = some name ∧ a.kind = .plt32 then { f with target := w.addr } else f

def physical (j : Job) (l : Layout) (b : ByteArray) (w : Thunk) : Image :=
  ⟨b.size, ⟨.literal, w.off, w.addr, 0, 0xe9⟩ ::
    ⟨.pc32, w.off+1, w.addr+1, target l w.winner, -4⟩ ::
    (usesOf j).map (field j l w), bytes b⟩

def supported (b : ByteArray) (f : Field) : Prop :=
  (f.kind = .plt32 ∧ f.addend = -4 ∧ 0 < f.file ∧ 0 < f.place ∧
    executable b (f.place-1) 5 = some (f.file-1) ∧ bytes b (f.file-1) = 0xe8) ∨
  ((f.kind = .pc32 ∨ f.kind = .abs64) ∧ f.addend = 0)

instance (b : ByteArray) (f : Field) : Decidable (supported b f) := by
  unfold supported
  infer_instance

def Checked (j : Job) (l : Layout) (b : ByteArray) (w : Thunk) : Prop :=
  Valid (physical j l b w) ∧
  oracle j.source.input name = some w.winner ∧
  executable b w.addr 5 = some w.off ∧
  (∀ a ∈ usesOf j, a.key = some name → supported b (directField j l a)) ∧
  w.addr ≠ target l w.winner ∧
  (physical j l b w).fields.Pairwise (fun f g =>
    f.place + f.width ≤ g.place ∨ g.place + g.width ≤ f.place) ∧
  executable b (target l w.winner) 1 =
    some ((atId l w.winner.sectionId).file + w.winner.value) ∧
  (∃ p ∈ j.parts, p.block.id = w.winner.sectionId ∧ w.winner.value < p.size ∧
    p.flags &&& 4 = 4)

instance (j : Job) (l : Layout) (b : ByteArray) (w : Thunk) : Decidable (Checked j l b w) := by
  unfold Checked
  infer_instance

end Forward
open Forward

def forward (j : Job) (b : ByteArray) : ResultOf Output := do
  let l ← placements j b
  let some o := rebuild j.source l b.size | throw "invalid direct placement"
  let some w := inferThunk j l b | throw "missing executable forwarding entry"
  if valid j.source.input && decide (Checked j l b w) then return o
  else throw "invalid forwarding image"

theorem forward_sound {j : Job} {b : ByteArray} {o : Output} (h : forward j b = .ok o) :
    placements j b = .ok o.layout ∧ rebuild j.source o.layout b.size = some o ∧
    Correct j.source o ∧ ∃ w, Checked j o.layout b w := by
  unfold forward at h
  cases pl : placements j b with
  | error e => simp [pl, Bind.bind, Except.bind] at h
  | ok l =>
    simp only [pl, Bind.bind, Except.bind] at h
    cases r : rebuild j.source l b.size with
    | none => simp [r] at h
    | some out =>
      cases i : inferThunk j l b with
      | none => simp [r, i] at h
      | some w =>
        simp only [r, i, pure, Except.pure] at h
        split at h
        · rename_i good
          have ok := (Bool.and_eq_true _ _).mp good
          injection h with eq
          subst out
          have same : o.layout = l := by
            cases c : covered j.source l <;> simp [rebuild, c, guard, failure] at r
            cases x : LinkLayout.fresh b.size (plan j.source l (oracle j.source.input)) <;>
              simp [x] at r
            rw [← r]
          rw [same]
          exact ⟨rfl, r, rebuild_correct ((valid_exact _).mp ok.1) r, w, of_decide_eq_true ok.2⟩
        · contradiction

namespace Forward

variable {j : Job} {l : Layout} {b : ByteArray} {w : Thunk} {a : Site}

/-- A call, pointer or relative word recovers an address without
looking at the field's expected target. -/
def publicAddress (b : ByteArray) (f : Field) : Option Nat :=
  match f.kind with
  | .plt32 =>
    if bytes b (f.file-1) = 0xe8 then
      some (destination ⟨b.size, [], bytes b⟩ f).toNat
    else none
  | .abs64 => some (Relr.value (read (bytes b) f.file 8))
  | .pc32 => some (loaded ⟨b.size, [], bytes b⟩ f).toNat
  | _ => none

def followEntry (b : ByteArray) (addr : Nat) : Option Int := do
  let off ← executable b addr 5
  guard (bytes b off == 0xe9)
  return ((addr : Int) + 5 + Form.signed.extend
    (Relr.value (read (bytes b) (off+1) 4))) % modulus

theorem member (l : Layout) (b : ByteArray) (w : Thunk) (mem : a ∈ usesOf j) :
    field j l w a ∈ (physical j l b w).fields := by
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem mem))

private theorem read_public (f : Field) (s : supported b f)
    (v : Valid (physical j l b w))
    (m : { f with target := w.addr } ∈ (physical j l b w).fields) :
    publicAddress b f = some w.addr := by
  rcases s with ⟨k, add, _, _, _, op⟩ | ⟨k|k, add⟩
  · have d : destination ⟨b.size, [], bytes b⟩ f = w.addr :=
      call_ok v m (.inr k) add
    simp [publicAddress, k, op, d]
  · have d : loaded ⟨b.size, [], bytes b⟩ f = ((w.addr : Int) + f.addend) % modulus := by
      simpa only [LinkLayout.loaded,physical,k,Kind.form,Field.width,Form.decode_signed,Field.base] using loaded_ok v m
    have cap : w.addr < 2^64 :=
      (of_decide_eq_true ((Bool.and_eq_true _ _).mp (v.1.1 _ m)).1).2.2.1
    rw [add, Int.add_zero, Int.emod_eq_of_lt (by omega) (by unfold modulus; omega)] at d
    simp [publicAddress, k, d]
  · have d : Relr.value (read (bytes b) f.file 8) = w.addr :=
      pointer_ok (image := physical j l b w) (f := { f with target := w.addr }) v m k add
    simp [publicAddress, k, d]

theorem Checked.public (h : Checked j l b w) (mem : a ∈ usesOf j)
    (useTarget : a.key = some name) (call : a.kind = .plt32) :
    publicAddress b (directField j l a) = some w.addr := by
  have m := member l b w mem
  simp only [field, useTarget, call, and_self, ite_true] at m
  have v := h.1
  have s := h.2.2.2.1 a mem useTarget
  exact read_public _ s v m

theorem Checked.follow (h : Checked j l b w) :
    followEntry b w.addr = some (target l w.winner : Int) := by
  have v := h.1
  have op : (bytes b w.off : Int) = 0xe9 :=
    literal_ok v (List.mem_cons_self) rfl
  have d := call_ok v (List.mem_cons_of_mem _ (List.mem_cons_self)) (.inl rfl) rfl
  simp only [destination, physical, Int.natCast_add, Int.natCast_one] at d
  have opcode : bytes b w.off = 0xe9 := by omega
  simp [followEntry, h.2.2.1, opcode, guard]
  rw [← show (w.addr : Int) + 1 + 4 = (w.addr : Int) + 5 by omega]
  exact d

/-- All active calls of target agree on one entry. Following
that entry in the executable reaches the independently chosen body. -/
theorem Checked.targets (h : Checked j l b w) {os : List Object}
    (t : j.source.input.extraction os)
    (mem : a ∈ usesOf j) (useTarget : a.key = some name) (call : a.kind = .plt32) :
    Chosen (ordered os name) w.winner ∧
    (publicAddress b (directField j l a)).bind (followEntry b) =
      some (target l w.winner : Int) := by
  have win := h.2.1
  rw [← lookup_oracle] at win
  rw [h.public mem useTarget call]
  exact ⟨(lookup_ordered t _ _).mp win, h.follow⟩

/-- The physical bytes of every other field, including all literal
bytes and every pointer to target, agree with a direct fresh construction
at this placement. -/
theorem Checked.unchanged {o : Output} (ok : Correct j.source o)
    (h : Checked j o.layout b w) (mem : a ∈ usesOf j) (other : ¬(a.key = some name ∧ a.kind = .plt32)) :
    let f := directField j o.layout a
    read (bytes b) f.file f.width = read o.image.bytes f.file f.width := by
  have m := member o.layout b w mem
  simp only [field, ite_eq_right other] at m
  exact (h.1.2 _ m).trans (ok.valid.2 _ (ok.field mem)).symm

/-- The normalized observations come from physical bytes in input order,
including redirected calls but excluding the linker-added jump. -/
theorem Checked.observations_eq {o : Output} (ok : Correct j.source o)
    (h : Checked j l b w) :
    (usesOf j).map (fun a => observe (physical j l b w) (field j l w a)) = observations o := by
  rw [ok.observations_eq]
  apply List.map_congr_left
  intro site mem
  rw [observe_ok h.1 (member l b w mem)]
  unfold field
  split <;> rfl

end Forward
end LinkObjects
