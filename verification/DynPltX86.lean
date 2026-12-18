import DynEmit
import DynPltX86Mir
namespace Relr.Dynamic.PltX86

def slot (v : Bases) (i : Nat) := v.got + 24 + 8*i
def entryPC (v : Bases) (i : Nat) (ibt : Bool) :=
  (if ibt then v.bound else v.plt + 16) + 16*i
def landing (v : Bases) (i : Nat) (ibt : Bool) :=
  v.plt + 16 + 16*i + (if ibt then 0 else 6)
def mark (v : Bases) (i : Nat) (ibt : Bool) :=
  entryPC v i ibt + (if ibt then 4 else 0)

theorem row (v : Bases) (i sym : Nat) (ibt marked : Bool) :
    Mir.fields v i sym marked ibt =
      [slot v i, sym * 2^32 + 7, if marked then mark v i ibt else 0] ∧
    Mir.cold v i ibt = landing v i ibt := by
  have pack : (sym <<< 32 ||| 7) = sym * 2^32 + 7 := by
    rw [Nat.shiftLeft_eq,Nat.mul_comm sym,← Nat.mul_add_lt_is_or (by decide : 7 < 2^32)]
  cases ibt <;> cases marked <;>
    simp [Mir.fields,Emit.Mir.fields,Mir.cold,pack,slot,mark,landing,entryPC] <;> omega

theorem locations (f : Bases) (i : Nat) (ibt : Bool) :
    Mir.locations f i ibt =
      [f.plt, entryPC f i ibt] ++ (if ibt then [landing f i ibt] else []) ++
        [slot f i, f.rel+24*i] := by
  cases ibt <;> simp [Mir.locations,slot,landing,entryPC] <;> omega

/-- Endpoints tested by check_x86_64_reach. -/
def reachable (pc size got bytes : Nat) :=
  pc+size ≤ got+2^31 ∧ got+bytes < pc+2^31

def fits (target next : Nat) :=
  next ≤ target + 2^31 ∧ target < next + 2^31

structure Layout (v : Bases) (n : Nat) (ibt : Bool) : Prop where
  header : reachable v.plt (16+16*n) v.got (24+8*n)
  bound : ibt → reachable v.bound (16*n) v.got (24+8*n)
  apart : v.plt+16+16*n ≤ v.got ∨ v.got+24+8*n ≤ v.plt
  limit : v.plt + 16 + 16*n < 2^64

variable {v : Bases} {n i : Nat} {ibt : Bool}

private theorem within {p s g b x y : Nat} (ok : reachable p s g b)
    (hx : g ≤ x ∧ x ≤ g+b) (hy : p ≤ y ∧ y ≤ p+s) : fits x y := by
  unfold reachable at ok
  unfold fits
  omega

private theorem small (h : Layout v n ibt) : 16+16*n ≤ 2^31 := by
  obtain ⟨⟨_,_⟩,_,_,_⟩ := h
  omega

theorem reach (h : Layout v n ibt) (hi : i < n) :
    fits (v.got+8) (v.plt+6) ∧ fits (v.got+16) (v.plt+12) ∧
    fits (slot v i) (mark v i ibt+6) ∧
    fits v.plt (landing v i ibt + (if ibt then 14 else 10)) ∧ i < 2^31 := by
  have size := small h
  refine ⟨within h.header (by omega) (by omega),within h.header (by omega) (by omega),
    ?_,?_,by omega⟩
  · cases ibt
    · exact within h.header (by unfold slot; omega) (by simp [mark,entryPC]; omega)
    · exact within (h.bound rfl) (by unfold slot; omega) (by simp [mark,entryPC]; omega)
  · cases ibt <;> simp [landing,fits] <;> omega

def rip (pc x : Nat) := if x < 2^31 then pc+x else pc+x-2^32

theorem displacement {target next : Nat} (h : fits target next) (bias : Nat) :
    rip (bias+next) (disp target next) = bias+target := by
  unfold fits at h
  unfold rip disp
  split <;> omega

private theorem bytes_eq (w x : Nat) (h : x < 256^w) : value (octets w x) = x := by
  have s := readSerialized w false [x] (by simpa using h)
  have len : (octets w x).length = w := Store.word_size w x false
  simpa [serialize,order,readWords,List.take_of_length_le (Nat.le_of_eq len)] using s

private def imm (xs : List Nat) := value (xs.take 4)
private def more (xs : List Nat) := xs.drop 4

@[simp] private theorem imm4 (x : Nat) (xs : List Nat) (h : x < 2^32) :
    imm (octets 4 x ++ xs) = x := by
  rw [imm,List.take_left' (show (octets 4 x).length = 4 by rfl)]
  exact bytes_eq 4 x h

@[simp] private theorem more4 (x : Nat) (xs : List Nat) :
    more (octets 4 x ++ xs) = xs := List.drop_left' (by rfl)

@[simp] private theorem fit_disp (x y : Nat) : disp x y < 2^32 :=
  Nat.mod_lt _ (by decide)

@[simp] private theorem immDisp (x y : Nat) (xs : List Nat) :
    imm (octets 4 (disp x y) ++ xs) = disp x y := imm4 _ _ (fit_disp ..)

@[simp] private theorem immLast (x y : Nat) :
    imm (octets 4 (disp x y)) = disp x y := by
  simpa only [List.append_nil] using immDisp x y []

def indirect (pc : Nat) : List Nat → Option (Nat × List Nat)
  | 255::37::xs => some (rip (pc+6) (imm xs),more xs)
  | _ => none

def header (pc : Nat) : List Nat → Option (Nat × Nat)
  | 255::53::xs => do
    let (resolver,_) ← indirect (pc+6) (more xs)
    return (rip (pc+6) (imm xs),resolver)
  | _ => none

def callable (pc : Nat) : List Nat → Option (Nat × List Nat)
  | 243::15::30::250::xs => indirect (pc+4) xs
  | xs => indirect pc xs

def pushed (pc : Nat) : List Nat → Option (Nat × Nat)
  | 104::xs =>
    match more xs with
    | 233::ys => some (imm xs,rip (pc+10) (imm ys))
    | _ => none
  | _ => none

def lazyPath (pc : Nat) : List Nat → Option (Nat × Nat)
  | 243::15::30::250::xs => pushed (pc+4) xs
  | xs => pushed pc xs

theorem plt0 (h : Layout v n ibt) (bias : Nat) :
    header (bias+v.plt) (Mir.header v ibt) = some (bias+v.got+8,bias+v.got+16) := by
  obtain ⟨⟨_,_⟩,_,_,_⟩ := h
  have a : fits (v.got+8) (v.plt+6) := by unfold fits; omega
  have b : fits (v.got+16) (v.plt+12) := by unfold fits; omega
  cases ibt <;> simp [Mir.header,header,indirect,List.append_assoc,
    Nat.add_assoc,displacement a bias,displacement b bias]

def continuation (v : Bases) (i : Nat) (ibt : Bool) :=
  if ibt then [102,15,31,68,0,0] else
    [104] ++ octets 4 i ++ [233] ++ octets 4 (disp v.plt (v.plt+16+16*i+16))

theorem jump (h : Layout v n ibt) (hi : i < n) (bias : Nat) :
    callable (bias+entryPC v i ibt) (Mir.entry v i ibt) =
      some (bias+slot v i,continuation v i ibt) ∧
    indirect (bias+mark v i ibt) ((Mir.entry v i ibt).drop (if ibt then 4 else 0)) =
      some (bias+slot v i,continuation v i ibt) := by
  have hd := displacement (reach h hi).2.2.1 bias
  cases ibt <;>
    simp [slot,mark,entryPC,Nat.add_assoc,Nat.add_mul,Nat.mul_comm i] at hd <;>
    simp [callable,indirect,Mir.entry,continuation,slot,mark,entryPC,
      List.append_assoc,Nat.add_assoc,Nat.add_mul,Nat.mul_comm i,hd]

theorem push (h : Layout v n ibt) (hi : i < n) (bias : Nat) :
    lazyPath (bias+landing v i ibt)
      (if ibt then Mir.tailCode v i else continuation v i ibt) = some (i,bias+v.plt) := by
  have hd := displacement (reach h hi).2.2.2.1 bias
  have limit : i < 2^32 := Nat.lt_trans (reach h hi).2.2.2.2 (by decide)
  cases ibt <;> simp [landing,Nat.add_assoc] at hd <;>
    simp [lazyPath,pushed,Mir.tailCode,continuation,landing,List.append_assoc,Nat.add_assoc,
      Nat.mul_comm i,limit,hd]

end Relr.Dynamic.PltX86
