import PeLinkRuntimeUnwind
import PeLinkRuntimeArm

/-! The exception directory, where Windows finds the unwind record of the
function that holds an address. -/
namespace PeLink
open CoreLink

/-- The records that describe a function. -/
inductive Frame where
  | x64 (records : List X64.Record)
  | arm64 (record : Arm64.Record)
  | packed (record : Arm64.Packed)
  deriving Repr, Inhabited

private def armRow (m : Memory) (a : Nat) : Result Unwind := do
  let start ← m.number a 4
  let data ← m.number (a+4) 4
  match data%4 with
  | 0 => return ⟨start,start+(← Arm64.length m data),data,false⟩
  | 3 => throw s!"unsupported unwind row for the function at {start}"
  | _ => return ⟨start,start+(Arm64.packed data).length,data,true⟩

/-- The functions that the exception directory lists. -/
def Memory.functions (m : Memory) : Result (Array Unwind) :=
  match m.directory 3 with
  | none => .ok #[]
  | some (a,n) => do
    let (size,row) ← match m.machine with
      | .i386 => throw "i386 has no exception directory"
      | .x64 => pure (12,X64.row m)
      | .arm64 => pure (8,armRow m)
    require (n%size == 0 && m.mapped a n) "invalid extent of the exception directory"
    return (← (List.range (n/size)).mapM fun i => row (a+size*i)).toArray

/-- The record or records that a row leads to. -/
def Memory.frame (m : Memory) (f : Unwind) : Result Frame :=
  match m.machine with
  | .i386 => .error "i386 has no unwind records"
  | .x64 => return .x64 (← X64.chain m 32 f)
  | .arm64 => if f.packed then .ok (.packed (Arm64.packed f.data)) else return .arm64 (← Arm64.record m f.data)

/-- What the unwinder relies on in the records of one function. -/
def Described (m : Memory) (rows : Array Unwind) (f : Unwind) : Frame → Prop
  | .x64 records => X64.Chain m f records ∧ records.length ≤ 32 ∧ ∀ r ∈ records.head?, r.Sound m rows f
  | .arm64 record => Arm64.record m f.data = .ok record ∧ record.Sound m f.data ∧ f.start+record.length = f.stop
  | .packed record => record = Arm64.packed f.data ∧ record.Sound ∧ f.start+record.length = f.stop

/-- What the exception directory means. -/
structure Frames (m : Memory) (rows : Array Unwind) : Prop where
  read : m.functions = .ok rows
  /-- Rows are sorted, and functions do not overlap. -/
  order : adjacent Unwind.before rows = true
  code : ∀ f ∈ rows, f.start < f.stop ∧ m.runs f.start (f.stop-f.start) = true ∧
    (m.machine = .arm64 → f.start % 4 = 0)
  described : ∀ f ∈ rows, ∃ frame, m.frame f = .ok frame ∧ Described m rows f frame

def Memory.checkFunction (m : Memory) (rows : Array Unwind) (f : Unwind) : Result Unit := do
  audit [
    (f.start < f.stop,s!"empty function at {f.start}"),
    (m.runs f.start (f.stop-f.start),s!"function at {f.start} is not code"),
    (m.machine != .arm64 || f.start % 4 == 0,s!"misaligned function at {f.start}")]
  match ← m.frame f with
  | .x64 [] => throw "missing unwind record"
  | .x64 (r::_) => r.check m rows f
  | .arm64 r => do
    r.check m f.data
    require (f.start+r.length == f.stop) "unwind record does not span its function"
  | .packed r => do
    r.check
    require (f.start+r.length == f.stop) "unwind record does not span its function"

def Memory.checkFrames (m : Memory) : Result (Array Unwind) := do
  let rows ← m.functions
  require (adjacent Unwind.before rows) "functions of the exception directory overlap or are out of order"
  each rows.toList (m.checkFunction rows)
  return rows

theorem Memory.checkFunction_sound {m : Memory} {rows : Array Unwind} {f : Unwind}
    (h : m.checkFunction rows f = .ok ()) :
    (f.start < f.stop ∧ m.runs f.start (f.stop-f.start) = true ∧ (m.machine = .arm64 → f.start % 4 = 0)) ∧
      ∃ frame, m.frame f = .ok frame ∧ Described m rows f frame := by
  obtain ⟨_,shape,h⟩ := bind_ok.mp h
  have shape := audit_ok shape
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,decide_eq_true_eq,Bool.or_eq_true,
    bne_iff_ne,beq_iff_eq] at shape
  obtain ⟨frame,hf,h⟩ := bind_ok.mp h
  refine ⟨⟨shape.1,shape.2.1,fun e => shape.2.2.resolve_left (· e)⟩,frame,hf,?_⟩
  simp only [Memory.frame] at hf
  split at hf
  · cases hf
  · obtain ⟨rs,hr,e⟩ := bind_ok.mp hf
    cases e
    obtain ⟨c,len⟩ := X64.chain_sound hr
    refine ⟨c,len,?_⟩
    cases rs with
    | nil => cases h
    | cons r rs => intro s e; cases e; exact X64.Record.check_sound h
  · split at hf
    · cases hf
      obtain ⟨_,sound,h⟩ := bind_ok.mp h
      exact ⟨rfl,Arm64.Packed.check_sound sound,by simpa [require_ok] using h⟩
    · obtain ⟨r,hr,e⟩ := bind_ok.mp hf
      cases e
      obtain ⟨_,sound,h⟩ := bind_ok.mp h
      exact ⟨hr,Arm64.Record.check_sound sound,by simpa [require_ok] using h⟩

theorem Memory.checkFrames_sound {m : Memory} {rows : Array Unwind} (h : m.checkFrames = .ok rows) :
    Frames m rows := by
  obtain ⟨found,read,h⟩ := bind_ok.mp h
  obtain ⟨_,order,h⟩ := bind_ok.mp h
  obtain ⟨_,all,h⟩ := bind_ok.mp h
  cases h
  have all := each_ok all
  exact ⟨read,require_ok.mp order,fun f mem => (checkFunction_sound (all f (by simpa using mem))).1,
    fun f mem => (checkFunction_sound (all f (by simpa using mem))).2⟩

/-- Every record that the unwinder follows is sound for the function
that it belongs to. -/
theorem Frames.chained {m : Memory} {rows : Array Unwind} (h : Frames m rows) (x : m.machine = .x64) {f : Unwind}
    {rs : List X64.Record} (mem : f ∈ rows) (c : X64.Chain m f rs) :
    ∀ r ∈ rs, ∃ g ∈ rows, X64.record m g.data = .ok r ∧ r.Sound m rows g := by
  have one : ∀ g ∈ rows, ∀ r, X64.record m g.data = .ok r → r.Sound m rows g := by
    intro g mem r hr
    obtain ⟨frame,hf,d⟩ := h.described g mem
    simp only [Memory.frame,x] at hf
    obtain ⟨rs,_,e⟩ := bind_ok.mp hf
    cases e
    obtain ⟨c,_,sound⟩ := d
    cases c with
    | last hr' _ => rw [hr] at hr'; cases hr'; exact sound _ rfl
    | more hr' _ _ => rw [hr] at hr'; cases hr'; exact sound _ rfl
  induction c with
  | last hr _ => intro r e; simp only [List.mem_singleton] at e; subst e; exact ⟨_,mem,hr,one _ mem _ hr⟩
  | more hr tail _ ih =>
    intro r e
    rcases List.mem_cons.mp e with rfl | e
    · exact ⟨_,mem,hr,one _ mem _ hr⟩
    · exact ih ((one _ mem _ hr).chain _ tail) r e

end PeLink
