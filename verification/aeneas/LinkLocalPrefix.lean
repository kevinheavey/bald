import LinkLocalVisit

/-! Run the serial Rust assignment on zeroed slices. The visitor
receives the object, its place in the file table, and its layout.
The target vector is used only for checking the returned slots. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals LinkPlan LinkObjects LinkLayout LinkResolve Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Extracted
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.LocalValue
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

structure Input where
  context : LocalLayout
  pos : Std.Usize
  obj : bald_input_types.ObjectFile

def input (j : Job) (l : Layout) (idx : Nat) (b : ByteArray) (f : FileInfo) : Input :=
  ⟨fileLayout j l idx f,0#usize,source b f⟩

def Input.visitor (x : Input) (wide : Bool) : eager.Visitor Unit where
  visit _ i v flag := do
    let (_,value,byte) ← eager.visit wide x.context x.pos x.obj i v flag
    ok ((),value,byte)

def zeros (s : Symbols) := Slots.staged s 0 (fun _ => 0#u8) 0#u8

def Input.assign (x : Input) (wide : Bool) (s : Symbols) :=
  eager.assign (x.visitor wide) s.firstGlobal (Slots.valuesAt s 0) (zeros s) ()

def Input.Agrees (x : Input) (wide : Bool) (s : Symbols) :=
  ∀ i : Std.Usize, i.val < s.firstGlobal.val →
    ∃ info flag, eager.visit wide x.context x.pos x.obj i 0#u64 0#u8 =
      ok (info,(Slots.targetAt s i.val).address,flag) ∧ Slots.DirectFlag flag

def Input.Filled (x : Input) (wide : Bool) (s : Symbols) :=
  ∃ fs, x.assign wide s = ok (Slots.addresses s,fs) ∧
    fs.val.length = s.rows.length ∧
    ∀ i, i < s.firstGlobal.val → ∃ flag, fs.val[i]? = some flag ∧ Slots.DirectFlag flag

variable {r : Request} {j : Job} {l : Layout} {out b : ByteArray} {idx : Nat} {f : FileInfo}
    {s : Symbols} {choose : SelectorFn} {g : Global} {o : Object} {x : Input} {wide : Bool}

theorem agrees (ready : prepare r = .ok j) (image : Implements j l out)
    (read : readInfoAs 8 1 b = .ok f) (size : b.size ≤ Std.Usize.max)
    (decl : Declarations idx b f o)
    (same : SameRows s (collect choose j l g idx b f))
    (null : choose j l g none false = ok (.resolved Binding.nullTarget))
    (shape : Slots.Shape s) (wide : Bool) : (input j l idx b f).Agrees wide s := by
  intro i before
  exact visit_row ready image read size decl same null wide before (before.trans_le shape.boundary)

private def flagAt (x : Input) (wide : Bool) (n : Nat) : Std.U8 :=
  match (eager.visit wide x.context x.pos x.obj (scalar n) 0#u64 0#u8).match with
  | .ok (_,_,byte) => byte
  | _ => 0#u8

private theorem slot (h : x.Agrees wide s) (i : Std.Usize) (before : i.val < s.firstGlobal.val) :
    (x.visitor wide).visit () i 0#u64 0#u8 =
      ok ((),(Slots.targetAt s i.val).address,flagAt x wide i.val) ∧
    Slots.DirectFlag (flagAt x wide i.val) := by
  obtain ⟨info,flag,run,plain⟩ := h i before
  have ix : (scalar i.val : Std.Usize) = i := by
    apply UScalar.eq_of_val_eq
    exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt i.bv.isLt)
  simp [Input.visitor,run,flagAt,ix,plain]

def Input.SameVisits (x y : Input) (wide : Bool) (s : Symbols) :=
  ∀ i : Std.Usize, i.val < s.firstGlobal.val →
    eager.visit wide y.context y.pos y.obj i 0#u64 0#u8 =
      eager.visit wide x.context x.pos x.obj i 0#u64 0#u8

private theorem assignedLike {y : Input} (h : x.Agrees wide s) (shape : Slots.Shape s)
    (same : x.SameVisits y wide s) :
    y.assign wide s = ok (Slots.addresses s,Slots.staged s s.firstGlobal.val (flagAt x wide) 0#u8) := by
  have init : zeros s = Slots.staged s 0 (flagAt x wide) 0#u8 := by simp [zeros,Slots.staged]
  rw [Input.assign,init]
  apply Slots.fill_prefix shape (holds := fun _ _ => True) _ () trivial
  intro state i _ before
  have answer := (slot h i before).1
  simp only [Input.visitor] at answer
  exact ⟨(),trivial,by simp only [Input.visitor,same i before]; exact answer⟩

theorem Input.Agrees.same_assignment {y : Input} (h : x.Agrees wide s) (shape : Slots.Shape s)
    (same : x.SameVisits y wide s) : y.assign wide s = x.assign wide s :=
  (assignedLike h shape same).trans (assignedLike h shape (y := x) (fun _ _ => rfl)).symm

theorem Input.Agrees.fill (h : x.Agrees wide s) (shape : Slots.Shape s) :
    x.Filled wide s := by
  let bytes := flagAt x wide
  refine ⟨Slots.staged s s.firstGlobal.val bytes 0#u8,?_,by simp [Slots.staged],?_⟩
  · exact assignedLike h shape (fun _ _ => rfl)
  · intro i before
    have inside := before.trans_le shape.boundary
    let n : Std.Usize := scalar i
    have eq : n.val = i := (BitVec.toNat_ofNat ..).trans
      (Nat.mod_eq_of_lt (before.trans s.firstGlobal.bv.isLt))
    refine ⟨bytes i,by simp [Slots.staged,inside,before],?_⟩
    rw [← eq]
    exact (slot h n (by rw [eq]; exact before)).2

end LinkReference.LocalValue
