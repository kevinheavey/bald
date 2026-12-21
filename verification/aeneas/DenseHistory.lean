import DenseInit
import DenseFrame

/-! Execute the Rust methods in sequence. The reference state is a
function on all u64 keys, independent of the array representation. -/
open Aeneas Aeneas.Std Result dense
namespace Ragged.Dense

variable {T : Type}

inductive Op (T : Type) where
  | read (k : Std.U64)
  | put (k : Std.U64) (x : T)
  | erase (k : Std.U64)

abbrev Model (T : Type) := Std.U64 → Option T

def Op.valid (a b : Std.U64) : Op T → Prop
  | .put k _ => a.val ≤ k.val ∧ k.val ≤ b.val
  | _ => True

def Op.key : Op T → Std.U64
  | .read k | .put k _ | .erase k => k

def Op.next (view : Model T) : Op T → Model T
  | .read _ => view
  | .put k x => fun q => if q = k then some x else view q
  | .erase k => fun q => if q = k then none else view q

def Op.run (s : DenseRange T) : Op T → Result (Option T × DenseRange T)
  | .read k => do
    let v ← s.get k
    ok (v,s)
  | .put k x => s.insert k x
  | .erase k => s.remove k

theorem step (host : Std.Usize.max = Std.U64.max) {a b : Std.U64}
    {s : DenseRange T} (span : spanOK a b s) (op : Op T) (valid : op.valid a b) :
    ∃ t, op.run s = ok (peek s op.key,t) ∧ spanOK a b t ∧ peek t = op.next (peek s) := by
  cases op with
  | read k => exact ⟨s,by simp [Op.run,Op.key,get host],span,rfl⟩
  | put k x =>
    have inside := (span k).mpr valid
    refine ⟨_,insert host s k x inside,?_,funext (frame s k (some x) inside)⟩
    simpa only [spanOK,sameDomain] using span
  | erase k =>
    refine ⟨_,remove host s k,?_,funext (erase s k)⟩
    simpa only [spanOK,sameDomain] using span

def play (s : DenseRange T) : List (Op T) → Result (List (Option T) × DenseRange T)
  | [] => ok ([],s)
  | op :: ops => do
    let (v,t) ← op.run s
    let (vs,last) ← play t ops
    ok (v :: vs,last)

def replies (view : Model T) : List (Op T) → List (Option T)
  | [] => []
  | op :: ops => view op.key :: replies (op.next view) ops

theorem history (host : Std.Usize.max = Std.U64.max) {a b : Std.U64} {s : DenseRange T}
    (span : spanOK a b s) (ops : List (Op T)) (valid : ∀ op ∈ ops, op.valid a b) :
    ∃ t, play s ops = ok (replies (peek s) ops,t) ∧ spanOK a b t ∧
      peek t = ops.foldl Op.next (peek s) := by
  induction ops generalizing s with
  | nil => exact ⟨s,rfl,span,rfl⟩
  | cons op ops ih =>
    obtain ⟨u,one,dom,keys⟩ := step host span op (valid op (by simp))
    obtain ⟨t,rest,domain,view⟩ := ih dom (by
      intro x mem
      exact valid x (List.mem_cons_of_mem _ mem))
    rw [keys] at rest view
    exact ⟨t,by simp [play,one,rest,replies],domain,view⟩

theorem isolation (host : Std.Usize.max = Std.U64.max) (a b : Std.U64) (budget : Std.Usize)
    (okSize : fits a b budget) (ops : List (Op T)) (valid : ∀ op ∈ ops, op.valid a b) :
    ∃ s t, DenseRange.with_bounds T a b budget = ok (some s) ∧
      play s ops = ok (replies (fun _ => none) ops,t) ∧ spanOK a b t ∧
      ∀ q, t.get q = ok (ops.foldl Op.next (fun _ => none) q) := by
  rcases bounds host T a b budget with ⟨_,s,start,fresh⟩ | ⟨h,_⟩
  · obtain ⟨span,keys⟩ := fresh.empty okSize.1
    obtain ⟨t,run,dom,last⟩ := history host span ops valid
    rw [funext keys] at run last
    exact ⟨s,t,start,run,dom,fun q => by rw [get host,last]⟩
  · exact (h okSize).elim

#print axioms step
#print axioms history
#print axioms isolation
end Ragged.Dense
