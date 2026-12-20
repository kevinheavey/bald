import DynMachineRun

/-! Compute eager resolver returns by execution in the load group. Stage
ordinary relocations first. Restore each pending word from the original
mapping, run resolvers with their shared effects, then recheck every
relocation against the runtime model with the derived answer table. -/
namespace Relr.Dynamic.Machine.Eager
open Store Elf Relr.Dynamic.Mixed

structure Job where
  site : Nat
  pc : Nat
  addend : Nat
  deriving DecidableEq, Repr

def plan (cfg : Runtime.Config) (os : List Image) (o : Image)
    (r : Runtime.Record) : Option Job := do
  let site := o.src.bias + r.offset
  if r.kind == 37 then return ⟨site,add o.src.bias r.addend,0⟩
  guard ([1,6,7].contains r.kind && !Runtime.delay cfg o r)
  let ref ← Runtime.atIndex o r.index
  let x ← if ref.sym.bindLocal || ref.sym.visibility != 0 then some ref
    else (Runtime.choose cfg.dynamicWeak (Runtime.entries os) ref.sym).toOption.join
  guard (x.raw.info % 16 = 10)
  return ⟨site,x.sym.addr,if r.kind == 7 then 0 else r.addend⟩

variable {cfg : Runtime.Config} {root : Image} {files : List Image}
  {o : Image} {r : Runtime.Record} {os : List Image} {j : Job}

theorem irelative (kind : r.kind = 37) :
    plan cfg os o r = some ⟨o.src.bias+r.offset,add o.src.bias r.addend,0⟩ := by
  simp [plan,kind]

theorem named {ref x : Runtime.Entry} (kind : r.kind = 1 ∨ r.kind = 6 ∨ r.kind = 7)
    (immediate : Runtime.delay cfg o r = false)
    (index : Runtime.atIndex o r.index = some ref)
    (global : ref.sym.bindLocal = false) (visible : ref.sym.visibility = 0)
    (found : Runtime.choose cfg.dynamicWeak (Runtime.entries os) ref.sym = .ok (some x))
    (ty : x.raw.info % 16 = 10) :
    SelectedWith cfg.dynamicWeak ((Runtime.entries os).map Runtime.Entry.sym) ref.sym x.sym ∧
    plan cfg os o r = some ⟨o.src.bias+r.offset,x.sym.addr,if r.kind == 7 then 0 else r.addend⟩ := by
  refine ⟨(Runtime.chosen found).2,?_⟩
  rcases kind with k|k|k <;> simp [plan,k,immediate,index,global,visible,found,ty,guard,Except.toOption]

def jobs (g : Runtime.Group cfg root files) :=
  g.os.reverse.flatMap fun x =>
    ((Runtime.records x).toOption.getD []).filterMap (plan cfg g.os x)

/-- Each eager job comes from a record, and each such record contributes
a job, including records in transitive dependencies. -/
theorem records (g : Runtime.Group cfg root files) :
    j ∈ jobs g ↔ ∃ o ∈ g.os, ∃ rs, Runtime.records o = .ok rs ∧
      ∃ r ∈ rs, plan cfg g.os o r = some j := by
  constructor
  · intro h
    obtain ⟨x,hx,hj⟩ := List.mem_flatMap.mp h
    rw [List.mem_reverse] at hx
    obtain ⟨rs,_,hr,_⟩ := Runtime.complete g x hx
    rw [hr] at hj
    exact ⟨_,hx,_,hr,List.mem_filterMap.mp hj⟩
  · rintro ⟨x,hx,rs,hr,hj⟩
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_reverse.mpr hx,?_⟩
    rw [hr]
    exact List.mem_filterMap.mpr hj

def pending (g : Runtime.Group cfg root files) : List Write :=
  (jobs g).map fun x => ⟨x.site,read (Runtime.mapped g.os) x.site 8⟩

structure Answer where
  job : Job
  result : Nat
  deriving DecidableEq, Repr

def Answer.store (a : Answer) : Write :=
  ⟨a.job.site,Runtime.word (a.result+a.job.addend)⟩

def answers (xs : List Answer) : Ifunc.Returns := fun site pc =>
  ((xs.find? fun a => a.job.site == site && a.job.pc == pc).map Answer.result).getD 0

def install (d : Domain) (fuel : Nat) : File → List Job → Option (List Answer × File)
  | m, [] => some ([],m)
  | m, x::xs => do
    let (v,t) ← call d fuel x.pc m
    let a := Answer.mk x v
    let (ys,u) ← install d fuel (applyWrite t a.store) xs
    return (a::ys,u)

inductive Runs (d : Domain) (fuel : Nat) :
    File → List Job → List Answer → File → Prop
  | done (m : File) : Runs d fuel m [] [] m
  | step {m x xs es t v ys u}
      (path : Path d (beginAt x.pc m) es t) (length : es.length ≤ fuel)
      (answer : t.regs.get 0 = some v)
      (rest : Runs d fuel (applyWrite t.mem (Answer.mk x v).store) xs ys u) :
      Runs d fuel m (x::xs) (⟨x,v⟩::ys) u

variable {d : Domain} {fuel : Nat} {m u : File} {xs : List Job} {ys : List Answer}

theorem executed (ok : install d fuel m xs = some (ys,u)) :
    Runs d fuel m xs ys u ∧ ys.map Answer.job = xs := by
  induction xs generalizing m ys with
  | nil => cases ok; exact ⟨.done _,rfl⟩
  | cons x xs ih =>
    rw [install] at ok
    cases h : call d fuel x.pc m with
    | none => rw [h] at ok; cases ok
    | some pair =>
      obtain ⟨v,t⟩ := pair
      rw [h] at ok
      cases h' : install d fuel (applyWrite t (Answer.mk x v).store) xs with
      | none => simp [h'] at ok
      | some pair =>
        obtain ⟨zs,w⟩ := pair
        simp [h'] at ok
        obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨_,_,path,len,ret,rfl,_⟩ := call_exact h
        obtain ⟨rest,eq⟩ := ih h'
        exact ⟨.step path len ret rest,by simp [eq]⟩

def agrees (g : Runtime.Group cfg root files) (m : File) :=
  g.batches.flatten.all fun c => read m c.site c.size == read (g.mem []) c.site c.size

def check (g : Runtime.Group cfg root files) (fuel : Nat) : Option (List Answer × File) := do
  let (ys,u) ← install (domain g) fuel (queue (g.mem []) (pending g)) (jobs g)
  let final ← (Runtime.check {cfg with answer := answers ys} root files).toOption
  guard (agrees final u = true)
  return (ys,u)

/-- On success all answers were computed by instruction traces, in
order, and the resulting memory realizes every relocation using those
answers. Side effects outside the cells are retained. -/
theorem checked (g : Runtime.Group cfg root files) (ok : check g fuel = some (ys,u)) :
    Runs (domain g) fuel (queue (g.mem []) (pending g)) (jobs g) ys u ∧ ys.map Answer.job = jobs g ∧
    ∃ final : Runtime.Group {cfg with answer := answers ys} root files,
      Runtime.check {cfg with answer := answers ys} root files = .ok final ∧
      ∀ c ∈ final.batches.flatten, read u c.site c.size =
        Runtime.content (Runtime.relocated (Runtime.mapped final.os) final.batches.flatten) [] c := by
  unfold check at ok
  cases h : install (domain g) fuel (queue (g.mem []) (pending g)) (jobs g) with
  | none => rw [h] at ok; cases ok
  | some pair =>
    obtain ⟨l,t⟩ := pair
    rw [h] at ok
    cases hf : Runtime.check {cfg with answer := answers l} root files with
    | error => simp [hf,Except.toOption] at ok
    | ok final =>
      cases ha : agrees final t
      · simp [hf,ha,guard,Except.toOption] at ok; cases ok
      · simp [hf,ha,guard,Except.toOption] at ok
        obtain ⟨rfl,rfl⟩ := ok
        refine ⟨(executed h).1,(executed h).2,final,hf,?_⟩
        intro c hc
        rw [eq_of_beq (List.all_eq_true.mp ha _ hc)]
        unfold Runtime.Group.mem
        split <;> exact Runtime.effect final.safe _ _ _ hc

end Relr.Dynamic.Machine.Eager
