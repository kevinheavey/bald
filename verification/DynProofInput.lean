import IndexedList
import DynThinExtract
import DynMirOutput
import DynComplete

/-! Command-order inputs. Each occurrence receives its own ordinal.
Archives within one group share a rank but have separate sweep starts. -/
namespace Relr.Dynamic.ProofInput
open Elf Select

structure Job where
  opts : Demand.Options
  roots : List ByteArray
  archives : List (List Thin.Input)
  libraries : List ByteArray

abbrev Groups := List (List Thin.ArchiveView)

def readGroup (lld : Bool) (as : List Thin.Input) :=
  as.mapM (fun a => Thin.prepare a lld)

structure Occurrence where
  rank : Nat
  start : Nat
  eager : Bool
  b : ByteArray

def occurrences (j : Job) (gs : Groups) :=
  (j.roots.map (fun b => Occurrence.mk 1 1 true b)) ++ gs.indexed.flatMap fun group =>
    group.2.indexed.flatMap fun a => a.2.objects.map fun o =>
      Occurrence.mk (group.1+2) (a.1+2) j.opts.cmd.whole o.data

def file (p : Nat × Occurrence) : Except String Archive.File := do
  let x ← Link.readFile p.2.eager (p.1,p.2.b)
  return {x with rank := p.2.rank, start := p.2.start, eager := p.2.eager}

def input (j : Job) (gs : Groups) : Except String Link.Input := do
  let os := occurrences j gs
  need (!j.roots.isEmpty && os.length < 2^32) "expected a root and in-range input ordinals"
  let fs ← os.indexed.mapM file
  return ⟨os.map Occurrence.b,fs⟩

def decode (b : ByteArray) := Mixed.image ⟨b,0,none⟩

def libs (images : List Mixed.Image) : List Library :=
  images.indexed.map fun p => library p.2 p.1 false

theorem numbered (images : List Mixed.Image) : MirExec.Indexed (libs images) := by
  unfold MirExec.Indexed libs
  rw [List.map_map,List.length_map,List.indexed_length]
  exact List.indexed_map_fst _

theorem point {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (ok : xs.mapM f = .ok ys) : xs.length = ys.length ∧
    ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨v,h,ok⟩ := Dir.bound ok
    obtain ⟨tail,rest,ok⟩ := Dir.bound ok
    cases ok
    obtain ⟨len,atIndex⟩ := ih rest
    refine ⟨by simp [len],?_⟩
    intro i a ha
    cases i with
    | zero => simp at ha; subst a; exact ⟨v,by simp,h⟩
    | succ i => simpa using atIndex i a (by simpa using ha)

structure Prepared (j : Job) (gs : Groups) : Prop where
  count : j.archives.length = gs.length
  members : ∀ (i : Nat) a, j.archives[i]? = some a → ∃ g, gs[i]? = some g ∧
    a.length = g.length ∧ ∀ (k : Nat) b, a[k]? = some b → ∃ v, g[k]? = some v ∧
      Thin.Prepared b j.opts.cmd.lld v ∧ (v.objects.map (fun o => o.h.pos)).Nodup

theorem armap {j : Job} {gs : Groups}
    (ok : j.archives.mapM (readGroup j.opts.cmd.lld) = .ok gs) : Prepared j gs := by
  obtain ⟨len,outer⟩ := point ok
  refine ⟨len,?_⟩
  intro i a ha
  obtain ⟨g,hg,p⟩ := outer i a ha
  obtain ⟨n,inner⟩ := point p
  refine ⟨g,hg,n,?_⟩
  intro k b hb
  obtain ⟨v,hv,h⟩ := inner k b hb
  exact ⟨v,hv,Thin.prepared h,Thin.unique (Thin.prepared h)⟩

theorem ordinals {j : Job} {gs : Groups} {x : Link.Input}
    (ok : input j gs = .ok x) :
    let os := occurrences j gs
    os.length < 2^32 ∧ x.bodies = os.map Occurrence.b ∧
    x.candidates.length = os.length ∧ ∀ (i : Nat) o, os[i]? = some o →
      ∃ f, x.candidates[i]? = some f ∧ f.id = i+1 ∧
        f.rank = o.rank ∧ f.start = o.start ∧ f.eager = o.eager := by
  unfold input at ok
  dsimp only at ok
  obtain ⟨_,h,ok⟩ := Dir.bound ok
  obtain ⟨fs,hf,ok⟩ := Dir.bound ok
  cases ok
  obtain ⟨len,each⟩ := point hf
  rw [List.indexed_length] at len
  have bounds := Thin.passed h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at bounds
  refine ⟨bounds.2,rfl,len.symm,?_⟩
  intro i o ho
  obtain ⟨f,found,row⟩ := each i (i,o) (by simp [List.indexed,List.getElem?_indexedFrom,ho])
  unfold file Link.readFile at row
  obtain ⟨r,hr,row⟩ := Dir.bound row
  obtain ⟨_,_,hr⟩ := Dir.bound hr
  obtain ⟨_,_,hr⟩ := Dir.bound hr
  obtain ⟨_,_,hr⟩ := Dir.bound hr
  cases hr
  cases row
  exact ⟨_,found,rfl,rfl,rfl,rfl⟩

end Relr.Dynamic.ProofInput
