import LinkReferenceDynamicRustPersonality
import LinkReferenceDynamicRuntimeTableProofs

namespace LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality
open Relr.Elf (bytes)
open Relr.Dynamic.Runtime (Call)
open Exceptions (Table Walk)

def Meaning (b : ByteArray) (last pad : Nat) (act : Action) : List Nat → Prop
  | [0] => act = .cleanup pad
  | [1] => act = .handler pad
  | [127] => last < b.size ∧ bytes b last = 0 ∧ act = .filter pad
  | _::_::_ => act = .handler pad
  | _ => False

variable {a : Source} {t : Table} {c : Exceptions.CallSite} {off : Nat}

/-- An accepted Rust root either gives a single supported filter
or reaches at least two records via the signed displacement. The
negative filter requires the terminated empty specification. -/
theorem classified (valid : a.Valid t) (rust : a.language.rustStd = true)
    (hit : select t off = some c) (active : c.action ≠ 0) :
    let b := array a.data
    ∃ h fs, t.chain = some h ∧
      Walk b t.start t.last h (t.start+c.action-1) fs ∧
      Meaning b t.last c.pad (inspect b t off) fs := by
  obtain ⟨pos,root⟩ := (selected valid hit).2.2.2.2 active
  obtain ⟨h,fs,read,_,path,good⟩ := actionChain valid root
  refine ⟨h,fs,read,path,?_⟩
  simp only [inspect,hit,atSite,Nat.ne_of_gt pos,active,↓reduceIte]
  cases path with
  | stop _ _ _ done =>
    have kind := good _ List.mem_cons_self
    simp only [Filter,rust,↓reduceIte] at kind
    rcases kind with zero | ⟨one,_⟩ | ⟨neg,limit,term⟩
    · simp [record,done,zero,Meaning]
    · simp [record,done,one,Meaning]
    · simp [record,done,neg,Meaning,limit,term]
  | step _ _ negative _ _ _ more =>
    have next := Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 0 < 64) negative)
    cases more <;> simp [record,next,Meaning]

private theorem installSite {phase : Phase} {pad : Nat} {b : ByteArray}
    (hit : respond phase (atSite b t c) = .install pad) :
    pad = c.pad ∧ c.pad ≠ 0 := by
  unfold atSite at hit
  split at hit
  · cases phase <;> cases hit
  · rename_i live
    refine ⟨?_,live⟩
    split at hit
    · cases phase <;> cases hit <;> rfl
    · unfold record at hit
      split at hit
      · cases phase <;> cases hit <;> rfl
      split at hit
      · cases phase <;> cases hit <;> rfl
      split at hit <;> cases phase <;> cases hit <;> rfl

theorem evaluated (valid : a.Valid t) (rust : a.language.rustStd = true)
    (inside : off < a.body.row.span.size) (phase : Phase) :
    run a a.data off phase = some (respond phase (inspect (array a.data) t off)) := by
  simp [run,rust,inside,guard,show (a.decode a.data).toOption = some t from valid.1]

theorem landing (valid : a.Valid t) {phase : Phase} {pad : Nat}
    (ok : run a a.data off phase = some (.install pad)) :
    0 < pad ∧ pad < a.body.row.span.size ∧
      ∃ site, select t off = some site ∧ site.pad = pad := by
  unfold run at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  rw [show (a.decode a.data).toOption = some t from valid.1] at ok
  change some (respond phase (inspect (array a.data) t off)) = some (.install pad) at ok
  replace ok := Option.some.inj ok
  unfold inspect at ok
  cases hit : select t off with
  | none =>
    rw [hit] at ok
    cases phase <;> cases ok
  | some site =>
    rw [hit] at ok
    obtain ⟨rfl,nonzero⟩ := installSite ok
    exact ⟨Nat.pos_of_ne_zero nonzero,(selected valid hit).2.2.2.1,site,rfl,rfl⟩

theorem loaded {x : Subject} {b : ByteArray} {m : Correspondence}
    (p : Agreement x b) (live : m ∈ p.ranges.hits) (input : sourceFor x m = some a)
    (l : Schedule p.left) (r : Schedule p.right) (lc rc : List Call) (phase : Phase) :
    run a (a.loaded m.first.frame.lsda (l.mem lc)) off phase =
    run a (a.loaded m.second.frame.lsda (r.mem rc)) off phase := by
  have same := p.same m live
  simp only [Same,input] at same
  obtain ⟨⟨t,_,valid⟩,left,right,_⟩ := same
  rw [attachedData left valid l lc,attachedData right valid r rc]

end LinkReference.Dynamic.RuntimeCompare.Unwind.RustPersonality
