import LinkDemandCertificate

/-! Recover the value seen by a use from the bytes, place and addend.
For SIZE this is the symbol's size. For an address, follow at most one
five-byte jump from the recovered public entry. -/
namespace LinkDemand
open LinkPlan LinkClosure LinkLayout Relr.Store

def recover (i : Image) (f : Field) :=
  ((loaded i f - f.addend) % modulus).toNat

theorem recovered {i : Image} {f : Field} (v : Valid i) (m : f ∈ i.fields) :
    recover i f = f.target := by
  have cap := (of_decide_eq_true ((Bool.and_eq_true _ _).mp (v.1.1 f m)).1).2.2.1
  rw [recover,loaded_ok v m]
  suffices (((f.target : Int) + f.addend) % modulus - f.addend) % modulus = f.target by simp [this]
  unfold modulus
  omega

def follow (b : Snapshot) (i : Image) (entry : Nat) : Option Int := do
  match b.jumps.find? fun q => q.entry == entry with
  | none => return (entry : Int)
  | some q =>
    guard (i.bytes q.file = 0xe9)
    return ((entry : Int) + 5 + Form.signed.extend
      (Relr.value (read i.bytes (q.file+1) 4))) % modulus

variable {a b : Snapshot} {flag : Bool} {i old : Image} {w : Evidence}
    {s : Site} {k body : Nat}

private theorem jump_read (v : CorrectImage b flag i) {q : Jump} (used : q ∈ b.jumps) :
    i.bytes q.file = 0xe9 ∧
    ((q.entry : Int) + 5 + Form.signed.extend
      (Relr.value (read i.bytes (q.file+1) 4))) % modulus = q.body := by
  have present (f) (m : f ∈ q.fields) : f ∈ i.fields := by
    rw [v.fields,Snapshot.fields]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_bind.mpr ⟨q,used,m⟩))
  simp only [Jump.fields,List.forall_mem_cons] at present
  have op := literal_ok v.valid present.1 rfl
  have disp := call_ok v.valid present.2.1 (.inl rfl) rfl
  simp only [destination,Int.natCast_add,Int.natCast_one] at disp
  simp only at op
  exact ⟨by omega,by rw [← show (q.entry : Int) + 1 + 4 = (q.entry : Int) + 5 by omega]; exact disp⟩

theorem observed (v : CorrectImage b flag i) (live : s ∈ liveSites b.source)
    (key : s.key = some k) (win : address b.source b.layout k = some body) :
    recover i (b.reloc s) = b.public body := by
  have field : b.reloc s ∈ i.fields := by
    rw [v.fields,Snapshot.fields]
    exact List.mem_append_left _ (List.mem_map_of_mem _ live)
  rw [recovered v.valid field]
  simp [Snapshot.reloc,key,Snapshot.point,win]

/-- Look up the forwarder by the address recovered at the use and
read its displacement from the patched bytes. -/
theorem reaches (v : CorrectImage b flag i) (routes : Routes b)
    (live : s ∈ liveSites b.source) (key : s.key = some k)
    (win : address b.source b.layout k = some body) :
    follow b i (recover i (b.reloc s)) = some (body : Int) := by
  rw [observed v live key win]
  unfold follow Snapshot.public
  cases jump : b.jump body with
  | none =>
    have no : (b.jumps.find? fun q => q.entry == body) = none := by
      rw [List.find?_eq_none]
      intro q mem
      simpa using (routes.2 q mem).2.2 s live k (by simp [key]) body (by simp [win])
    simp [no]
  | some q =>
    have mem := List.mem_of_find?_eq_some jump
    have same : q.body = body := by simpa using List.find?_some jump
    have back : (b.jumps.find? fun r => r.entry == q.entry) = some q := by
      cases found : b.jumps.find? (fun r => r.entry == q.entry) with
      | none => exact False.elim (List.find?_eq_none.mp found q mem (by simp))
      | some r =>
        rw [(routes.2 q mem).1 r (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found)]
    obtain ⟨op,disp⟩ := jump_read v mem
    simp [back,op,guard,disp,same]

/-- Pointer identity, current destination and current size for all
readers, including readers not adopted on this edit. -/
theorem observations (prior : History a flag old) (ok : execute a b flag w old = some i) :
    (∀ s ∈ liveSites b.source, ∀ k, s.key = some k →
      ∀ body, address b.source b.layout k = some body →
        recover i (b.reloc s) = b.public body ∧
        follow b i (recover i (b.reloc s)) = some (body : Int)) ∧
    (∀ s ∈ b.sizes, recover i (b.field s) = b.symbolSize s.key) := by
  have v := history (commit prior ok)
  have routes : Routes b := by
    unfold execute at ok
    cases e : certify a b flag w with
    | none => simp [e] at ok
    | some step => exact step.routes
  refine ⟨fun _ m _ key _ win => ⟨observed v m key win,reaches v routes m key win⟩,?_⟩
  intro s m
  have field : b.field s ∈ i.fields := by
    rw [v.fields,Snapshot.fields]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem _ m))
  rw [recovered v.valid field]
  rfl

end LinkDemand
