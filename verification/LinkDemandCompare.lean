import LinkDemandObjects
import LinkDemandRoutes

/-! A cold link can choose another placement and omit the forwarders.
Compare recovered symbols by input definition. Their addresses may
change while preserving the alias relation. -/
namespace LinkDemand.Elf
open LinkLayout LinkPlan LinkClosure LinkResolve LinkObjects

def Separated (x : Decoded) (l : Layout) : Prop :=
  ∀ p ∈ x.job.parts, ∀ q ∈ x.job.parts, p.block.id ≠ q.block.id →
    (atId l p.block.id).address + p.size ≤ (atId l q.block.id).address ∨
    (atId l q.block.id).address + q.size ≤ (atId l p.block.id).address

instance (x l) : Decidable (Separated x l) := by
  unfold Separated
  infer_instance

/-- Only compare pointer identity inside live sections. For example, a
one-past-the-end symbol can coalesce with a neighbor in just one layout. -/
def Interior (x : Decoded) (d : Defn) : Prop :=
  ∃ p ∈ x.job.parts, p.block.id = d.sectionId ∧ d.value < p.size

def Binds (x : Decoded) (s : Site) (d : Defn) : Prop :=
  s ∈ liveSites x.job.source ∧ s.key.bind (oracle x.job.source.input) = some d

variable {x : Decoded} {l m : Layout} {d e : Defn} {b c : Snapshot}
    {i j : Image} {lld : Bool} {len size : Nat} {js : List Jump}

theorem identity (sep : Separated x l) (hd : Interior x d) (he : Interior x e) :
    target l d = target l e ↔ d.sectionId = e.sectionId ∧ d.value = e.value := by
  unfold target
  by_cases eq : d.sectionId = e.sectionId
  · simp [eq]
  obtain ⟨p,hp,dp,lo⟩ := hd
  obtain ⟨q,hq,eqs,hi⟩ := he
  have apart := sep p hp q hq (by rw [dp,eqs]; exact eq)
  rw [dp,eqs] at apart
  omega

private theorem built (made : build x l lld len js = some b) :
    b.source = x.job.source ∧ b.layout = l ∧ b.sizes = x.sizes ∧ b.jumps = js ∧
      b.symbolSize = fun k => (declared x.job k).getD 0 := by
  unfold build at made
  split at made
  · cases made
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · contradiction

private theorem binding (made : build x l lld len js = some b)
    {s} (use : Binds x s d) :
    s ∈ liveSites b.source ∧ ∃ k, s.key = some k ∧
      LinkClosure.address b.source b.layout k = some (target l d) := by
  obtain ⟨src,lay,_⟩ := built made
  rw [src,lay]
  obtain ⟨hit,h⟩ := use
  refine ⟨hit,?_⟩
  cases key : s.key with
  | none => simp [key] at h
  | some k =>
    rw [key] at h
    change oracle x.job.source.input k = some d at h
    exact ⟨k,rfl,by rw [LinkClosure.address,h]; rfl⟩

/-- Read the actual field and cancel the addend. Identify the size with
the label selected by the independent strong/weak resolution relation. -/
theorem size_read {flag} (made : build x l lld len js = some b)
    (valid : CorrectImage b flag i) {s} (live : s ∈ x.sizes) :
    recover i (b.field s) = (declared x.job s.key).getD 0 ∧
    ∃ d sym, Chosen (ordered (select x.job.source.input) s.key) d ∧
      labels x.job d = [sym] ∧ recover i (b.field s) = sym.size := by
  obtain ⟨_,_,ss,_,sizes⟩ := built made
  have mem : s ∈ b.sizes := ss.symm ▸ live
  have field : b.field s ∈ i.fields := by
    rw [valid.fields,Snapshot.fields]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem mem))
  rw [recovered valid.valid field]
  change b.symbolSize s.key = _ ∧ ∃ d sym, _ ∧ _ ∧ b.symbolSize s.key = _
  obtain ⟨d,sym,chosen,lab,expr⟩ := expression made mem
  rw [Snapshot.field,size_expression] at expr
  exact ⟨by rw [sizes],d,sym,chosen,lab,by omega⟩

/-- Classify every ordinary site, including literal data. A use has an
independently chosen winner in a live section, even if its label is
one past the final byte. -/
def Accounted (x : Decoded) (b c : Snapshot) (i j : Image) (s : Site) :=
  (s.key = none ∧ s.kind = .literal ∧
    (i.bytes (b.reloc s).file : Int) = s.addend ∧ (j.bytes (c.reloc s).file : Int) = s.addend) ∨
  ∃ k d, s.key = some k ∧ Binds x s d ∧ Chosen (ordered (select x.job.source.input) k) d ∧
    ∃ p ∈ x.job.parts, p.block.id = d.sectionId ∧ d.value ≤ p.size

private theorem copied {flag s} (made : build x l lld len js = some b)
    (valid : CorrectImage b flag i) (live : s ∈ liveSites x.job.source)
    (lit : s.kind = .literal) : (i.bytes (b.reloc s).file : Int) = s.addend := by
  have field : b.reloc s ∈ i.fields := by
    rw [valid.fields,Snapshot.fields]
    apply List.mem_append_left
    exact List.mem_map_of_mem ((built made).1.symm ▸ live)
  exact literal_ok valid.valid field lit

theorem total {flag flag' coldJumps s} (made : build x l lld len js = some b)
    (other : build x m lld size coldJumps = some c)
    (first : CorrectImage b flag i) (second : CorrectImage c flag' j)
    (live : s ∈ liveSites x.job.source) : Accounted x b c i j s := by
  have checks : destinations x = true ∧ covered x.job.source l = true := by
    unfold build at made
    split at made
    · rename_i ok
      exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp ok).1
    · contradiction
  cases key : s.key with
  | none =>
    have ordinary := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp checks.2).2 s live
    have lit : s.kind = .literal := by simpa [key] using ((Bool.and_eq_true _ _).mp ordinary).2
    exact .inl ⟨key,lit,copied made first live lit,copied other second live lit⟩
  | some k =>
    have direct := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp checks.1 s live)
    have here := List.all_eq_true.mp direct.2 k (by simp [key])
    cases win : oracle x.job.source.input k with
    | none => simp [win] at here
    | some d =>
      have chosen := (select_exact x.job.source.input _).mp rfl
      refine .inr ⟨k,d,key,⟨live,by simp [key,win]⟩,
        (lookup_ordered chosen _ _).mp (by rw [lookup_oracle,win]),?_⟩
      simpa [win] using here

def Equivalent (x : Decoded) (b c : Snapshot) (i j : Image) : Prop :=
  (∀ s ∈ liveSites x.job.source, Accounted x b c i j s) ∧
  (∀ s ∈ x.sizes, ∃ d sym, Chosen (ordered (select x.job.source.input) s.key) d ∧
    labels x.job d = [sym] ∧ recover i (b.field s) = sym.size ∧ recover j (c.field s) = sym.size) ∧
  (∀ s d, Binds x s d →
    follow b i (recover i (b.reloc s)) = some (target b.layout d : Int) ∧
    recover j (c.reloc s) = target c.layout d) ∧
  (∀ s d t e, Binds x s d → Binds x t e → Interior x d → Interior x e →
    (recover i (b.reloc s) = recover i (b.reloc t) ↔
      recover j (c.reloc s) = recover j (c.reloc t)))

/-- The fresh layout may reorder sections and use different file offsets.
No fresh image, agreement on pointer identities or valid patch is assumed. -/
theorem different_layouts {a flag old w}
    (prior : History a flag old) (ok : execute a b flag w old = some i)
    (patchPlan : build x l lld len js = some b) (coldPlan : build x m lld size [] = some c)
    (left : Separated x l) (right : Separated x m) (fits : Allowed c.length c.fields) :
    ∃ j, fresh c.length c.fields = some j ∧ Equivalent x b c i j := by
  let j : Image := ⟨c.length,c.fields,Relr.Store.queue (fun _ => 0) (writes (fun _ => false) c.fields)⟩
  have linked : fresh c.length c.fields = some j := ite_eq_left fits
  have cold := baseline (flag := true) linked (fun _ => rfl)
  have hot := history (commit prior ok)
  have seen := (LinkDemand.observations prior ok).1
  have patchObs (s d) (use : Binds x s d) :
      recover i (b.reloc s) = b.public (target l d) ∧
      follow b i (recover i (b.reloc s)) = some (target l d : Int) := by
    obtain ⟨mem,k,key,addr⟩ := binding patchPlan use
    exact seen s mem k key _ addr
  have freshObs (s d) (use : Binds x s d) : recover j (c.reloc s) = target m d := by
    obtain ⟨mem,k,key,addr⟩ := binding coldPlan use
    rw [observed cold mem key addr]
    simp [Snapshot.public,Snapshot.jump,(built coldPlan).2.2.2.1]
  refine ⟨j,linked,fun _ h => total patchPlan coldPlan hot cold h,?_,?_,?_⟩
  · intro s mem
    obtain ⟨read,d,sym,chosen,lab,same⟩ := size_read patchPlan hot mem
    exact ⟨d,sym,chosen,lab,same,(size_read coldPlan cold mem).1.trans (read.symm.trans same)⟩
  · intro s d use
    rw [(built patchPlan).2.1,(built coldPlan).2.1]
    exact ⟨(patchObs s d use).2,freshObs s d use⟩
  · intro s d t e hs ht hd he
    obtain ⟨pub,run⟩ := patchObs s d hs
    obtain ⟨pub',run'⟩ := patchObs t e ht
    rw [freshObs s d hs,freshObs t e ht,identity right hd he,← identity left hd he]
    constructor
    · intro same
      rw [same,run'] at run
      exact Int.ofNat_inj.mp (Option.some.inj run.symm)
    · intro same
      rw [pub,pub',same]

end LinkDemand.Elf
