import LinkDemandProgress

/-! Check the producer contracts on finite data. No query to the new file,
comparison of omitted fields, or repair of the planner's answer. -/
namespace LinkDemand
open LinkAdoption LinkReaders LinkPlan LinkClosure LinkLayout Relr.Store

structure Evidence where
  index : Index
  env : Env
  start : Objects
  rounds : List Round
  definitions : List Definition
  previous : Nat → Option Nat

def Evidence.attempt (w : Evidence) (flag : Bool) : Attempt :=
  ⟨w.definitions, w.previous, flag⟩

/-- A row for a changed binding accounts for the actual winning symbol.
The old lookup may fail. A positive lookup must describe the prior symbol. -/
def accounts (a b : Snapshot) (p : Attempt) (ps : List Nat) (k : Nat) : Prop :=
  k ∈ ps ∨
  (oracle a.source.input k = oracle b.source.input k ∧
    (∀ defn ∈ (oracle a.source.input k).toList,
      atId a.layout defn.sectionId = atId b.layout defn.sectionId ∧
        a.jump (target a.layout defn) = b.jump (target b.layout defn)) ∧
    a.symbolSize k = b.symbolSize k) ∨
  ∃ r ∈ p.defs, r.key = k ∧
    a.point k = some r.pin.address ∧
    address b.source b.layout k = some r.placed ∧ b.point k = some r.entry.1 ∧
    (∀ n ∈ (p.previous k).toList, n = a.symbolSize k) ∧ r.size = b.symbolSize k

instance (a b p ps k) : Decidable (accounts a b p ps k) := by
  unfold accounts
  infer_instance

theorem origin {a b p ps k} (h : accounts a b p ps k) : Origin a b p ps k := by
  rcases h with m | ⟨win,base,size⟩ | ⟨r,row,key,old,body,now,lookup,size⟩
  · exact .promoted m
  · exact .retained win (fun d eq => base d (by simp [eq])) size
  · exact .published r row key old body now (fun n eq => lookup n (by simp [eq])) size

instance (d : Index) : Decidable (Coherent d) := by
  unfold Coherent
  infer_instance

instance (d : Index) (i k) : Decidable (Uses d i k) := by
  unfold Uses
  infer_instance

def producers (a b : Snapshot) (d : Index) (o : Objects) (p : Attempt) (t : LinkAdoption.State) : Prop :=
  d.objects = b.source.input.regular ∧ b.source.input.archive = [] ∧ Routes b ∧
  (∀ block ∈ kept b.source (oracle b.source.input), ∀ s ∈ block.sites,
    owner s ∈ o.whole ∨ (block ∈ kept a.source (oracle a.source.input) ∧
      atId a.layout s.owner = atId b.layout s.owner)) ∧
  indexed (edit a b) d.objects ∧
  (∀ s ∈ liveSites b.source, ∀ k ∈ s.key.toList, accounts a b p t.promotions k) ∧
  a.lld = b.lld ∧
  (∀ s ∈ b.sizes, s.fileId ∈ o.whole ∨
    (s ∈ a.sizes ∧ atId a.layout s.sectionId = atId b.layout s.sectionId)) ∧
  (∀ s ∈ b.sizes, Uses d s.fileId s.key) ∧
  (∀ s ∈ b.sizes, accounts a b p t.promotions s.key) ∧
  (∀ s ∈ b.sizes, s.fileId ∈ t.whole → Mir.firstSize p.flag true s.code = false)

instance (a b d o p t) : Decidable (producers a b d o p t) := by
  unfold producers
  infer_instance

def certify (a b : Snapshot) (flag : Bool) (w : Evidence) : Option (Transition a b flag) := do
  let p := w.attempt flag
  if hd : Coherent w.index then
    match hr : finish w.index w.env w.start w.rounds p with
    | none => none
    | some t =>
      if hc : producers a b w.index w.start p t then
        let ⟨_,_,routes,blocks,ix,defs,mode,src,uses,sizes,applied⟩ := hc
        some ⟨w.index,w.env,w.start,w.rounds,p,t,rfl,(accepts hd).mp hr,routes,⟨blocks⟩,ix,
          fun s m k key => origin (defs s m k key),
          ⟨mode,src,uses,fun s m => origin (sizes s m),applied⟩⟩
      else none
  else none

def execute (a b : Snapshot) (flag : Bool) (w : Evidence) (old : Image) : Option Image :=
  (certify a b flag w).bind fun step => patch step old

variable {a b : Snapshot} {flag : Bool} {w : Evidence} {old now : Image}

/-- Failure of a producer check or planner prevents publication. Once
accepted, the selective patch has the exact full repair result, including
any failure of the writer. -/
theorem execute_eq (prior : CorrectImage a flag old) (w : Evidence) (b : Snapshot) :
    execute a b flag w old =
      (certify a b flag w).bind fun _ => LinkRepair.repairs old b.length b.fields := by
  unfold execute
  cases certify a b flag w with
  | none => rfl
  | some step => exact equivalent step prior

theorem certifies (hd : Coherent w.index) {t}
    (hr : finish w.index w.env w.start w.rounds (w.attempt flag) = some t)
    (hc : producers a b w.index w.start (w.attempt flag) t) :
    (certify a b flag w).isSome := by
  unfold certify
  dsimp only
  split
  · split
    · rename_i h
      rw [hr] at h
      contradiction
    · rename_i u h
      rw [hr] at h
      cases h
      rw [dite_eq_left hc]
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_⟩ := hc
      rfl
  · contradiction

/-- A sufficient condition for a complete, nonempty retry and a
successful selective write. All producer checks concern the initial
objects and the inputs. Neither a successful run nor a current image
is supplied. -/
theorem commits_resize (prior : History a true old) (hd : Coherent w.index)
    (inputs : producers a b w.index w.start (w.attempt true) (initial w.start))
    (allowed : Allowed b.length b.fields)
    (changed : pendingSizes (w.attempt true) [] ≠ [])
    (pins : retired w.definitions = [])
    (permitted : ∀ k ∈ pendingSizes (w.attempt true) [], k ∉ w.env.required)
    (readable : w.index.unreadable (pendingSizes (w.attempt true) []) = false)
    (fits : budget (service w.env w.index w.start) w.start
      (remaining w.index w.start (pendingSizes (w.attempt true) [])) = .iterate) :
    (execute a b true {w with rounds := [resizeRound (w.attempt true)]} old).isSome := by
  let u := {w with rounds := [resizeRound (w.attempt true)]}
  obtain ⟨_,t,done,ps,_⟩ := one_round hd w.env w.start (w.attempt true) rfl
    changed pins permitted readable fits
  have checks : producers a b u.index u.start (u.attempt true) t := by
    unfold producers at inputs ⊢
    simp only [u,Evidence.attempt,ps,initial,Mir.firstSize,Bool.not_true,
      Bool.false_and,implies_true,and_true] at inputs ⊢
    exact inputs
  have cert := certifies (w := u) hd done checks
  obtain ⟨step,hs⟩ := Option.isSome_iff_exists.mp cert
  rw [execute_eq (history prior),hs]
  change (LinkRepair.repairs old b.length b.fields).isSome
  rw [LinkRepair.repairs_eq]
  exact (repair_iff _ _ _).mpr allowed

theorem commit (prior : History a flag old) (ok : execute a b flag w old = some now) :
    History b flag now := by
  unfold execute at ok
  cases e : certify a b flag w with
  | none => simp [e] at ok
  | some step => exact .next prior step (by simpa only [e,Option.bind_some] using ok)

/-- Starting in any admitted history, execution itself entails the
existence of a fresh result. Neither a successful second link nor a
valid current file is a premise. -/
theorem no_stale (prior : History a flag old) (ok : execute a b flag w old = some now) :
    Tracks b flag ∧ ∃ clean, fresh b.length b.fields = some clean ∧
      ∀ f ∈ b.fields, read now.bytes f.file f.width = read clean.bytes f.file f.width :=
  (commit prior ok).fresh_result

end LinkDemand
