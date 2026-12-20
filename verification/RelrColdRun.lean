import RelrColdRanges
import RelrRustDecodeRestart

/-!
Cold execution of adaptive mixed-table histories. Each invocation
reconstructs the map and opens the translated Rust reader on the
current bytes. The strategy sees the current file before choosing
whether to try sparse replacement. Neither previous plan nor previous
byte write queue is an interpreter argument.
-/
namespace Relr.Elf.Cold
open Store History FileHistory MappedHistory Refinement Dual Dual.Rebuild
open Restart (Source snapshot boot material)
open RustEdit (Feasible fileTransaction)

abbrev Policy := Nat → File → Bool

def prepare (b : ByteArray) (d : Layouts) (s : Snapshot) (x : Dual.Edit) :
    Option (List Write × Report) := do
  let image ← RustImage.restore b.size (bytes b)
  match command 8 s.left x.request with
  | .patch gone rs mapped cap =>
    (fileTransaction image s.left x.request.destination cap gone rs mapped []).bind
      (RustOrder.complete RustOrder.reference d (bytes b) s x gone)
  | _ => none

def advance (slots : List Nat) (flag : Bool) (choose : Scheduler)
    (i : Nat) (b : ByteArray) (x : Dual.Edit) : Option (ByteArray × Report) := do
  let (d,s) ← boot b slots
  let (full,report) ← prepare b d s x
  let ws := Dual.Rust.select d x (bytes b) s flag report full
  let (g,ok) := dispatch s.left (bytes b) (choose i ws)
  if ok then some (material b.size g,report) else none

def run (slots : List Nat) (policy : Policy) (choose : Scheduler) :
    Nat → ByteArray → List Dual.Edit → Option (ByteArray × List Report)
  | _, b, [] => some (b,[])
  | i, b, x::xs => do
    let (next,report) ← advance slots (policy i (bytes b)) choose i b x
    let (last,log) ← run slots policy choose (i+1) next xs
    return (last,report :: log)

/-- A true stop/start at an arbitrary intermediate edit boundary requires
only the latest file and the next index, even for data-dependent policies. -/
theorem resume (slots : List Nat) (policy : Policy) (choose : Scheduler)
    (i : Nat) (b : ByteArray) (xs ys : List Dual.Edit) :
    run slots policy choose i b (xs ++ ys) = (do
      let (mid,first) ← run slots policy choose i b xs
      let (last,second) ← run slots policy choose (i+xs.length) mid ys
      return (last,first ++ second)) := by
  induction xs generalizing i b with
  | nil =>
    simp only [run,List.nil_append,List.length_nil,Nat.add_zero,Option.bind_eq_bind,Option.bind_some]
    cases run slots policy choose i b ys <;> rfl
  | cons x xs ih =>
    rw [List.cons_append,run,run]
    simp only [Option.bind_eq_bind,List.length_cons]
    cases step : advance slots (policy i (bytes b)) choose i b x with
    | none => rfl
    | some pair =>
      obtain ⟨mid,report⟩ := pair
      simp only [Option.bind_some,ih]
      rw [show i+1+xs.length = i+(xs.length+1) by omega]
      cases run slots policy choose (i+1) mid xs with
      | none => rfl
      | some pair =>
        obtain ⟨next,more⟩ := pair
        simp only [Option.bind_eq_bind,Option.bind_some,pure]
        cases run slots policy choose (i+(xs.length+1)) next ys <;> rfl

variable {b c : ByteArray} {d : Layouts} {e : Parsed} {p : Plan} {idx : Option Nat}
  {x : Dual.Edit} {xs : List Dual.Edit}

structure Headers (b : ByteArray) (e : Parsed) (d : Layouts) : Prop extends Source b e d where
  limit : b.size + 16 < 2^64
  head : 64 ≤ b.size
  array : Metadata.start b 8 + Metadata.count b 8 * 56 ≤ b.size

theorem Headers.read (h : Headers b e d) :
    RustImage.restore b.size (bytes b) = some (RustTables.raw d.region d.relr (bytes b)) := by
  have read := RustImage.headers_exact b (h.size ▸ h.small) h.head h.array
  rw [← h.headers] at read
  have found := RustImage.first_dynamic _ _ h.dynamic
  let m : Map := ⟨d.relr.segments,b.size,0,0,[]⟩
  have opened := RustImage.image_exact (Metadata.region e) m (bytes b)
    (by change Mapping.layoutOk d.relr.segments b.size; rw [← h.size]; exact h.ok)
    h.limit (by change e.dynamic.offset+e.dynamic.filesz ≤ b.size
                rw [← h.size]; exact (Mapping.mapRange_sound h.mapped).2)
  simp only [RustImage.restore, read, Option.bind_eq_bind, Option.bind_some,found]
  have same : RustTables.raw (Metadata.region e) m (bytes b) =
      RustTables.raw d.region d.relr (bytes b) := by
    simp only [RustTables.raw, h.reg, m, h.size]
  rw [← same]
  exact congrArg Option.join opened

theorem Headers.update (h : Headers b e d) {ws : List Write} (kept : Restart.Keeps b ws)
    (size : c.size = b.size) (written : bytes c = queue (bytes b) ws) :
    Headers c e d ∧ (∀ ys, Protected b d ys → Protected c d ys) ∧
      ∀ tail, Restart.Keeps c tail → Restart.Keeps b tail := by
  obtain ⟨off,n,_⟩ := Restart.headers_eq kept written
  refine ⟨⟨(h.toSource.updated kept size written).1,by rw [size]; exact h.limit,
    by rw [size]; exact h.head,by rw [size,off,n]; exact h.array⟩,?_,?_⟩
  · have eq : Clear c = Clear b := by funext o l; simp only [Clear,off,n]
    rintro ys ⟨fixed,room⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [eq]; exact fixed.directory
    · intro site mem
      rw [eq]; exact fixed.fields site mem
    · intro y hy
      constructor <;> rw [eq]
      · exact (room y hy).left
      · exact (room y hy).right
  · intro tail guard
    simpa only [Restart.Keeps,off,n] using guard

private theorem prepared (h : Headers b e d) (static : Static d) (r : Ready d p (bytes b))
    (cnt : Counter d (bytes b) idx p.rela) (feasible : Feasible d x) :
    prepare b d (snapshot d p) x = some (records d idx p x, (predict d p x).2) := by
  rw [prepare,h.read]
  change RustOrder.prepare RustOrder.reference d (bytes b) x (snapshot d p) = _
  rw [RustOrder.prepare_exact RustOrder.stable_reference]
  exact (RustEdit.prepare_exact .rebuild static r h.small x feasible).trans
    (congrArg some (stage_exact r cnt x))

private theorem scheduled {ws : List Write} (bound : InBounds d.left ws)
    (f : File) (choose : Scheduler) (i : Nat) :
    dispatch d.left f (choose i ws) = (queue f ws,true) := by
  let s := choose i ws
  have fit : ∀ a ∈ ws, stop a ≤ d.left.size := fun a ha => (bound a ha).1
  rw [dispatch,store_scheduled _ _ _ _ s.perm s.sorted _ _ s.parallel fit,commit_ok _ fit]


private theorem execute (h : Headers b e d) (static : Static d) (r : Ready d p (bytes b))
    (cnt : Counter d (bytes b) idx p.rela) (feasible : Feasible d x)
    (flag : Bool) (i : Nat)
    (bound : InBounds d.left (writes d idx (bytes b) p x flag)) (choose : Scheduler) :
    let ws := writes d idx (bytes b) p x flag
    let next := queue (bytes b) ws
    let report := (predict d p x).2
    advance d.relr.fields flag choose i b x = some (material b.size next,report) ∧
    Dual.Rust.attempt d flag choose i (bytes b) x = some (next,report) := by
  have build := prepared h static r cnt feasible
  have compiled := (RustEdit.prepare_exact .rebuild static r h.small x feasible).trans
    (congrArg some (stage_exact r cnt x))
  have pick := Dual.Rust.select_exact r cnt x flag
  have stored := scheduled bound (bytes b) choose i
  dsimp only [writes] at stored ⊢
  constructor
  · rw [advance,Restart.boot_exact h.toSource static r]
    unfold snapshot at build
    simp only [Option.bind_eq_bind, Option.bind_some, build, snapshot]
    dsimp only at pick
    rw [pick, stored]
    rfl
  · rw [Dual.Rust.attempt,scan_exact r]
    simp only [RustOrder.prepare_exact RustOrder.stable_reference, Option.bind_eq_bind, Option.bind_some,compiled]
    dsimp only at pick
    rw [pick,stored]
    rfl

/-- The same actual sparse/full log works for every choice of schedule.
The forecast fixes the reports but the policy can affect row order. -/
structure Trace (b : ByteArray) (d : Layouts) (idx : Option Nat) (xs : List Dual.Edit)
    (policy : Policy) (i : Nat) (final : ByteArray) (reports : List Report) (ws : List Write) : Prop where
  size : final.size = b.size
  written : bytes final = queue (bytes b) ws
  bound : InBounds d.left ws
  kept : Restart.Keeps b ws
  confined : ∀ a ∈ ws, Restart.confined .rebuild d idx a
  raw : ∀ choose, run d.relr.fields policy choose i b xs = some (final,reports)
  stored : ∀ choose, Dual.Rust.run d policy choose i (bytes b) xs = some (bytes final,reports)

theorem simulation (h : Headers b e d) (static : Static d) (r : Ready d p (bytes b))
    (cnt : Counter d (bytes b) idx p.rela)
    (xs : List Dual.Edit) (allowed : ∀ x ∈ xs, Allowed d x ∧ Feasible d x)
    (protectedRanges : Protected b d xs) (policy : Policy) (i : Nat) :
    let v := forecast d p xs
    ∃ q final ws, Trace b d idx xs policy i final v.2 ws ∧ Headers final e d ∧
      Ready d q (bytes final) ∧ Counter d (bytes final) idx q.rela ∧ Strategy.Related q v.1 := by
  induction xs generalizing p b i with
  | nil =>
    exact ⟨p,b,[],⟨rfl,rfl,by simp [InBounds],by simp [Restart.Keeps],by simp,
      fun _ => rfl,fun _ => rfl⟩,h,r,cnt,rfl,.refl _⟩
  | cons x xs ih =>
    rw [List.forall_mem_cons] at allowed
    obtain ⟨fixed,room⟩ := protectedRanges
    rw [List.forall_mem_cons] at room
    let flag := policy i (bytes b)
    let ws := writes d idx (bytes b) p x flag
    let f := queue (bytes b) ws
    let c := material b.size f
    obtain ⟨bound,kept,confined⟩ := ranges fixed static allowed.1.1 r cnt room.1 flag
    have exec := execute h static r cnt allowed.1.2 flag i bound
    have finite : Restart.FiniteFile d.left.size (bytes b) := by
      change Restart.FiniteFile d.relr.size (bytes b)
      rw [h.size]
      exact Restart.finite_bytes b
    have asFile : Restart.FiniteFile b.size f := by
      rw [← h.size]
      exact Restart.queue_finite finite bound
    have written : bytes c = f := Restart.restore asFile
    have len : c.size = b.size := Restart.material_size _ _
    obtain ⟨headers,guard,preserve⟩ := h.update kept len written
    let default := fun _ : Nat => defaultSchedule 1
    obtain ⟨q,g,step,ready,count,rel⟩ := Strategy.single static allowed.1.1 r cnt flag default i
    rw [← Dual.Rust.attempt_exact static r cnt h.small allowed.1.2 flag default i,
      (exec default).2] at step
    have eq : bytes c = g := written.trans (congrArg Prod.fst (Option.some.inj step))
    rw [← eq] at ready count
    obtain ⟨u,final,tail,tr,done,checkpoint,num,related⟩ :=
      ih headers ready count allowed.2 (guard _ ⟨fixed,room.2⟩) (i+1)
    obtain ⟨matching,reports⟩ := Strategy.forecast_perm rel d xs
    refine ⟨u,final,ws ++ tail,?_,done,checkpoint,num,
      related.packed.trans matching.packed,related.rows.trans matching.rows⟩
    refine ⟨tr.size.trans len,?_,?_,?_,?_,?_,?_⟩
    · rw [tr.written,written,queue_append]
    · rw [InBounds,List.forall_mem_append]
      exact ⟨bound,tr.bound⟩
    · rw [Restart.Keeps,List.forall_mem_append]
      exact ⟨kept,preserve tail tr.kept⟩
    · rw [List.forall_mem_append]
      exact ⟨confined,tr.confined⟩
    · intro choose
      rw [run,(exec choose).1]
      simp only [Option.bind_eq_bind, Option.bind_some,forecast]
      erw [tr.raw choose,reports]
      rfl
    · intro choose
      have stored := (exec choose).2
      change Dual.Rust.attempt d flag choose i (bytes b) x = some (f,_) at stored
      rw [← written] at stored
      rw [Dual.Rust.run,stored]
      simp only [Option.bind_eq_bind, Option.bind_some, tr.stored choose, reports, forecast]
      rfl

end Relr.Elf.Cold
