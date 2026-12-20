import IndexedList
import DynPortable
import DynSpecial

/-! Resolve non-word PLT entries against the relocated dependency group.
File addresses stay object-relative. PC-relative instructions use runtime PCs. -/
namespace Relr.Dynamic.Special
open Store Portable Abi

abbrev Group := List (Image × File)

def scope (g : Group) := (g.map Prod.fst).flatMap Image.exports

structure Job where
  atByte : Nat
  width : Nat
  payload : List Nat

def Job.stop (j : Job) := j.atByte + j.payload.length * j.width
def Job.store (m : File) (j : Job) := queue m (writes j.atByte j.width j.payload)

def resident (o : Image) (p size : Nat) :=
  o.hdr.dir.ss.any fun s => s.kind == 1 && s.vaddr ≤ p && p+size ≤ s.vaddr+s.memsz

def opd (g : Group) (addr : Nat) : Option (List Nat) := do
  if addr == 0 then return [0,0,0]
  else
    let e ← g.find? fun (o,_) =>
      o.src.bias ≤ addr && resident o (addr-o.src.bias) 24
    return fetch e.2 (addr-e.1.src.bias) 8 3

def smallStub (m : File) (site plt : Nat) : Bool :=
  let back := site+4-(plt+32)
  let entry := fetch m site 4 8
  entry == [0x03000000 + (site-plt),0x30680000 + (0x80000-back/4),
    0x01000000,0x01000000,0x01000000,0x01000000,0x01000000,0x01000000]

/-- A large entry uses a signed 13-bit byte offset from CALL to the
bound slot. Validate the stub and its initial resolver destination. -/
def bigStub (m : File) (site plt call : Nat) : Bool :=
  call ≥ plt+0x100004 && call+20 ≤ site && site-call < 4096 &&
    fetch m (call-4) 4 6 == [0x8a10000f,0x40000002,0x01000000,
      0xc25be000 + (site-call),0x83c3c001,0x9e100005] &&
    fetch m site 8 1 == [modulus + plt - call]

/-- Only the small SPARC case needs instructions. Keep their construction
lazy and prove the encoding for any sequence meeting CorrectPatch. -/
private def encodeWith (g : Group) (o : Image) (r : Row) (target : Nat)
    (instructions : Unit → Nat × List Nat) : Option Job := do
  let p := r.site
  let b := o.src.bias
  let a := r.explicitAddend
  let plt ← o.hdr.dir.ts.lookup 3
  guard (r.raw == 21 && target < modulus && p % 8 == 0 && a < modulus && b < modulus)
  if o.hdr.machine == 21 then
    guard (a == 0 && resident o p 24 && p ≥ plt+24 && (p-plt) % 24 == 0)
    return ⟨p,8,← opd g target⟩
  else
    guard (o.hdr.machine == 43 && target % 4 == 0 && b % 4 == 0)
    if a != 0 then
      let call := modulus-a
      guard (resident o p 8 && bigStub o.mem p plt call)
      return ⟨p,8,[target+a+modulus-b]⟩
    else
      guard (b+p+32 ≤ modulus && resident o p 32 && p ≥ plt+128 && p < plt+0x100000 && (p-plt) % 32 == 0 &&
        smallStub o.mem p plt)
      let code := instructions ()
      return ⟨code.1-b,4,code.2⟩

def encode (g : Group) (o : Image) (live : Bool) (r : Row) (target : Nat) : Option Job :=
  encodeWith g o r target (fun _ => patch (o.src.bias+r.site) target live)

def plan (g : Group) (o : Image) (live : Bool) (r : Row) : Option Job := do
  let ref ← r.ref
  let addr ← resolveWith false (scope g) ref
  encode g o live r addr

def disjoint (a b : Job) := a.stop ≤ b.atByte ∨ b.stop ≤ a.atByte

private instance (a b : Job) : Decidable (disjoint a b) := by
  unfold disjoint
  infer_instance

def separateData (o : Image) (j : Job) :=
  o.rows.all fun r => j.stop ≤ r.site || r.site + o.hdr.arch.width ≤ j.atByte

/-- Validate the entire Bald PLT layout, including unmodified delay slots.
Ordinary relocations cannot perturb a retained instruction or a resolver. -/
def geometry (o : Image) : Bool := Id.run do
  if o.plt.isEmpty then return true
  let some base := o.hdr.dir.ts.lookup 3 | return false
  let n := o.plt.length
  let ppc64 := o.hdr.machine == 21
  let size := if ppc64 then (n+1)*24 else (n+4)*32
  if !resident o base size then return false
  if !o.rows.all (fun r => r.site+8 ≤ base || base+size ≤ r.site) then return false
  return o.plt.indexed.all fun (i,r) =>
    if ppc64 then r.site == base+(i+1)*24 && r.explicitAddend == 0
    else if i < 32764 then r.site == base+(i+4)*32 && r.explicitAddend == 0
    else
      let block := (i-32764)/160
      let within := (i-32764)%160
      let start := base + 0x100000 + block*5120
      let count := min 160 (n-32764-block*160)
      r.site == start+count*24+within*8 &&
        r.explicitAddend == modulus-(start+within*24+4)

def finish (g : Group) (live : Bool) (entry : Image × File) : Option (Image × File) := do
  let jobs ← entry.1.plt.mapM (plan g entry.1 live)
  guard (decide (jobs.Pairwise disjoint) && (jobs.all (separateData entry.1) && geometry entry.1))
  return (entry.1,jobs.foldl Job.store entry.2)

def load (root : Source) (libs : List Source) (live : Bool) : Except String Group := do
  let g ← loadWith true root libs
  let some out := g.mapM (finish g live) | throw "invalid special PLT or provider"
  return out

private theorem frame_jobs (m : File) (jobs : List Job) (q : Nat)
    (h : ∀ j ∈ jobs, q < j.atByte ∨ j.stop ≤ q) :
    jobs.foldl Job.store m q = m q := by
  induction jobs generalizing m with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨here,rest⟩ := List.forall_mem_cons.mp h
    rw [List.foldl_cons, ih _ rest]
    exact preserve _ _ _ _ _ here

private theorem fetch_eq (m n : File) (p w k : Nat)
    (h : ∀ q, p ≤ q → q < p+k*w → m q = n q) :
    fetch m p w k = fetch n p w k := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_mul] at h
    have eq : read m p w = read n p w := by
      apply List.ext_getElem (by simp)
      intro i hi hj
      rw [read_at, read_at]
      rw [read_length] at hi
      exact h _ (by omega) (by omega)
    rw [fetch, fetch, eq, ih _ (by intros; apply h <;> omega)]

theorem jobs_exact (m : File) (js : List Job) (ok : js.Pairwise disjoint)
    (j : Job) (hj : j ∈ js) :
    fetch (js.foldl Job.store m) j.atByte j.width j.payload.length =
      j.payload.map (· % (256^j.width)) := by
  induction js generalizing m with
  | nil => contradiction
  | cons a js ih =>
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp hj with rfl | h
    · rw [List.foldl_cons, fetch_eq _ (Job.store m j)]
      · exact publish _ _ _ _
      · intro q lo hi
        apply frame_jobs
        intro b hb
        have d := apart b hb
        unfold disjoint Job.stop at *
        omega
    · exact ih _ rest h

/-- Observe the loaded entry using the consumer's addressing convention.
SPARC small entries use the PC of the first patched instruction. -/
private def observes (g : Group) (o : Image) (r : Row) (v : Nat) (out : File)
    (instructions : Unit → Nat × List Nat) : Prop :=
  if o.hdr.machine = 21 then
    ∃ xs, opd g v = some xs ∧ fetch out r.site 8 3 = xs.map (· % modulus)
  else if r.explicitAddend = 0 then
    let branch := instructions ()
    transfer branch.1 (fetch out (branch.1-o.src.bias) 4 branch.2.length) = some v
  else
    (o.src.bias + (modulus-r.explicitAddend) +
      value (order true (read out r.site 8))) % modulus = v

def Destination (g : Group) (o : Image) (live : Bool) (r : Row) (v : Nat) (out : File) : Prop :=
  observes g o r v out (fun _ => patch (o.src.bias+r.site) v live)

private theorem opd_size {g : Group} {addr : Nat} {xs : List Nat}
    (h : opd g addr = some xs) : xs.length = 3 := by
  unfold opd at h
  split at h
  · cases h
    rfl
  · obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl

private theorem encodes {g : Group} {o : Image} {r : Row} {v : Nat}
    (instructions : Unit → Nat × List Nat)
    (patchOk : v < modulus → o.src.bias+r.site+32 ≤ modulus →
      (o.src.bias+r.site) % 4 = 0 → v % 4 = 0 →
      CorrectPatch (o.src.bias+r.site) v (instructions ()))
    {j : Job} {out : File} (h : encodeWith g o r v instructions = some j)
    (readback : fetch out j.atByte j.width j.payload.length =
      j.payload.map (· % (256^j.width))) : observes g o r v out instructions := by
  unfold encodeWith at h
  unfold observes
  obtain ⟨plt,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,ok,h⟩ := Option.bind_eq_some_iff.mp h
  simp only [guard,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  split at ok <;> try contradiction
  rename_i admitted
  split at h
  · rename_i mach
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,desc,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [ite_eq_left (beq_iff_eq.mp mach)]
    refine ⟨xs,desc,?_⟩
    dsimp only at readback
    rw [opd_size desc] at readback
    exact readback
  · rename_i mach
    rw [ite_eq_right (fun eq => mach (beq_iff_eq.mpr eq))]
    obtain ⟨_,good,h⟩ := Option.bind_eq_some_iff.mp h
    simp only [guard,Bool.and_eq_true,beq_iff_eq] at good
    split at good <;> try contradiction
    split at h
    · rename_i add
      obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      rw [ite_eq_right (by simpa using add)]
      simp only [List.length_cons, List.length_nil, fetch, List.map_cons,
        List.map_nil, List.cons.injEq, and_true] at readback
      rw [readback]
      change (o.src.bias + (modulus-r.explicitAddend) +
        (v+r.explicitAddend+modulus-o.src.bias)%modulus)%modulus = v
      unfold modulus at admitted ⊢
      omega
    · rename_i add
      obtain ⟨_,fits,h⟩ := Option.bind_eq_some_iff.mp h
      simp only [guard,Bool.and_eq_true,decide_eq_true_eq] at fits
      split at fits <;> try contradiction
      rw [ite_eq_left (by simpa using add)]
      have facts := patchOk (by omega) (by omega)
        (by omega) (by omega)
      cases h
      dsimp only at readback ⊢
      rw [readback, List.map_congr_left (f := fun x => x % (256^4)) (g := id)
        (fun x hx => Nat.mod_eq_of_lt (facts.2.2.1 x hx)), List.map_id]
      exact facts.2.2.2

theorem destination_exact {g : Group} {o : Image} {live : Bool} {r : Row} {v : Nat}
    {j : Job} {out : File} (h : encode g o live r v = some j)
    (readback : fetch out j.atByte j.width j.payload.length =
      j.payload.map (· % (256^j.width))) : Destination g o live r v out := by
  exact encodes (fun _ => patch (o.src.bias+r.site) v live)
    (patch_exact (o.src.bias+r.site) v live) h readback

def Bound (g : Group) (live : Bool) (o : Image) (m out : File) : Prop :=
  ∃ js : List Job, o.plt.mapM (plan g o live) = some js ∧ js.Pairwise disjoint ∧
    geometry o = true ∧ (∀ r ∈ o.plt, ∃ s v, ∃ j : Job, r.ref = some s ∧ ResolvedWith false (scope g) s v ∧
      encode g o live r v = some j ∧ j ∈ js ∧ Destination g o live r v out ∧
      fetch out j.atByte j.width j.payload.length = j.payload.map (· % (256^j.width))) ∧
    (∀ q, (∀ j ∈ js, q < j.atByte ∨ j.stop ≤ q) → out q = m q) ∧
    (∀ r ∈ o.rows, word o.hdr.arch out r.site = word o.hdr.arch m r.site)

private theorem mapping {α β : Type} {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) (x : α) (hx : x ∈ xs) : ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨b,hb,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bs,hbs,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rcases List.mem_cons.mp hx with rfl | h
    · exact ⟨b,by simp,hb⟩
    · obtain ⟨y,hy,eq⟩ := ih hbs h
      exact ⟨y,List.mem_cons_of_mem _ hy,eq⟩

private theorem finished {g : Group} {live : Bool} {e out : Image × File}
    (ok : finish g live e = some out) : out.1 = e.1 ∧ Bound g live e.1 e.2 out.2 := by
  unfold finish at ok
  obtain ⟨js,hj,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,check,ok⟩ := Option.bind_eq_some_iff.mp ok
  cases ok
  simp only [guard, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at check
  split at check <;> try contradiction
  rename_i good
  refine ⟨rfl,js,hj,good.1,good.2.2,?_,frame_jobs _ _,?_⟩
  · intro r hr
    obtain ⟨j,mem,h⟩ := mapping hj r hr
    unfold plan at h
    obtain ⟨s,ref,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,enc⟩ := Option.bind_eq_some_iff.mp h
    have readback := jobs_exact e.2 _ good.1 j mem
    exact ⟨s,v,j,ref,(resolveWith_iff _ _ _ _).mp hv,enc,mem,destination_exact enc readback,readback⟩
  · intro r hr
    unfold word
    congr 2
    apply List.ext_getElem (by simp)
    intro i hi hj'
    rw [read_at,read_at]
    rw [read_length] at hi
    apply frame_jobs
    intro j mem
    have sep := List.all_eq_true.mp (good.2.1 j mem) r hr
    simp at sep
    omega

private theorem all_finished {g xs out : Group} {live : Bool}
    (ok : xs.mapM (finish g live) = some out) :
    out.map Prod.fst = xs.map Prod.fst ∧
    ∀ e ∈ out, ∃ m, (e.1,m) ∈ xs ∧ Bound g live e.1 m e.2 := by
  induction xs generalizing out with
  | nil =>
    change some [] = _ at ok
    cases ok
    simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨z,hz,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨zs,hzs,ok⟩ := Option.bind_eq_some_iff.mp ok
    cases ok
    obtain ⟨eq,done⟩ := finished hz
    obtain ⟨order,good⟩ := ih hzs
    refine ⟨by simp [eq,order],?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | h
    · rw [eq]
      exact ⟨x.2,by simp,done⟩
    · obtain ⟨m,mem,b⟩ := good e h
      exact ⟨m,List.mem_cons_of_mem _ mem,b⟩

theorem load_exact {root : Source} {libs : List Source} {live : Bool} {out : Group}
    (ok : load root libs live = .ok out) :
    ∃ g, loadWith true root libs = .ok g ∧ out.map Prod.fst = g.map Prod.fst ∧
      (∀ e ∈ g, Portable.Correct (scope g) e.1 e.2) ∧
      ∀ e ∈ out, ∃ m, (e.1,m) ∈ g ∧ Bound g live e.1 m e.2 := by
  unfold load at ok
  obtain ⟨g,hg,ok⟩ := Dir.bound ok
  split at ok <;> try contradiction
  rename_i results applied
  cases ok
  obtain ⟨_,_,_,_,_,_,_,_,_,good⟩ := loadWith_sound hg
  obtain ⟨order,final⟩ := all_finished applied
  exact ⟨g,hg,order,good,final⟩

end Relr.Dynamic.Special
