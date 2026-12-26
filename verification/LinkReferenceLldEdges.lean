import LinkReferenceNamed

/-! Image edges of an ordinary x86-64 LLD-mode link. The driver in
bald-layout-assign-symbols/prep.rs is not translated. Model its reverse
searches on the retained image, separately from the by-name lookups
(which can see empty sections). No script, large sections, explicit
addresses or empty rodata cursor. -/
namespace LldEdges
open LinkObjects LinkPlan LinkReference

structure Section where
  addr : Nat
  size : Nat
  exec : Bool
  write : Bool
  nobits : Bool
  bss : Bool

def Section.stop (s : Section) := s.addr + s.size

/-- The results of looking up .bss and the end of .data1 (else .data).
With neither data description, prep uses the BSS cursor, falling back
to the last initialized byte's successor. Missing .bss itself gives
zero in LinkerNames.bounds, not that fallback. -/
structure Names where
  bss : Option Nat
  data : Option Nat
  /-- prep.rs end_at_bss: an empty .bss with an address, no explicit
  placement and the last retained section preceding its statement. -/
  endAtBss : Bool

structure Values where
  text : Nat
  data : Nat
  bss : Nat
  last : Nat
  deriving DecidableEq

def rx (s : Section) := !s.write && s.exec
def stored (s : Section) := !s.nobits
def initialized (s : Section) := stored s && s.write

/-- In the domain below there is RX code and hence a stored section.
The last initialized section includes RELRO. Only the absence of *all*
initialized writable sections selects the empty data cursor. -/
def values (image : List Section) (names : Names) : Values :=
  let back := image.reverse
  let file := ((back.find? stored).map Section.stop).getD 0
  let data := if image.any initialized then file else names.data.getD ((names.bss.filter (· != 0)).getD file)
  ⟨((back.find? rx).map Section.stop).getD 0, data, names.bss.getD 0,
    if names.endAtBss then names.bss.getD 0 else (back.head?.map Section.stop).getD 0⟩

/-- Placement facts, in the same units as EdgeStage.Rests and Sits.
A zero-filled input may actually have bytes in the file. -/
structure Placed (j : Job) (l : Layout) (image : List Section) : Prop where
  rests : ∀ p ∈ j.parts, Named.rests p = true → ∃ s ∈ image,
    (p.flags &&& 4 ≠ 0 → rx s = true) ∧ (atId l p.block.id).address + p.size ≤ s.stop
  sits : ∀ p ∈ j.parts, partPermissions p = 6 ∧ 0 < p.size ∧ isTls p.flags = false ∧ p.block.unwind = false →
    ∃ s ∈ image, s.write = true ∧ (p.zeroFill = false → stored s = true) ∧
      (Named.outputName p.name = LinkReserved.ascii ".bss" ↔ s.bss = true) ∧
      s.addr ≤ (atId l p.block.id).address ∧ (atId l p.block.id).address + p.size ≤ s.stop

/-- As for EdgeStage.memory and text, a LOAD need only cover its
sections. Empty descriptions have no such guarantee. The two lookup facts about .bss also apply when absent,
so absence with ordinary stored writable data is explicitly excluded. -/
structure Ordinary (j : Job) (ps : List Program) (image : List Section) (names : Names) : Prop where
  order : image.Pairwise fun a b => a.stop ≤ b.addr
  tail : image.Pairwise fun a b => a.bss = true → b.nobits = true
  code : ∃ s ∈ image, rx s = true ∧ stored s = true
  carried : ∀ s ∈ image, ∃ h ∈ ps, h.segment.kind = 1 ∧ h.segment.memsz ≠ 0 ∧
    h.segment.vaddr ≤ s.addr ∧ s.stop ≤ h.segment.vaddr + h.segment.memsz ∧
    (rx s = true → h.flags &&& 1 ≠ 0) ∧ (stored s = true → s.stop ≤ h.segment.vaddr + h.segment.filesz)
  bssRoom : names.bss.getD 0 ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  afterLast : names.endAtBss = true → ∀ s ∈ image.reverse.head?.toList, s.stop ≤ names.bss.getD 0
  emptyBss : (∀ z ∈ image, z.bss = false) →
    ∀ s ∈ image, initialized s = true → s.stop ≤ names.bss.getD 0
  lookup : ∀ s ∈ image, s.bss = true → names.bss = some s.addr
  emptyRoom : image.any initialized = false → ∀ n ∈ names.data.toList, n ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  emptyBefore : image.any initialized = false → ∀ n ∈ names.data.toList,
    ∀ z ∈ image, z.bss = true → z.nobits = true → n ≤ z.addr

/-- A reverse search bounds every matching section even across gaps. -/
private theorem found (f : Section → Bool) {xs : List Section}
    (order : xs.Pairwise fun a b => b.stop ≤ a.addr) (some_ : ∃ s ∈ xs, f s = true) :
    ∃ s ∈ xs, f s = true ∧ xs.find? f = some s ∧ ∀ t ∈ xs, f t = true → t.stop ≤ s.stop := by
  induction xs with
  | nil => simp at some_
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp order
    by_cases h : f x = true
    · refine ⟨x,by simp,h,by simp [h],fun t mt _ => ?_⟩
      rcases List.mem_cons.mp mt with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans (first t m) (Nat.le_add_right ..)
    · have ex : ∃ s ∈ xs, f s = true := by
        obtain ⟨s,m,u⟩ := some_
        exact ⟨s,(List.mem_cons.mp m).resolve_left (by rintro rfl; contradiction),u⟩
      obtain ⟨s,m,u,v,w⟩ := ih rest ex
      refine ⟨s,List.mem_cons_of_mem _ m,u,by simp [h,v],fun t mt ht => w t ?_ ht⟩
      exact (List.mem_cons.mp mt).resolve_left (by rintro rfl; contradiction)

/-- The four non-header fields of ImageNames.Edges. -/
structure Holds (j : Job) (l : Layout) (ps : List Program) (v : Values) : Prop where
  code : Named.Past j l true v.text ∧ v.text ≤ Boundaries.value ps .textEnd
  data : Named.Divides j l ps v.data ∧ v.data ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  bss : Named.Divides j l ps v.bss ∧ v.bss ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j
  last : Named.Past j l false v.last ∧ v.last ≤ up (Boundaries.value ps .memoryEnd) + Named.spare j

variable {j : Job} {l : Layout} {ps : List Program} {image : List Section} {names : Names}

private theorem reaches (keep : Program → Bool) (xs : List Program) (n : Nat) :
    let stop := xs.foldl (fun v p => if keep p then max v (p.segment.vaddr + p.segment.memsz) else v) n
    n ≤ stop ∧ ∀ p ∈ xs, keep p = true → p.segment.vaddr + p.segment.memsz ≤ stop := by
  induction xs generalizing n with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    obtain ⟨lo,rest⟩ := ih (if keep x then max n (x.segment.vaddr + x.segment.memsz) else n)
    refine ⟨Nat.le_trans (by split <;> omega) lo,fun p m k => ?_⟩
    rcases List.mem_cons.mp m with rfl | m
    · rw [k] at lo ⊢; simp only [ite_true] at lo ⊢; omega
    · exact rest p m k

private theorem bounds (o : Ordinary j ps image names) {s : Section} (ms : s ∈ image) :
    s.stop ≤ Boundaries.value ps .memoryEnd ∧ (rx s = true → s.stop ≤ Boundaries.value ps .textEnd) := by
  obtain ⟨h,m,kind,live,_,hi,flag,_⟩ := o.carried s ms
  let loads := ps.filter fun p => p.segment.kind == 1 && p.segment.memsz != 0
  have mem : h ∈ loads := List.mem_filter.mpr ⟨m,by simp [kind,live]⟩
  constructor
  · exact Nat.le_trans hi ((reaches (fun _ => true) loads 0).2 h mem rfl)
  · intro r
    have test : (fun n (p : Program) => if p.flags &&& 1 == 0 then n else max n (p.segment.vaddr + p.segment.memsz)) =
        (fun n p => if !(p.flags &&& 1 == 0) then max n (p.segment.vaddr + p.segment.memsz) else n) := by
      funext n p; cases p.flags &&& 1 == 0 <;> rfl
    unfold Boundaries.value
    simp only [test]
    exact Nat.le_trans hi ((reaches (fun p => !(p.flags &&& 1 == 0)) loads 0).2 h mem (by simpa using flag r))

/-- If .bss has contents, the order alone puts every other stored
section before it. This also applies to read-only sections. -/
private theorem earlier (o : Ordinary j ps image names) {s z : Section} (ms : s ∈ image) (mz : z ∈ image)
    (file : stored s = true) (b : z.bss = true) (ne : s ≠ z) : s.stop ≤ z.addr := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ms
  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp mz
  rcases Nat.lt_trichotomy i k with lt | eq | gt
  · exact List.pairwise_iff_getElem.mp o.order i k hi hk lt
  · subst k; exact absurd rfl ne
  · have zero := List.pairwise_iff_getElem.mp o.tail k i hk hi gt b
    simp [stored,zero] at file

private theorem before (o : Ordinary j ps image names) :
    ∀ s ∈ image, initialized s = true → s.bss = false → s.stop ≤ names.bss.getD 0 := by
  intro s ms init nb
  by_cases live : ∃ z ∈ image, z.bss = true
  · obtain ⟨z,mz,b⟩ := live
    rw [o.lookup z mz b]
    exact earlier o ms mz (Bool.and_eq_true_iff.mp init).1 b (by rintro rfl; simp [nb] at b)
  · exact o.emptyBss (fun z mz => Bool.eq_false_iff.mpr fun b => live ⟨z,mz,b⟩) s ms init

private theorem divides (p : Placed j l image) (o : Ordinary j ps image names) {n : Nat}
    (lo : ∀ s ∈ image, initialized s = true → s.bss = false → s.stop ≤ n)
    (hi : ∀ s ∈ image, s.bss = true → s.nobits = true → n ≤ s.addr) :
    Named.Divides j l ps n := by
  intro t mt plain
  obtain ⟨s,m,w,k,b,a,e⟩ := p.sits t mt plain
  dsimp only
  split
  · intro named
    cases z : s.nobits with
    | true => exact .inl (Nat.le_trans (hi s m (b.mp named) z) a)
    | false =>
      obtain ⟨h,mh,kind,_,start,_,_,file⟩ := o.carried s m
      exact .inr ⟨h,mh,kind,Nat.le_trans start a,Nat.le_trans e (file (by simp [stored,z]))⟩
  · rename_i nz
    cases z : s.bss with
    | true => exact .inr (b.mpr z)
    | false => exact .inl (Nat.le_trans e (lo s m (Bool.and_eq_true_iff.mpr ⟨k (Bool.eq_false_iff.mpr nz),w⟩) z))

theorem edges (p : Placed j l image) (o : Ordinary j ps image names) :
    Holds j l ps (values image names) := by
  have search (f : Section → Bool) (ex : ∃ s ∈ image, f s = true) :
      ∃ s ∈ image, f s = true ∧ image.reverse.find? f = some s ∧ ∀ t ∈ image, f t = true → t.stop ≤ s.stop := by
    simpa only [List.mem_reverse] using found f (xs := image.reverse)
      (List.pairwise_reverse.mpr o.order) (by simpa only [List.mem_reverse] using ex)
  obtain ⟨x,m,r,k⟩ := o.code
  obtain ⟨c,mc,rc,ec,hc⟩ := search rx ⟨x,m,r⟩
  obtain ⟨d,md,kd,ed,hd⟩ := search stored ⟨x,m,k⟩
  obtain ⟨z,mz,_,ez,hz⟩ := search (fun _ => true) ⟨x,m,rfl⟩
  have last : image.reverse.head? = some z := by
    cases h : image.reverse <;> simp [h] at ez ⊢ <;> assumption
  have room {s} (ms : s ∈ image) : s.stop ≤ up (Boundaries.value ps .memoryEnd) :=
    Nat.le_trans (bounds o ms).1 (up_spec _).1
  have splitB := divides p o (before o) fun s ms bs _ => by rw [o.lookup s ms bs]; exact Nat.le_refl _
  have splitD := divides p o (n := d.stop)
    (fun s ms init _ => hd s ms (Bool.and_eq_true_iff.mp init).1)
    (fun s ms bs ns => earlier o md ms kd bs (by rintro rfl; simp [stored,ns] at kd))
  simp only [values,ed,ec,last,Option.map_some,Option.getD_some]
  refine ⟨⟨?_,(bounds o mc).2 rc⟩,?_,⟨splitB,o.bssRoom⟩,?_⟩
  · intro t mt rest exec
    obtain ⟨s,ms,code,high⟩ := p.rests t mt rest
    exact Nat.le_trans high (hc s ms (code (exec rfl)))
  · cases h : image.any initialized with
    | true => exact ⟨splitD,Nat.le_add_right_of_le (room md)⟩
    | false =>
      cases e : names.data with
      | some n =>
        refine ⟨divides p o ?_ (o.emptyBefore h n (by simp [e])),o.emptyRoom h n (by simp [e])⟩
        intro s ms init _
        exact absurd (List.any_eq_true.mpr ⟨s,ms,init⟩) (by simp [h])
      | none =>
        cases b : names.bss with
        | none => exact ⟨splitD,Nat.le_add_right_of_le (room md)⟩
        | some n =>
          have a := o.bssRoom
          rw [b] at splitB a
          by_cases zero : n = 0
          · subst n; exact ⟨splitD,Nat.le_add_right_of_le (room md)⟩
          · simp [Option.filter_some,zero]
            exact ⟨splitB,a⟩
  · have past (n : Nat) (le : z.stop ≤ n) : Named.Past j l false n := by
      intro t mt rest _
      obtain ⟨s,ms,_,high⟩ := p.rests t mt rest
      exact Nat.le_trans high (Nat.le_trans (hz s ms rfl) le)
    cases atBss : names.endAtBss with
    | true => exact ⟨past _ (o.afterLast atBss z (by simp [last])),o.bssRoom⟩
    | false => exact ⟨past _ (Nat.le_refl _),Nat.le_add_right_of_le (room mz)⟩

#print axioms edges
end LldEdges
