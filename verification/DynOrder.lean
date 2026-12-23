import DynOrderSort

/-! From file-ordered collections through the ELF relative reservation,
runtime-key staging, stable order and final target-endian publication. -/
namespace Relr.Dynamic.Order
open Wire Portable Store
set_option maxHeartbeats 600000

/-- The three policies in bald-output-dyn. The split-host span and the
individual sections both use the group policy. -/
inductive Region where
  | joined | pool | group
  deriving DecidableEq, Repr

structure Mode where
  lld : Bool
  combine : Bool
  hasIfunc : Bool
  region : Region := .pool
  deriving Repr

def enabled (m : Mode) : Bool :=
  match m.region with
  | .joined => m.combine
  | .pool => m.lld || m.hasIfunc
  | .group => m.hasIfunc

def lldSort (m : Mode) := m.region == .pool && m.lld

/-- Symbol type and section index, including the null symbol. -/
abbrev Symbols := List (Nat × Nat)

def resolver (syms : Symbols) (symbol : Nat) :=
  syms[symbol]?.any fun s => Mir.ifunc s.1 s.2

def authKind (a : Arch) :=
  Mir.authenticated (a == .Aarch64 || a == .Aarch64Be) (layout a).codes.irel

def keyFields (a : Arch) (m : Mode) (syms : Symbols) (sym kind site : Nat) : Key :=
  (Mir.category kind (layout a).t.relative (layout a).codes.irel (authKind a)
    (resolver syms sym), Mir.rest (lldSort m) m.combine sym site)

def key (a : Arch) (m : Mode) (syms : Symbols) (r : Record) :=
  keyFields a m syms (r.info / 2^32) (r.info % 2^32) r.site

def staged (a : Arch) (r : Record) :=
  let t := (layout a).t
  serialize t.width false (Wire.Mir.words t r)

def fromStage (a : Arch) (m : Mode) (syms : Symbols) (bytes : List Nat) : Option Key := do
  let t := (layout a).t
  let site :: info :: _ := readWords t.width false (if t.rel then 2 else 3) bytes | none
  let (sym,kind) := Mir.parts t.width info
  return keyFields a m syms sym kind site

theorem stage_fields (a : Arch) (m : Mode) (syms : Symbols) (bytes : List Nat) :
    let w := (layout a).t.width
    let lld := lldSort m
    fromStage a m syms bytes = some (Mir.usable lld m.combine
      (Mir.full (layout a).t.relative (layout a).codes.irel (authKind a) syms w
        (value ((bytes.drop w).take w)) (value (bytes.take w)))) := by
  unfold fromStage
  dsimp only
  cases (layout a).t.rel <;> rfl

theorem staged_key (a : Arch) (m : Mode) (syms : Symbols) (r : Record)
    (ty : Typed r) (ok : Fits (layout a).t r) :
    fromStage a m syms (staged a r) = some (key a m syms r) := by
  let t := (layout a).t
  have size : (if t.rel then 2 else 3) = (fields t r).length := by
    cases e : t.rel <;> simp [fields,e]
  have parts : Mir.parts t.width (packed t r) = (r.info / 2^32, r.info % 2^32) := by
    have pair := Prod.ext (x := (packed t r / radix t,packed t r % radix t))
      (y := (r.info / 2^32,r.info % 2^32)) (unpack ok).1 (unpack ok).2
    unfold Mir.parts
    split <;> rename_i h <;> simpa [radix,h] using pair
  change fromStage a m syms (serialize t.width false (Wire.Mir.words t r)) = _
  rw [encoding (shape a) r ok]
  unfold fromStage
  dsimp only
  rw [size,readSerialized _ _ _ (bounded (shape a) ty ok)]
  unfold fields
  simp [parts,key,t] at *

theorem category (a : Arch) (m : Mode) (syms : Symbols) (r : Record) :
    let kind := r.info % 2^32
    let sym := r.info / 2^32
    let defined := syms[sym]?.any fun s => s.1 == 10 && s.2 != 0
    let irel := kind == (layout a).codes.irel || kind == authKind a
    key a m syms r =
      (if irel then 3 else if defined then 2
       else if kind == (layout a).t.relative then 0 else 1,
       if lldSort m && m.combine then (sym,r.site) else (0,0)) := by
  have eq : Mir.ifunc = fun ty shndx => ty == 10 && shndx != 0 := by
    funext ty shndx; unfold Mir.ifunc; cases (ty == 10) <;> rfl
  unfold key keyFields resolver
  rw [eq]
  simp only [Mir.category,Mir.rest]
  cases lldSort m <;> simp <;> split <;> simp_all

theorem four (a : Arch) (m : Mode) (syms : Symbols) (r : Record) :
    (key a m syms r).1 < 4 := by
  simp only [key,keyFields,Mir.category]
  repeat' first | split | decide

def reorder (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record) :=
  if enabled m then arranged (key a m syms) xs else xs

theorem preserved (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record) :
    (reorder a m syms xs).Perm xs := by
  unfold reorder
  split
  · exact permutation _ _ _ (fun _ => List.mergeSort_perm _ _) (fun r _ => four a m syms r)
  · exact .refl _

theorem ordered (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record) (h : enabled m) :
    (reorder a m syms xs).Pairwise (fun x y => compareBy (key a m syms) x y) := by
  rw [reorder,ite_eq_left h]
  exact sorted _ _

theorem ties (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record) (k : Key) :
    let p := fun r => key a m syms r == k
    (reorder a m syms xs).filter p = xs.filter p := by
  unfold reorder
  split
  · exact stable _ _ (fun r _ => four a m syms r) _
  · rfl

private theorem leading (p : Record → Bool) (ys : List Record)
    (h : ys.Pairwise fun x y => p y → p x) :
    ys = ys.filter p ++ ys.filter (fun x => !p x) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨f,pairs⟩ := List.pairwise_cons.mp h
    cases b : p y
    · have miss : ys.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx px =>
        Bool.false_ne_true (b.symm.trans (f x hx px))
      have rest := ih pairs
      rw [miss,List.nil_append] at rest
      simp [b,miss,← rest]
    · simpa [b] using congrArg (List.cons y) (ih pairs)

/-- The first block consists of all category-zero records. Resolver
records cannot appear among them, even if discovered first. -/
theorem relative_run (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record)
    (h : enabled m) :
    let ys := reorder a m syms xs
    let p := fun r => (key a m syms r).1 == 0
    ys = ys.filter p ++ ys.filter (fun r => !p r) ∧
      (ys.filter p).length = (xs.filter p).length := by
  refine ⟨leading _ _ ((ordered a m syms xs h).imp ?_),
    ((preserved a m syms xs).filter _).length_eq⟩
  intro x y cmp e
  simp [compareBy,leKey] at cmp
  simp at e ⊢
  omega

/-- In every mode, the records whose application runs a resolver of this
image end the table, after every record that fills a word the resolver may
read. -/
theorem resolver_run (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record)
    (h : enabled m) :
    let ys := reorder a m syms xs
    let p := fun r =>
      let kind := r.info % 2^32
      !(kind == (layout a).codes.irel || kind == authKind a || resolver syms (r.info / 2^32))
    ys = ys.filter p ++ ys.filter (fun r => !p r) := by
  refine leading _ _ ((ordered a m syms xs h).imp ?_)
  intro x y cmp e
  dsimp only at e ⊢
  have cat : ∀ r, (!(r.info % 2^32 == (layout a).codes.irel || r.info % 2^32 == authKind a ||
      resolver syms (r.info / 2^32))) = decide ((key a m syms r).1 < 2) := by
    intro r
    simp only [key,keyFields,Mir.category]
    repeat' split
    all_goals simp_all
  rw [cat] at e ⊢
  simp [compareBy,leKey] at cmp
  simp at e ⊢
  omega

structure Pool where
  files : Runs
  got : List Record := []
  imports : List Record := []
  tls : List Record := []
  authGot : List Record := []
  authData : List Record := []
  ifuncs : List Record := []
  authResolvers : List Record := []
  authDataResolvers : List Record := []
  inputOnly : Bool := false
  gotFirst : Bool := false

def Pool.relatives (p : Pool) :=
  Mir.relativeRuns p.inputOnly p.gotFirst (inLane .relative p.files) p.got

theorem relative_contents (p : Pool) :
    p.relatives.Perm (inLane .relative p.files ++ (if p.inputOnly then [] else p.got)) := by
  cases i : p.inputOnly <;> cases g : p.gotFirst <;>
    simp [Pool.relatives,Mir.relativeRuns,i,g]
  exact List.perm_append_comm

def Pool.symbolic (p : Pool) :=
  (if p.inputOnly then [] else p.imports ++ p.tls ++ p.authGot) ++
  inLane .symbolic p.files ++ inLane .tp p.files ++ p.authData ++ inLane .irelative p.files ++
  (if p.inputOnly then [] else p.ifuncs ++ p.authResolvers) ++ p.authDataResolvers

def Pool.records (p : Pool) := p.relatives ++ p.symbolic

theorem reservation (a : Arch) (start count : Nat) (p : Pool) :
    let step := (layout a).step
    checkEnd start count step (start+p.relatives.length*step) = none ↔
      count = p.relatives.length ∧ start+count*step < 2^64 := by
  have pos : 0 < (layout a).step := by cases a <;> decide
  dsimp only [checkEnd]
  have eq : p.relatives.length*(layout a).step = count*(layout a).step ↔
      count = p.relatives.length := by rw [Nat.mul_right_cancel_iff pos,eq_comm]
  split <;> simp_all <;> try omega
  split <;> simp_all <;> try omega

theorem execution (a : Arch) (p : Pool) (start cap : Nat)
    (fit : ∀ r ∈ p.records, Fits (layout a).t r)
    (room : start+(layout a).step*p.records.length ≤ cap) (host : cap < 2^64) :
    Wire.run a cap start p.records =
      ⟨Wire.stores a start p.records,start+(layout a).step*p.records.length,none⟩ :=
  complete _ _ _ _ fit room host

theorem published (a : Arch) (p : Pool) (m : Mode) (syms : Symbols)
    (o : Image) (tab : Span)
    (fit : ∀ r ∈ p.records, Typed r ∧ Fits (layout a).t r)
    (arch : o.hdr.arch = (layout a).t)
    (file : read (Elf.bytes o.src.bytes) tab.base (data a (reorder a m syms p.records)).length =
      data a (reorder a m syms p.records))
    (physical : span o.src o.hdr false = .ok tab)
    (size : tab.size = p.records.length * (layout a).step)
    (qs : List Parity.Request) (accept : Parity.requests o false = .ok qs) :
    let ys := reorder a m syms p.records
    ys.Perm p.records ∧ qs.length = p.records.length ∧ ∀ i r, ys[i]? = some r →
      ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧ Decoded (layout a).t r q := by
  have perm := preserved a m syms p.records
  obtain ⟨n,h⟩ := table a o tab false (reorder a m syms p.records)
    (fun r hr => fit r (perm.mem_iff.mp hr)) arch file physical
    (by rw [perm.length_eq]; exact size) qs accept
  exact ⟨perm,n.trans perm.length_eq,h⟩


theorem staged_order (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record)
    (fit : ∀ r ∈ xs, Typed r ∧ Fits (layout a).t r) (on : enabled m) :
    let stagedKey := fun r => (fromStage a m syms (staged a r)).getD (0,0,0)
    arranged stagedKey xs = reorder a m syms xs := by
  let sk := fun r => (fromStage a m syms (staged a r)).getD (0,0,0)
  have eq : ∀ r ∈ xs, sk r = key a m syms r := by
    intro r hr
    simp [sk,staged_key a m syms r (fit r hr).1 (fit r hr).2]
  have bound : ∀ r ∈ xs, (sk r).1 < 4 := by
    intro r hr; rw [eq _ hr]; exact four ..
  have left : (arranged sk xs).Perm xs :=
    permutation _ _ _ (fun _ => List.mergeSort_perm _ _) bound
  apply canonical _ (key a m syms) (left.trans (preserved a m syms xs).symm)
    _ (ordered _ _ _ _ on)
  · intro k
    rw [ties]
    have adjust (ys : List Record) (h : ys.Perm xs) :
        ys.filter (fun r => key a m syms r == k) = ys.filter (fun r => sk r == k) := by
      exact List.filter_congr (fun x hx => by rw [eq x (h.mem_iff.mp hx)])
    rw [adjust _ left,adjust _ (List.Perm.refl _)]
    exact stable _ _ bound k
  · apply (sorted xs sk).imp_of_mem
    intro x y hx hy h
    simpa [compareBy,eq _ (left.mem_iff.mp hx),eq _ (left.mem_iff.mp hy)] using h

theorem bypass (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record)
    (asc : xs.Pairwise (fun x y => compareBy (key a m syms) x y)) :
    reorder a m syms xs = xs := by
  unfold reorder
  split
  · exact early_exit _ _ (fun r _ => four ..) asc
  · rfl

theorem partition_only (a : Arch) (m : Mode) (syms : Symbols) (xs : List Record)
    (on : enabled m) (flat : lldSort m = false ∨ m.combine = false) :
    reorder a m syms xs = partition (fun r => (key a m syms r).1) xs 4 := by
  rw [reorder,ite_eq_left on]
  apply no_secondary
  intro r
  rcases flat with h|h
  · simp [key,keyFields,Mir.rest,h]
  · cases e : lldSort m <;> simp [key,keyFields,Mir.rest,h,e]

private def laneNo : Lane × Record → Nat
  | (.relative,_) => 0
  | (.symbolic,_) => 1
  | (.tp,_) => 2
  | (.irelative,_) => 3

theorem files_complete (files : Runs) :
    (inLane .relative files ++ inLane .symbolic files ++ inLane .tp files ++
      inLane .irelative files).Perm (files.flatten.map Prod.snd) := by
  have h := (permutation laneNo files.flatten id (fun _ => .refl _) (n := 4)
    (by rintro ⟨k,r⟩ _; cases k <;> simp [laneNo])).map Prod.snd
  have eq (k : Lane) (c : Nat) (hc : ∀ r, (laneNo r == c) = (r.1 == k)) :
      (bucket laneNo files.flatten c).map Prod.snd = inLane k files := by
    rw [file_order]; exact congrArg _ (List.filter_congr fun r _ => hc r)
  simp only [ranges,id,List.nil_append,List.map_append,
    eq .relative 0 (by rintro ⟨k,r⟩; cases k <;> rfl),
    eq .symbolic 1 (by rintro ⟨k,r⟩; cases k <;> rfl),
    eq .tp 2 (by rintro ⟨k,r⟩; cases k <;> rfl),
    eq .irelative 3 (by rintro ⟨k,r⟩; cases k <;> rfl)] at h
  exact h

def Pool.additional (p : Pool) :=
  (if p.inputOnly then [] else p.got ++ p.imports ++ p.tls ++ p.authGot) ++ p.authData ++
  (if p.inputOnly then [] else p.ifuncs ++ p.authResolvers) ++ p.authDataResolvers

private theorem interleaved {α : Type} (a b c d e f g : List α) :
    (a ++ b ++ c ++ d ++ e ++ f ++ g).Perm ((a ++ c ++ d ++ f) ++ (b ++ e ++ g)) := by
  have h := (List.perm_append_comm (l₁ := b) (l₂ := c ++ d)).append_right (e ++ f ++ g)
  have j := (List.perm_append_comm (l₁ := b ++ e) (l₂ := f)).append_right g
  apply List.Perm.trans (l₂ := a ++ ((c ++ d ++ b) ++ (e ++ f ++ g)))
  · simpa [List.append_assoc] using h.append_left a
  · simpa [List.append_assoc] using (j.append_left (a ++ c ++ d))

/-- Every per-file row and global-pool record reaches the sorted output
with its original multiplicity, for either input-claim policy. -/
theorem exact_pool (a : Arch) (p : Pool) (m : Mode) (syms : Symbols) :
    (reorder a m syms p.records).Perm (p.files.flatten.map Prod.snd ++ p.additional) := by
  refine (preserved ..).trans (List.Perm.trans ?_ ((files_complete p.files).append_right _))
  refine ((relative_contents p).append_right p.symbolic).trans ?_
  have h := interleaved (inLane .relative p.files)
    (if p.inputOnly then [] else p.got ++ p.imports ++ p.tls ++ p.authGot)
    (inLane .symbolic p.files) (inLane .tp p.files) p.authData (inLane .irelative p.files)
    ((if p.inputOnly then [] else p.ifuncs ++ p.authResolvers) ++ p.authDataResolvers)
  cases b : p.inputOnly <;> simpa [Pool.additional,Pool.symbolic,b,List.append_assoc] using h


/-- Under the lane contract the reservation is the exact prefix, even
when the LLD path permutes that prefix by offset. -/
theorem count_prefix (a : Arch) (p : Pool) (m : Mode) (syms : Symbols)
    (rels : ∀ r ∈ p.relatives, (key a m syms r).1 = 0)
    (others : ∀ r ∈ p.symbolic, (key a m syms r).1 ≠ 0)
    (start count : Nat)
    (endOk : checkEnd start count (layout a).step
      (start+p.relatives.length*(layout a).step) = none) :
    let out := reorder a m syms p.records
    let test := fun r => (key a m syms r).1 == 0
    out.take count = out.filter test ∧
    out.drop count = out.filter (fun r => !test r) := by
  let test := fun r => (key a m syms r).1 == 0
  let out := reorder a m syms p.records
  have rel : p.relatives.filter test = p.relatives :=
    List.filter_eq_self.mpr (fun r hr => beq_iff_eq.mpr (rels r hr))
  have sym : p.symbolic.filter test = [] :=
    List.filter_eq_nil_iff.mpr (fun r hr eq => others r hr (eq_of_beq eq))
  have same := ((reservation a start count p).mp endOk).1
  have size : (out.filter test).length = count := by
    rw [((preserved a m syms p.records).filter test).length_eq,Pool.records,
      List.filter_append,rel,sym,List.append_nil,same]
  have split : out = out.filter test ++ out.filter (fun r => !test r) := by
    by_cases h : enabled m
    · exact (relative_run a m syms p.records h).1
    · have no : p.relatives.filter (fun r => !test r) = [] :=
        List.filter_eq_nil_iff.mpr (fun r hr => by simp [test,rels r hr])
      have yes : p.symbolic.filter (fun r => !test r) = p.symbolic :=
        List.filter_eq_self.mpr (fun r hr => by simp [test,others r hr])
      simp only [out,reorder,ite_eq_right h,Pool.records,List.filter_append,rel,sym,no,yes,
        List.nil_append,List.append_nil]
  have lift := congrArg (fun x : List Record => (x.take count,x.drop count)) split
  rw [List.take_left' size,List.drop_left' size] at lift
  exact Prod.mk.inj lift

theorem staged_file (a : Arch) (p : Pool) (m : Mode) (syms : Symbols) (on : enabled m)
    (o : Image) (tab : Span)
    (fit : ∀ r ∈ p.records, Typed r ∧ Fits (layout a).t r)
    (arch : o.hdr.arch = (layout a).t)
    (file : let sk := fun r => (fromStage a m syms (staged a r)).getD (0,0,0)
            let encoded := data a (arranged sk p.records)
            read (Elf.bytes o.src.bytes) tab.base encoded.length = encoded)
    (physical : span o.src o.hdr false = .ok tab)
    (size : tab.size = p.records.length * (layout a).step)
    (qs : List Parity.Request) (accept : Parity.requests o false = .ok qs) :
    let ys := reorder a m syms p.records
    ys.Perm (p.files.flatten.map Prod.snd ++ p.additional) ∧
    qs.length = p.records.length ∧ ∀ i r, ys[i]? = some r →
      ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧ Decoded (layout a).t r q := by
  dsimp only at file
  rw [staged_order a m syms p.records fit on] at file
  exact ⟨exact_pool a p m syms,
    (published a p m syms o tab fit arch file physical size qs accept).2⟩

end Relr.Dynamic.Order
