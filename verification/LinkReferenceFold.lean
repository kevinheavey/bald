import LinkReferenceCommon
import RelrParsedDual

/-! A streaming invariant for the Rust symbol selector. The reference
collects COMMON requests after extraction. Here the same information is
available for every prefix of the raw declarations of one name. -/
namespace LinkReference.Selector
open LinkObjects LinkResolve Relr.Elf
set_option maxRecDepth 4096

structure Summary where
  ordinary : Binding
  seen : Bool
  size : Nat
  alignment : Nat

def rows (ds : List Defn) (k : Nat) := ds.filter fun d => d.key == k

def summary (ds : List Defn) (k : Nat) : Summary :=
  let rs := requests ds k
  ⟨spec (rows (ordinaryDefs ds) k), !rs.isEmpty,
    (rs.map Defn.size).foldl max 0, (rs.map Defn.value).foldl max 0⟩

def Summary.add (s : Summary) (d : Defn) : Summary :=
  if d.common.isSome then
    ⟨s.ordinary,true,max s.size d.size,max s.alignment d.value⟩
  else {s with ordinary := LinkResolve.bind s.ordinary d}

/-- COMMON outranks a weak winner and loses to an ordinary strong one. -/
def Summary.pending (s : Summary) : Bool :=
  s.seen && s.ordinary.winner.all Defn.weak

def Summary.storage (s : Summary) (k : Nat) : Defn :=
  Common.defn ⟨k,[],s.size,s.alignment,false⟩

def Summary.effective (s : Summary) (k : Nat) : Binding :=
  if s.pending then ⟨some (s.storage k),s.ordinary.collision⟩ else s.ordinary

variable {ds : List Defn} {d : Defn} {k : Nat}

theorem append (ds : List Defn) (k : Nat) (d : Defn) :
    summary (ds ++ [d]) k =
      if d.key = k then (summary ds k).add d else summary ds k := by
  by_cases key : d.key = k <;> cases common : d.common <;>
    simp [summary,Summary.add,rows,ordinaryDefs,requests,key,common,List.foldl_append,spec_step]

private theorem weak_iff :
    (spec ds).winner.all Defn.weak ↔ strong ds = [] := by
  unfold spec
  cases eq : strong ds with
  | nil =>
    cases ds with
    | nil => simp
    | cons x xs =>
      have weak : x.weak = true := by cases h : x.weak <;> simp_all [strong]
      simp [weak]
  | cons x xs =>
    have m : x ∈ strong ds := by simp [eq]
    have hard : x.weak = false := by simpa using (List.mem_filter.mp m).2
    simp [hard]

private theorem unopposed :
    strong (rows (ordinaryDefs ds) k) = [] ↔ ¬Superseded ds k := by
  simp [Superseded,strong,rows,ordinaryDefs,List.filter_eq_nil_iff]
  grind

theorem pending_iff :
    (summary ds k).pending ↔ requests ds k ≠ [] ∧ ¬Superseded ds k := by
  simp only [Summary.pending,summary,Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff,
    weak_iff,unopposed]

theorem allocation :
    (summary ds k).pending ↔ ∃ c ∈ allocations ds, c.key = k := by
  rw [pending_iff]
  constructor
  · rintro ⟨nonempty,free⟩
    obtain ⟨d,m⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨mem,yes,eq⟩ := requests_iff.mp m
    obtain ⟨name,someName⟩ := Option.ne_none_iff_exists'.mp yes
    exact ⟨aggregate ds k name,allocation_iff.mpr ⟨⟨d,mem,eq,someName⟩,free,rfl⟩,rfl⟩
  rintro ⟨c,mem,rfl⟩
  obtain ⟨⟨d,m,key,yes⟩,free,_⟩ := allocation_iff.mp mem
  exact ⟨List.ne_nil_of_mem (requests_iff.mpr ⟨m,by simp [yes],key⟩),free⟩

theorem storage {c : Common} (m : c ∈ allocations ds) :
    c.defn = (summary ds c.key).storage c.key ∧ c.alignment = (summary ds c.key).alignment := by
  obtain ⟨_,_,eq⟩ := allocation_iff.mp m
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem effective (i : Input) (sound : Sound i) (k : Nat) :
    (summary (unmasked i) k).effective k = spec (candidates i k) := by
  let ds := unmasked i
  have parts : candidates i k =
      rows (ordinaryDefs ds) k ++ rows ((allocations ds).map Common.defn) k := by
    simp [candidates,surviving,normalizeDefs,rows,ds]
  have final (x : Defn) (mem : x ∈ rows ((allocations ds).map Common.defn) k) :
      (summary ds k).pending ∧ x = (summary ds k).storage k := by
    obtain ⟨m,e⟩ := List.mem_filter.mp mem
    obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
    have key : c.key = k := beq_iff_eq.mp e
    rw [← key]
    exact ⟨allocation.mpr ⟨c,h,rfl⟩,(storage h).1⟩
  have unique := sound.1 k
  rw [parts] at unique ⊢
  cases eq : rows ((allocations ds).map Common.defn) k with
  | nil =>
    have no : ¬(summary ds k).pending := by
      intro yes
      obtain ⟨c,m,e⟩ := allocation.mp yes
      have h : c.defn ∈ rows ((allocations ds).map Common.defn) k :=
        List.mem_filter.mpr ⟨List.mem_map_of_mem m,beq_iff_eq.mpr e⟩
      rw [eq] at h
      contradiction
    rw [List.append_nil,Summary.effective,ite_eq_right no]
    rfl
  | cons x xs =>
    obtain ⟨yes,hx⟩ := final x (by simp [eq])
    have only : xs = [] := by
      cases xs with
      | nil => rfl
      | cons y ys =>
        obtain ⟨_,hy⟩ := final y (by simp [eq])
        rw [eq] at unique
        simp [strong,hx,hy,Summary.storage,Common.defn,Defn.weak] at unique
        omega
    rw [only,hx,spec_step,Summary.effective,ite_eq_left yes]
    change _ = LinkResolve.bind (summary ds k).ordinary _
    have h := (Bool.and_eq_true _ _).mp yes |>.2
    change (summary ds k).ordinary.winner.all Defn.weak = true at h
    cases e : (summary ds k).ordinary.winner <;>
      simp [LinkResolve.bind,e,Summary.storage,Common.defn,Defn.weak] at h ⊢
    · exact ⟨rfl,rfl⟩
    rw [ite_eq_left h]

variable {r : Request} {j : Job}

theorem representable (ok : prepare r = .ok j)
    (m : d ∈ requests (unmasked j.source.input) k) :
    d.size < 2^64 ∧ d.value ∣ maxAlignment ∧ d.kind = 1 := by
  obtain ⟨_,_,inputs⟩ := input_declarations ok
  obtain ⟨mem,yes,_⟩ := requests_iff.mp m
  obtain ⟨_,someName⟩ := Option.ne_none_iff_exists'.mp yes
  obtain ⟨_,b,_,i,sym,_,_,raw,pos,tag,_,_,_,align,rfl,_⟩ := inputs.request mem someName
  obtain ⟨st,_,_,_,_,_,_,table,_⟩ := raw.symbol pos
  refine ⟨?_,Nat.dvd_of_mod_eq_zero align,by simp [fromSymbol,tag]⟩
  change sym.size < _
  rw [table.2.2.2.2.2.2]
  exact (Metadata.number_octets b (st.start + i * 24 + 16) 8).1

def Fits (d : Defn) := d.common ≠ none → d.size < 2^64 ∧ d.value ∣ maxAlignment ∧ d.kind = 1

theorem inputs (ok : prepare r = .ok j) {k : Nat} :
    ∀ d ∈ rows (unmasked j.source.input) k, Fits d := by
  intro d m yes
  obtain ⟨mem,key⟩ := List.mem_filter.mp m
  exact representable (k := k) ok (requests_iff.mpr ⟨mem,yes,beq_iff_eq.mp key⟩)

theorem fits (fit : ∀ d ∈ rows ds k, Fits d) :
    (summary ds k).size < 2^64 ∧ (summary ds k).alignment < 2^64 := by
  cases eq : requests ds k with
  | nil => simp [summary,eq]
  | cons d rest =>
    have yes := List.ne_nil_of_mem (show d ∈ requests ds k by simp [eq])
    obtain ⟨x,m,s⟩ := (greatest yes Defn.size).1
    obtain ⟨y,n,a⟩ := (greatest yes Defn.value).1
    obtain ⟨mx,xc,kx⟩ := requests_iff.mp m
    obtain ⟨my,yc,ky⟩ := requests_iff.mp n
    have sz := (fit x (List.mem_filter.mpr ⟨mx,by simp [kx]⟩) xc).1
    have al := (fit y (List.mem_filter.mpr ⟨my,by simp [ky]⟩) yc).2.1
    have bound := Nat.le_of_dvd (by decide : 0 < maxAlignment) al
    unfold maxAlignment at bound
    simp only [summary,← s,← a]
    omega

/-- The first COMMON or non-weak ordinary definition decides whether
the section cache is cleared. A later strong definition can displace
a COMMON winner but cannot undo that earlier write. -/
def decisive (d : Defn) := d.common.isSome || !d.weak

def installed (ds : List Defn) (k : Nat) :=
  ((rows ds k).find? decisive).any fun d => d.common.isSome

def Summary.free (s : Summary) :=
  !s.seen && s.ordinary.winner.all Defn.weak

theorem free_iff : (summary ds k).free ↔ (rows ds k).find? decisive = none := by
  simp only [Summary.free,summary,Bool.and_eq_true,Bool.not_not,weak_iff,unopposed]
  simp [rows,decisive,Superseded,requests,List.filter_eq_nil_iff,List.find?_eq_none,Option.isSome_iff_ne_none]
  grind

theorem uninstalled (h : (summary ds k).free) :
    installed ds k = false ∧ (summary ds k).size = 0 ∧ (summary ds k).alignment = 0 := by
  have no := (Bool.and_eq_true _ _).mp h |>.1
  have empty : requests ds k = [] := by simpa [summary] using no
  simp [installed,free_iff.mp h,summary,empty]

theorem append_installed (ds : List Defn) (k : Nat) (d : Defn) :
    installed (ds ++ [d]) k =
      if d.key = k ∧ (summary ds k).free ∧ d.common.isSome then true else installed ds k := by
  have more : rows (ds ++ [d]) k = rows ds k ++ rows [d] k := by simp [rows]
  simp only [installed,more,List.find?_append,free_iff]
  cases old : (rows ds k).find? decisive with
  | some x => simp
  | none =>
    by_cases key : d.key = k <;> cases common : d.common <;> cases weak : d.weak <;>
      simp [rows,key,common,decisive,weak]

end LinkReference.Selector
