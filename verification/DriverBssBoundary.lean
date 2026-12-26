import DriverBssEdges
import DriverMemoryImage
import SystemLinkMeaningOwn

/-! One stored output followed immediately by a single ordinary BSS atom.
Padding between the outputs would put __bss_start before the atom. -/
namespace DriverBssBoundary
open SystemLink SystemLink.Meaning DriverBssEdges DriverMemoryImage

def placed (x : Image) (b : ByteArray) (f : File) : Case :=
  let p := Selection.ofPlan x.plan []
  ⟨p,ofLayout x p f.view b,f⟩

def names (x : Image) := x.plan.link.source.globals.toList.filterMap fun g =>
  match g.owner with
  | .layout _ => some g.name
  | _ => none

variable {x : Image} {b : ByteArray} {f : File} {d : Contribution} {s z : OutputSection}

/-- Repeated requests for a name all insert the same value. -/
theorem lookup (x : Image) (b : ByteArray) (f : File) (n : String) :
    (placed x b f).places.edge[n]? = if n ∈ names x then some (x.boundary n) else none := by
  let rows := x.plan.link.source.globals.toList.filterMap fun g =>
    match g.owner with
    | .layout _ => some (g.name,x.boundary g.name)
    | _ => none
  have eq : rows = (names x).map fun k => (k,x.boundary k) := by
    unfold rows names
    rw [List.map_filterMap]
    congr 1
    funext g
    cases g.owner <;> rfl
  change (Std.HashMap.ofList rows)[n]? = _
  rw [eq,Std.HashMap.ofList_equiv_foldl.getElem?_eq,List.foldl_map]
  suffices ∀ (ks : List String) (m : Std.HashMap String Nat),
      (ks.foldl (fun t k => t.insert k (x.boundary k)) m)[n]? =
        if n ∈ ks then some (x.boundary n) else m[n]? by
    simpa using this (names x) {}
  intro ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    intro m
    rw [List.foldl_cons,ih,Std.HashMap.getElem?_insert]
    by_cases h : n = k <;> simp [h,Ne.symm]

structure Shape (x : Image) (d : Contribution) (s z : OutputSection) : Prop where
  atom : ∃ i, x.plan.atoms = #[⟨i,d⟩]
  addresses : x.layout.atoms = #[z.addr]
  outputs : x.layout.sections = #[s,z]
  first : x.layout.base ≤ s.addr
  stored : s.zero = false
  adjacent : s.addr+s.size = z.addr
  piece : (0,0) ∈ z.pieces
  zero : z.zero = true
  ordinary : z.tls = false
  size : z.size = d.size
  name : d.name = ".bss"
  kind : d.kind = 8
  flags : d.flags = 3
  positive : 0 < d.size
  aligned : z.addr % d.align = 0
  aliases : ∀ n, n ∈ names x ↔ splitName n ∨ endName n
  free : x.layout.defined = {}
  static : x.plan.options.static = true
  empty : x.layout.parts[".rela.plt"]? = none

theorem Shape.placement (h : Shape x d s z) (b : ByteArray) (f : File) :
    Placement (placed x b f) d z.addr := by
  obtain ⟨i,atoms⟩ := h.atom
  refine ⟨⟨i,atoms,?_⟩,h.name,h.kind,h.flags,h.positive,h.aligned⟩
  simp [placed,ofLayout,atoms,h.addresses,Frames.named,h.name]

theorem Shape.packed (h : Shape x d s z) (b : ByteArray) (f : File) :
    Packed (placed x b f) x.layout := by
  obtain ⟨present,data,_⟩ := (h.placement b f).facts
  constructor
  · intro i a mem _ _
    simp [present] at mem
    obtain ⟨rfl,rfl⟩ := mem
    refine ⟨z,by simp [h.outputs],0,?_⟩
    rw [data]
    exact ⟨h.piece,rfl,by simp [h.size],by simp [h.zero,Contribution.zero,h.kind],
      by simp [h.ordinary,Contribution.tls,h.flags]⟩
  · have ss : s.solid = true := by simp [OutputSection.solid,h.stored]
    have zs : z.solid = true := by simp [OutputSection.solid,h.ordinary]
    simp [h.outputs,ss,zs]
    exact .cons h.first (by simp [h.stored]) (.cons (Nat.le_of_eq h.adjacent) (by simp) .nil)

theorem Shape.endpoints (h : Shape x d s z) :
    limit x.layout (!·.zero) = z.addr ∧ limit x.layout (·.solid) = z.addr+d.size := by
  have lo : x.layout.base ≤ z.addr := by have := h.first; have := h.adjacent; omega
  have zs : z.solid = true := by simp [OutputSection.solid,h.ordinary]
  constructor
  · apply Nat.le_antisymm
    · rw [limit_le]
      simp [lo,h.outputs,h.stored,h.zero,h.adjacent]
    · rw [← h.adjacent]
      exact member_le (s := s) (by simp [h.outputs]) (by simp [h.stored])
  · apply Nat.le_antisymm
    · rw [limit_le]
      simp [h.outputs,h.size,h.adjacent,Nat.le_trans lo (Nat.le_add_right z.addr d.size)]
    · rw [← h.size]
      exact member_le (s := z) (by simp [h.outputs]) zs

theorem Shape.symbols (h : Shape x d s z) (b : ByteArray) (f : File) (n : String)
    (alias : splitName n ∨ endName n) :
    (placed x b f).places.edge[n]? = some (x.boundary n) ∧
    x.boundary n = (if n = "_end" ∨ n = "end" then z.addr+d.size else z.addr) := by
  refine ⟨by rw [lookup,ite_eq_left ((h.aliases n).2 alias)],?_⟩
  rcases alias with (rfl|rfl|rfl)|(rfl|rfl)
  all_goals simp only [Image.boundary,h.free,Std.HashMap.getElem?_empty]
  all_goals first | exact h.endpoints.1 | exact h.endpoints.2

theorem Shape.edges (h : Shape x d s z) (b : ByteArray) (f : File) :
    (placed x b f).edges = true := by
  apply image_edges x (h.packed b f)
  intro n a ha
  rw [lookup] at ha
  split at ha
  · rename_i mem
    exact ⟨(h.aliases n).1 mem,by simp [h.free],(Option.some.inj ha).symm⟩
  · contradiction

theorem Shape.startup (h : Shape x d s z) : x.startup = some (0,0) := by
  simp only [Image.startup,h.static,ite_true,Image.boundary,h.free,Std.HashMap.getElem?_empty]
  simp [Layout.stop,Layout.addr,Layout.size,h.empty]

def Memory (b : ByteArray) (c : Case) (lo hi : Nat) : Prop :=
  c.sections = true ∧ c.guarded = true ∧ c.applied = true ∧
  (c.fillable && c.bindable && c.counted && c.answerable) = true ∧
  ∀ a, lo ≤ a → a < hi → Short.access b a = 6 ∧
    Relr.Mapping.offsetOf c.view.segments a = none ∧
    (Short.Image.fixed b (Short.choicesOf c.view)).memory a = some (.byte 0)

/-- Both lookups and every byte between them belong to the same opened file. -/
theorem boundary (h : Shape x d s z) (opened : File.open b x.startup = .ok f)
    (loads : Short.Loads false b) {r : Short.Header} (load : r ∈ Short.loads b)
    (rw : r.flags = 6) (lo : r.address+r.stored ≤ z.addr)
    (hi : z.addr+z.size ≤ r.address+r.size)
    (allowed : Permitted b x.plan.options.relro z.addr z.size) :
    let c := placed x b f
    c.present = [(0,z.addr)] ∧ c.data 0 = d ∧ c.edges = true ∧
    c.places.edge["__bss_start"]? = some z.addr ∧
    c.places.edge["_end"]? = some (z.addr+d.size) ∧
    Memory b c (x.boundary "__bss_start") (x.boundary "_end") := by
  have p := h.placement b f
  obtain ⟨start,first⟩ := h.symbols b f "__bss_start" (.inl (.inr (.inr rfl)))
  obtain ⟨stop,last⟩ := h.symbols b f "_end" (.inr (.inl rfl))
  simp at first last
  rw [h.size] at hi allowed
  obtain ⟨sections,guarded,applied,words,bytes⟩ :=
    DriverMemoryImage.image (c := placed x b f) (start := 0) opened h.startup loads p load rw lo hi allowed
  refine ⟨p.facts.1,p.facts.2.1,h.edges b f,by rwa [first] at start,by rwa [last] at stop,?_⟩
  rw [first,last]
  refine ⟨sections,guarded,applied,words,?_⟩
  intro a lower upper
  have atByte := bytes (a-z.addr) (by omega)
  rwa [Nat.add_sub_of_le lower] at atByte

#print axioms lookup
#print axioms Shape.placement
#print axioms Shape.packed
#print axioms Shape.endpoints
#print axioms Shape.symbols
#print axioms Shape.edges
#print axioms Shape.startup
#print axioms boundary
end DriverBssBoundary
