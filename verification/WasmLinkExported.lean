import WasmLinkStages

/-! When an export of a finished module is what the inputs mean by its name, for each kind of thing. These are the cases
of `Exports`, told from what a linker knows of a name: what it refers to (`Link.exported`) and which number that got. -/
namespace WasmLink.Meaning
open CoreLink

variable {l : Link} {m : Module} {im : Image} {name : String} {n : Nat} {wraps : Bool}

/-- What `Exports` asks of an export that an input or the linker has a definition for. -/
def Meant (l : Link) (m : Module) (im : Image) (wraps : Bool) (e : Export) : Prop :=
  ∃ c ∈ l.exportClaims wraps e, c.Holds m im 32 e.index

theorem meant_of {r : Referent} {c : Claim} {space : Space} (refers : r ∈ l.exported name)
    (claim : l.exportClaim wraps space r = some c) (holds : c.Holds m im 32 n) : Meant l m im wraps ⟨name, space, n⟩ :=
  ⟨c, List.mem_filterMap.mpr ⟨r, refers, claim⟩, holds⟩

private theorem numbered {t : Thing} (h : im.at t = some n) (small : n < 2^32) : (Claim.thing t 0).Holds m im 32 n :=
  ⟨n, h, by omega⟩

/-- A function, or the one that runs constructors around it. -/
theorem meant_func {f i offset : Nat} (refers : .thing (.func f i) offset ∈ l.exported name)
    (h : im.at (if wraps then .command (.func f i) else .func f i) = some n) (small : n < 2^32) :
    Meant l m im wraps ⟨name, .func, n⟩ :=
  meant_of refers rfl (by cases wraps <;> exact numbered h small)

theorem meant_global {f i offset : Nat} (refers : .thing (.global f i) offset ∈ l.exported name)
    (h : im.at (.global f i) = some n) (small : n < 2^32) : Meant l m im wraps ⟨name, .global, n⟩ :=
  meant_of refers rfl (numbered h small)

theorem meant_table {f i offset : Nat} (refers : .thing (.table f i) offset ∈ l.exported name)
    (h : im.at (.table f i) = some n) (small : n < 2^32) : Meant l m im wraps ⟨name, .table, n⟩ :=
  meant_of refers rfl (numbered h small)

theorem meant_tag {f i offset : Nat} (refers : .thing (.tag f i) offset ∈ l.exported name)
    (h : im.at (.tag f i) = some n) (small : n < 2^32) : Meant l m im wraps ⟨name, .tag, n⟩ :=
  meant_of refers rfl (numbered h small)

/-- The export of data is a constant with its address. -/
theorem meant_data {f s p offset a : Nat} (refers : .thing (.data f s p) offset ∈ l.exported name)
    (h : im.at (.data f s p) = some a) (own : l.threadLocal (.data f s p) = false) (starts : StartsAt m n (a+offset) false) :
    Meant l m im wraps ⟨name, .global, n⟩ :=
  meant_of (c := .pointer (.data f s p) offset) refers (by simp [Link.exportClaim, own]) ⟨a, h, starts⟩

/-- A thread-local's is its place in each thread's block. -/
theorem meant_thread {f s p offset a : Nat} (refers : .thing (.data f s p) offset ∈ l.exported name)
    (h : im.at (.data f s p) = some a) (own : l.threadLocal (.data f s p) = true) (low : im.threadBase ≤ a+offset)
    (starts : StartsAt m n (a+offset-im.threadBase) false) : Meant l m im wraps ⟨name, .global, n⟩ :=
  meant_of (c := .threadOffset (.data f s p) offset) refers (by simp [Link.exportClaim, own]) ⟨a, h, low, starts⟩

theorem StartsAt.holds {a : Nat} {mutable : Bool} (h : StartsAt m n a mutable) : (startup m).global? m n = some ⟨.fixed, a⟩ →
    HoldsAddress m n ⟨.fixed, a⟩ := fun runs => by
  obtain ⟨g, hg, type, _⟩ := h
  exact ⟨runs, g, hg, by rw [type]⟩

/-- An address that a file gives as a number. -/
theorem meant_number {a : Nat} (refers : .number a ∈ l.exported name) (starts : HoldsAddress m n ⟨.fixed, a⟩) :
    Meant l m im wraps ⟨name, .global, n⟩ :=
  meant_of refers rfl starts

/-! ## The linker's own -/

/-- A name that only the linker defines. -/
theorem made_exported {kind : SymbolKind} (none_ : l.chosen[name]? = none) (makes : l.makes kind name = true)
    (known : kind ∈ [SymbolKind.func, .global, .data, .table]) : .thing (.made name) 0 ∈ l.exported name := by
  have absent : l.chosen.contains name = false := by simpa using none_
  simp only [Link.exported, List.mem_append]
  refine .inr ?_
  rw [absent]
  exact List.mem_filterMap.mpr ⟨kind, known, by simp [makes]⟩

theorem meant_made_func (refers : .thing (.made name) 0 ∈ l.exported name) (is : isMade l.options .func name = true)
    (h : im.at (.made name) = some n) (small : n < 2^32) : Meant l m im wraps ⟨name, .func, n⟩ :=
  meant_of refers (by simp only [Link.exportClaim, is]; rfl) (numbered h small)

theorem meant_made_global (refers : .thing (.made name) 0 ∈ l.exported name) (is : isMade l.options .global name = true)
    (h : im.at (.made name) = some n) (small : n < 2^32) : Meant l m im wraps ⟨name, .global, n⟩ :=
  meant_of refers (by simp only [Link.exportClaim, is]; rfl) (numbered h small)

theorem meant_made_table (refers : .thing (.made name) 0 ∈ l.exported name) (is : isMade l.options .table name = true)
    (h : im.at (.made name) = some n) (small : n < 2^32) : Meant l m im wraps ⟨name, .table, n⟩ :=
  meant_of refers (by simp only [Link.exportClaim, is]; rfl) (numbered h small)

theorem meant_made_data {a : Nat} (refers : .thing (.made name) 0 ∈ l.exported name) (not : isMade l.options .global name = false)
    (is : isMade l.options .data name = true) (h : im.at (.made name) = some a) (starts : StartsAt m n a false) :
    Meant l m im wraps ⟨name, .global, n⟩ :=
  meant_of (c := .pointer (.made name) 0) refers (by simp [Link.exportClaim, not, is]) ⟨a, h, starts⟩

end WasmLink.Meaning
