import MachoLinkTablesTrie

/-! What an image exports, in the trie. Addresses count from the start of
the image, whose address is `base`. -/
namespace MachoLink.Tables
open CoreLink

namespace Trie

/-- EXPORT_SYMBOL_FLAGS_*: the kind in the low two bits, then WEAK_DEFINITION,
then REEXPORT or STUB_AND_RESOLVER. -/
def exportFlags (kind : Nat) (weak : Bool) (form : Nat) : Nat := kind+4*weak.toNat+8*form

/-- The name that a library exports. An empty one stands for the same name. -/
def nameThere (here there : String) : Result (List UInt8) :=
  if there = here then .ok [] else do
    let l ← nameBytes there
    require (l ≠ []) s!"{here} is exported from an empty name"
    return l

def exportBytes (base : Nat) (e : Export) : Result (List UInt8) :=
  let flags := fun kind form => uleb (exportFlags kind e.weak form)
  match e.target with
  | .regular a => do return flags 0 0 ++ uleb (← offset base a)
  | .threadLocal a => do return flags 1 0 ++ uleb (← offset base a)
  | .absolute v => do
    require (v < 2^64) s!"the value of {e.name} exceeds 64 bits"
    return flags 2 0 ++ uleb v
  | .reexport lib name thread => do
    require (lib+1 < 2^64) "too many libraries"
    return flags thread.toNat 1 ++ (uleb (lib+1) ++ ((← nameThere e.name name) ++ [0]))
  | .resolver stub function => do
    return flags 0 2 ++ (uleb (← offset base stub) ++ uleb (← offset base function))

def exportPair (base : Nat) (e : Export) : Result (List UInt8 × List UInt8) := do
  return (← nameBytes e.name,← exportBytes base e)

def readTarget (base : Nat) (name : String) (b : ByteArray) (kind form p : Nat) : Result (ExportTarget × Nat) := do
  let (v,p) ← readUleb b p
  match form, kind with
  | 0, 0 => return (.regular (base+v),p)
  | 0, 1 => return (.threadLocal (base+v),p)
  | 0, 2 => return (.absolute v,p)
  | 1, 0 | 1, 1 =>
    require (v ≠ 0) s!"{name} is exported from no library"
    let (l,p) ← readName b p
    return (.reexport (v-1) (if l = [] then name else spelled l) (kind == 1),p)
  | 2, 0 =>
    let (f,p) ← readUleb b p
    return (.resolver (base+v) (base+f),p)
  | _, _ => .error s!"{name} is exported in an unknown way"

def readExport (base : Nat) : List UInt8 × ByteArray → Result Export
  | (path,b) => do
    let name := spelled path
    let (flags,p) ← readUleb b 0
    let (target,p) ← readTarget base name b (flags%4) (flags/8) p
    require (p = b.size) s!"the export of {name} has a wrong size"
    return ⟨name,target,flags/4%2 = 1⟩

end Trie

def writeExports (base : Nat) (exports : List Export) : Result ByteArray := do
  let pairs ← exports.mapM (Trie.exportPair base)
  let whole ← pairs.foldlM (fun f (n,v) => Trie.insert n v f) Trie.nil
  Trie.write whole.squeeze

/-- An image's exports, in the order of the trie. -/
def readExports (base : Nat) (b : ByteArray) : Result (List Export) := do
  (← Trie.read b).mapM (Trie.readExport base)

namespace Trie

theorem flags_back (kind form : Nat) (weak : Bool) (hk : kind < 4) (hf : form < 4) :
    exportFlags kind weak form < 2^64 ∧ exportFlags kind weak form%4 = kind ∧
      exportFlags kind weak form/8 = form ∧ decide (exportFlags kind weak form/4%2 = 1) = weak := by
  cases weak
  · simp only [exportFlags,Bool.toNat_false]
    exact ⟨by omega,by omega,by omega,decide_eq_false (by omega)⟩
  · simp only [exportFlags,Bool.toNat_true]
    exact ⟨by omega,by omega,by omega,decide_eq_true (by omega)⟩

theorem readExport_ok (path : List UInt8) (h : Holds (file l) 0 (uleb (exportFlags kind weak form) ++ m))
    (hk : kind < 4) (hf : form < 4)
    (target : readTarget base (spelled path) (file l) kind form (uleb (exportFlags kind weak form)).length =
      .ok (t,l.length)) :
    readExport base (path,file l) = .ok ⟨spelled path,t,weak⟩ := by
  have ⟨bound,k,f,w⟩ := flags_back kind form weak hk hf
  have first := readUleb_uleb (holds_append.mp h).1 bound
  rw [Nat.zero_add] at first
  simp only [readExport,first,bind_ok,pure_ok,require_ok,file_size,decide_eq_true_eq]
  exact ⟨_,rfl,_,by simpa only [k,f] using target,(),rfl,by rw [w]⟩

theorem export_back {e : Export} (h : exportPair base e = .ok (n,l)) :
    readExport base (n,file l) = .ok e := by
  simp only [exportPair,bind_ok,pure_ok,Prod.mk.injEq] at h
  obtain ⟨_,name,_,bytes,rfl,rfl⟩ := h
  have ⟨same_name,_⟩ := nameBytes_ok name
  obtain ⟨ename,target,weak⟩ := e
  simp only at same_name
  unfold exportBytes at bytes
  cases target with
  | regular a =>
    simp only [bind_ok,pure_ok] at bytes
    obtain ⟨o,ho,rfl⟩ := bytes
    have ⟨e,bound⟩ := offset_ok ho
    have whole := holds_file (uleb (exportFlags 0 weak 0) ++ uleb o)
    have v := readUleb_uleb (holds_append.mp whole).2 bound
    rw [Nat.zero_add] at v
    rw [readExport_ok _ whole (by omega) (by omega) (t := .regular (base+o)),e,same_name]
    simp [readTarget,v]
  | threadLocal a =>
    simp only [bind_ok,pure_ok] at bytes
    obtain ⟨o,ho,rfl⟩ := bytes
    have ⟨e,bound⟩ := offset_ok ho
    have whole := holds_file (uleb (exportFlags 1 weak 0) ++ uleb o)
    have v := readUleb_uleb (holds_append.mp whole).2 bound
    rw [Nat.zero_add] at v
    rw [readExport_ok _ whole (by omega) (by omega) (t := .threadLocal (base+o)),e,same_name]
    simp [readTarget,v]
  | absolute a =>
    simp only [bind_ok,pure_ok,require_ok,decide_eq_true_eq] at bytes
    obtain ⟨_,bound,rfl⟩ := bytes
    have whole := holds_file (uleb (exportFlags 2 weak 0) ++ uleb a)
    have v := readUleb_uleb (holds_append.mp whole).2 bound
    rw [Nat.zero_add] at v
    rw [readExport_ok _ whole (by omega) (by omega) (t := .absolute a),same_name]
    simp [readTarget,v]
  | reexport lib name' thread =>
    simp only [bind_ok,pure_ok,require_ok,decide_eq_true_eq] at bytes
    obtain ⟨_,bound,there,hthere,rfl⟩ := bytes
    have whole := holds_file (uleb (exportFlags thread.toNat weak 1) ++ (uleb (lib+1) ++ (there ++ [0])))
    have rest := (holds_append.mp whole).2
    rw [Nat.zero_add] at rest
    have v := readUleb_uleb (holds_append.mp rest).1 bound
    have known : (∀ c ∈ there, c ≠ 0) ∧ (if there = [] then ename else spelled there) = name' := by
      unfold nameThere at hthere
      split at hthere
      · next same => simp only [Except.ok.injEq] at hthere; subst hthere; simp [same]
      · simp only [bind_ok,pure_ok,require_ok,decide_eq_true_eq] at hthere
        obtain ⟨_,hl,_,ne,rfl⟩ := hthere
        have ⟨s,clean⟩ := nameBytes_ok hl
        exact ⟨clean,by simp [ne,s]⟩
    have s := readName_holds (before := []) (holds_append.mp rest).2 known.1
    rw [readExport_ok _ whole (by cases thread <;> decide) (by omega) (t := .reexport lib name' thread),same_name]
    cases thread <;> simp only [Bool.toNat_false,Bool.toNat_true,readTarget] at v s ⊢ <;>
      simp only [v,bind_ok,pure_ok,require_ok] <;>
      exact ⟨_,rfl,(),by simp,_,s,by simp [same_name,known.2]; omega⟩
  | resolver stub function =>
    simp only [bind_ok,pure_ok] at bytes
    obtain ⟨o,ho,f,hf,rfl⟩ := bytes
    have ⟨e,bound⟩ := offset_ok ho
    have ⟨e',bound'⟩ := offset_ok hf
    have whole := holds_file (uleb (exportFlags 0 weak 2) ++ (uleb o ++ uleb f))
    have rest := (holds_append.mp whole).2
    rw [Nat.zero_add] at rest
    have v := readUleb_uleb (holds_append.mp rest).1 bound
    have v' := readUleb_uleb (holds_append.mp rest).2 bound'
    rw [readExport_ok _ whole (by omega) (by omega) (t := .resolver (base+o) (base+f)),e,e',same_name]
    simp only [readTarget,v,bind_ok,pure_ok]
    exact ⟨_,rfl,_,v',by simp; omega⟩

theorem insertAll : ∀ {pairs : List (List UInt8 × List UInt8)} {f g},
    pairs.foldlM (fun f (n,v) => insert n v f) f = .ok g → (names [] g).Perm (names [] f ++ pairs)
  | [], f, g, h => by simp at h; simp [h]
  | (n,v) :: r, f, g, h => by
    simp only [List.foldlM_cons,bind_ok] at h
    obtain ⟨d,hd,h⟩ := h
    refine (insertAll h).trans ?_
    exact ((names_insert hd []).append_right r).trans List.perm_middle.symm

end Trie

/-- Reading a written trie gives back the exports. Only their order differs. -/
theorem readExports_write (h : writeExports base exports = .ok b) :
    ∃ found, readExports base b = .ok found ∧ found.Perm exports := by
  simp only [writeExports,bind_ok] at h
  obtain ⟨pairs,hp,f,hf,h⟩ := h
  have all := (Trie.insertAll hf).map fun x => (x.1,file x.2)
  simp only [Trie.names,List.nil_append] at all
  have read := Trie.read_write h
  rw [Trie.names_squeeze] at read
  simp only [readExports,read,bind_ok]
  have back : ∀ {e x}, (do let (n,l) ← Trie.exportPair base e; return (n,file l) : Result _) = .ok x →
      Trie.readExport base x = .ok e := by
    intro e x hx
    simp only [bind_ok,pure_ok] at hx
    obtain ⟨⟨n,l⟩,hx,rfl⟩ := hx
    exact Trie.export_back hx
  have files : exports.mapM (fun e => do let (n,l) ← Trie.exportPair base e; return (n,file l)) =
      .ok (pairs.map fun x => (x.1,file x.2)) := by
    clear hf all read h
    induction exports generalizing pairs with
    | nil => simp at hp; simp [← hp]
    | cons e r ih =>
      simp only [List.mapM_cons,bind_ok,pure_ok] at hp ⊢
      obtain ⟨x,hx,t,ht,rfl⟩ := hp
      exact ⟨_,⟨x,hx,rfl⟩,_,ih t ht,rfl⟩
  obtain ⟨r,hr,p⟩ := mapM_perm back files all
  exact ⟨r,⟨_,rfl,hr⟩,p⟩

end MachoLink.Tables
