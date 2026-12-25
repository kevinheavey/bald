import DsoClaim
import DsoFirst
import LibrarySupplier

/-! Which library gives a name its definition: Bald takes the first in its list that has one, and that is the first one of the reference, too. -/
open Aeneas Aeneas.Std Result
open bald_dynamic.bald_dso_definitions
open SystemLink (SharedFile Outlook)
open SystemLink.Stages (supplier_first)
namespace bald_dynamic
set_option maxRecDepth 4096
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Bald's record is about this symbol of the file, in each field that a later stage uses. -/
def Of (u : SharedObject (σ := σ)) (file : SharedFile) (d : DsoSym) (i : Nat) : Prop :=
  ∃ grows replaces align, u.enlarges_common d = ok grows ∧ u.displaces_common d = ok replaces ∧ u.copy_alignment d = ok align ∧
    (recorded d grows replaces align).is file file.symbols[i]! = true

/-- The record is the definition of a version of the file: an empty absolute symbol, whose name is its version, or that with the version behind an `@`.
The reference leaves it out. A name that is none of `file.versions` does not get one. -/
structure Marks (file : SharedFile) (d : DsoSym) (n : String) : Prop where
  defined_ : ∃ v ∈ file.versions, n = v ∨ n = v ++ "@" ++ v
  absolute : d.shndx = 0xfff1#u16
  data : d.sym_type.val = 1
  empty : d.size.val = 0
  named : ∃ v, d.version = some v ∧ (n = letters v.val ∨ n = letters v.val ++ "@" ++ letters v.val)

omit [Calls σ] in
theorem marks_of {file : SharedFile} {d : DsoSym} {grows replaces align n} (defined_ : ∃ v ∈ file.versions, n = v ∨ n = v ++ "@" ++ v)
    (h : (recorded d grows replaces align).marker n = true) : Marks file d n := by
  unfold SystemLink.Stages.LibrarySymbol.marker recorded at h
  simp only [Bool.and_eq_true,beq_iff_eq,Option.any_map,Option.any_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨abs,kind⟩,size⟩,v,is,named⟩ := h
  exact ⟨defined_,UScalar.eq_of_val_eq abs,kind,size,v,is,named⟩

/-- What a lookup in one library gives. -/
theorem looked_up {u : SharedObject (σ := σ)} {file : SharedFile} (looks : Looks u file) {k : Slice Std.U8} (clean : 0#u8 ∉ k.val) (single : doubled k.val = none)
    {o : Outlook} (free : letters k.val ∉ o.supplied) :
    (u.definition k = ok none ∧ file.supplier o (letters k.val) = none) ∨
      ∃ d, u.definition k = ok (some d) ∧ (Marks file d (letters k.val) ∨ ∃ i, file.supplier o (letters k.val) = some i ∧ Of u file d i) := by
  have first := supplier_first o file free
  rcases looks k clean single with ⟨no,none_⟩ | ⟨d,g,r,a,is,hg,hr,ha,⟨mark,own⟩ | ⟨y,own,same_⟩⟩
  · rw [none_] at first
    exact .inl ⟨no,Option.map_eq_none_iff.mp first⟩
  · exact .inr ⟨d,is,.inl (marks_of own mark)⟩
  · rw [own] at first
    obtain ⟨i,at_,rfl⟩ := Option.map_eq_some_iff.mp first
    exact .inr ⟨d,is,.inr ⟨i,at_,g,r,a,hg,hr,ha,same_⟩⟩

/-- **Both linkers take a name from the same library.** The list holds pairs of a key and a library, in the order in which Bald asks them, and `files` is
what the reference reads from each. `looked` gives `Looks` for a library that Bald's parser has read. -/
theorem first_provider {K T I : Type} (into : core.iter.traits.collect.IntoIterator T (K × SharedObject (σ := σ)) I) (dsos : T) {it : I}
    (start : into.into_iter dsos = ok it) {xs : List (K × SharedObject (σ := σ))} (reads : IteratorStream.Reads into.iteratorInst.next it xs)
    {files : List SharedFile} (each : List.Forall₂ (fun x file => Looks x.2 file) xs files)
    {k : Slice Std.U8} (clean : 0#u8 ∉ k.val) (single : doubled k.val = none) {hash : Std.U32} (hashes : bald_elf_hash.gnu_hash (σ := σ) k = ok hash)
    {o : Outlook} (free : letters k.val ∉ o.supplied) :
    (first_definition into dsos k = ok none ∧ ∀ file ∈ files, file.supplier o (letters k.val) = none) ∨
      ∃ n x file d, xs[n]? = some x ∧ files[n]? = some file ∧ first_definition into dsos k = ok (some (x.1,d)) ∧
        (∀ file' ∈ files.take n, file'.supplier o (letters k.val) = none) ∧
        (Marks file d (letters k.val) ∨ ∃ i, file.supplier o (letters k.val) = some i ∧ Of x.2 file d i) := by
  classical
  let found (u : SharedObject (σ := σ)) : Option DsoSym := if h : ∃ d, u.definition k = ok (some d) then some h.choose else none
  have none_ {u : SharedObject (σ := σ)} (h : u.definition k = ok none) : found u = none :=
    dite_eq_right fun ⟨d,is⟩ => by have := ParseRun.same (h.symm.trans is); cases this
  have some_ {u : SharedObject (σ := σ)} {d} (h : u.definition k = ok (some d)) : found u = some d := by
    have e : ∃ d, u.definition k = ok (some d) := ⟨d,h⟩
    have : found u = some e.choose := dite_eq_left e
    rw [this]; exact ParseRun.same (e.choose_spec.symm.trans h)
  have defines : ∀ x ∈ xs, x.2.definition k = ok (found x.2) := by
    intro x mem
    obtain ⟨n,at_,rfl⟩ := List.mem_iff_getElem.mp mem
    have looks := (List.forall₂_iff_get.mp each).2 n at_ (by rw [← each.length_eq]; exact at_)
    rcases looked_up looks clean single free with ⟨h,_⟩ | ⟨d,h,_⟩
    · exact h.trans (congrArg ok (none_ h).symm)
    · exact h.trans (congrArg ok (some_ h).symm)
  rw [first_exact into dsos k start reads hashes defines]
  clear defines reads start
  induction each with
  | nil => exact .inl ⟨rfl,by simp⟩
  | @cons x file xs files looks _ ih =>
    rcases looked_up looks clean single free with ⟨h,no⟩ | ⟨d,h,is⟩
    · rw [List.findSome?_cons,none_ h]
      rcases ih with ⟨run,all⟩ | ⟨n,x',file',d,a,b,run,before,is⟩
      · exact .inl ⟨run,List.forall_mem_cons.mpr ⟨no,all⟩⟩
      · exact .inr ⟨n+1,x',file',d,a,b,run,List.forall_mem_cons.mpr ⟨no,before⟩,is⟩
    · rw [List.findSome?_cons,some_ h]
      exact .inr ⟨0,x,file,d,rfl,rfl,rfl,by simp,is⟩

#print axioms looked_up
#print axioms first_provider
end bald_dynamic
