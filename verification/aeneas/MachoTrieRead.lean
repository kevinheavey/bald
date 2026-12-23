import MachoTrieSizes
import MachoLinkTablesExport

/-! The reference linker's reading of the nodes that Bald writes. -/
open Aeneas Aeneas.Std Result
open CoreLink (padded padded_length)
open MachoLink.Tables (uleb spare le Holds holds_append readUleb readUleb_uleb readUleb_padded readName_holds)
open MachoLink.Tables.Trie (leafBytes children visit)
open MachoOctets (octet octets)
open MachoTrieNodes MachoTrieSizes
open bald_macho_trie_node (Terminal)
namespace MachoTrieRead
set_option linter.unusedSimpArgs false

/-- Labels without NUL, and positions that fit in five bytes if they take five. -/
def Sound (wide : Bool) (e : Label) : Prop :=
  (∀ c ∈ e.1, c ≠ 0) ∧ e.2 < 2 ^ 64 ∧ (wide → e.2 < 2 ^ 35)

theorem place_reads {b : ByteArray} {q : Nat} {wide : Bool} {p : Nat} (small : p < 2 ^ 64) (fit : wide → p < 2 ^ 35)
    (h : Holds b q (place wide p)) : readUleb b q = .ok (p,q+(place wide p).length) := by
  cases wide
  · exact readUleb_uleb h small
  · have few := fit rfl
    have := readUleb_padded (k := 5) h (by simpa using few) (by decide) (by decide) small
    simpa [place,padded_length] using this

theorem labels_read {b : ByteArray} {wide : Bool} (path : List UInt8) : ∀ (l : List Label) {q : Nat},
    (∀ e ∈ l, Sound wide e) → Holds b q (labels wide l) →
    children b path l.length q = .ok (l.map fun e => (path ++ e.1,e.2))
  | [], _, _, _ => rfl
  | e :: r, q, ok, h => by
    have ⟨clean,small,fit⟩ := ok _ (List.mem_cons_self ..)
    have h : Holds b q ((e.1 ++ [0]) ++ (place wide e.2 ++ labels wide r)) := by
      simpa [labels] using h
    have ⟨text,h⟩ := holds_append.mp h
    have ⟨pos,h⟩ := holds_append.mp h
    have next := place_reads small fit pos
    have rest := labels_read path r (fun x m => ok x (List.mem_cons_of_mem _ m)) h
    simp only [List.length_append,List.length_singleton,← Nat.add_assoc] at next rest
    simp only [List.length_cons,children,readName_holds text clean,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
    exact ⟨_,rfl,_,next,_,rest,by simp⟩

/-- The reference reads the node that `put_node` or `put_encoded` writes. -/
theorem node_reads {b : ByteArray} {q : Nat} {wide : Bool} {t : Option (List UInt8)} {l : List Label}
    (path : List UInt8) (ok : ∀ e ∈ l, Sound wide e) (many : l.length < 256) (leaf : t ≠ some [])
    (short : (leafBytes t).length < 2 ^ 64) (h : Holds b q (bytes wide t l)) :
    visit b path q = .ok (t.map fun l => (path,MachoLink.Tables.file l),l.map fun e => (path ++ e.1,e.2)) := by
  have ⟨a,h⟩ := holds_append.mp h
  have ⟨k,h⟩ := holds_append.mp h
  have one : [UInt8.ofNat l.length] = le 1 l.length := by
    simp only [le,List.cons.injEq,and_true]
    exact UInt8.toNat_inj.mp (by simp)
  rw [one] at k
  have k := MachoLink.Tables.field_le k (by simpa using many)
  simp only [List.length_singleton] at h
  have kids := labels_read path l ok h
  cases t with
  | none =>
    have n := readUleb_uleb a (by omega)
    have e : (leafBytes none).length = (uleb 0).length := rfl
    have s := MachoLink.Tables.slice_holds (b := b) (p := q+(uleb 0).length) (l := []) (by simpa [Holds,e] using a.end)
    simp only [visit,n,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
    exact ⟨_,rfl,_,s,_,by simpa [e] using k,_,by simpa [e] using kids,by simp⟩
  | some l =>
    have ⟨a,s⟩ := holds_append.mp a
    simp only [leafBytes,List.length_append] at k kids short
    have n := readUleb_uleb a (by omega)
    have : l.length ≠ 0 := by simpa using leaf
    simp only [visit,n,CoreLink.bind_ok,MachoLink.Tables.pure_ok]
    refine ⟨_,rfl,_,MachoLink.Tables.slice_holds s,_,by simpa [Nat.add_assoc] using k,_,by simpa [Nat.add_assoc] using kids,?_⟩
    simp [this]

#print axioms node_reads

end MachoTrieRead
