import RelrParsedTags
import RelrDualRust

/-!
Static bounds sufficient to preserve the ELF and program headers. Check
the field addresses and dynamic region once and the two reservations per
request. These guards depend on neither the final writes nor the policy.
-/
namespace Relr.Elf.Cold

open Store History FileHistory MappedHistory Refinement Dual Dual.Rebuild Dual.InPlace
open Restart (confined)

variable {d : Layouts} {x : Dual.Edit} {p : Plan} {f : File} {idx : Option Nat} {b : ByteArray}

def Clear (b : ByteArray) (off len : Nat) :=
  64 ≤ off ∧ Apart off len (Metadata.start b 8) (Metadata.count b 8 * 56)

structure Fixed (b : ByteArray) (d : Layouts) : Prop where
  directory : Clear b d.region.start d.region.length
  fields : ∀ site ∈ d.left.fields, Clear b (d.left.offset site) 8

structure Space (b : ByteArray) (d : Layouts) (x : Dual.Edit) : Prop where
  left : Clear b (d.left.offset x.request.destination) (capacity 8 x.request)
  right : Clear b (d.right.offset x.address) x.capacity

def Protected (b : ByteArray) (d : Layouts) (xs : List Dual.Edit) :=
  Fixed b d ∧ ∀ x ∈ xs, Space b d x

def writes (d : Layouts) (idx : Option Nat) (f : File) (p : Plan) (x : Dual.Edit) (flag : Bool) :=
  Strategy.choose d x f p.rela flag (predict d p x).2 (records d idx p x)

private theorem sub {a n o l : Nat} (clear : Clear b a n) (lo : a ≤ o) (hi : o+l ≤ a+n) :
    Clear b o l := by
  unfold Clear Apart at *
  omega

private def Safe (b : ByteArray) (d : Layouts) (idx : Option Nat) (a : Write) :=
  Clear b a.offset a.bytes.length ∧ confined .rebuild d idx a

private theorem tag (fixed : Fixed b d) (r : Ready d p f) (cnt : Counter d f idx p.rela)
    (v o : Nat) (valid : Restart.writable .rebuild d idx o) :
    Safe b d idx (FileHistory.word 8 false o v) := by
  obtain ⟨_,_,hit⟩ := Restart.mutable_tag r (style := .rebuild) cnt valid
  obtain ⟨i,hi,eq⟩ := position hit
  unfold Directory.Region.rows at hi
  refine ⟨?_,Or.inr ⟨word_size 8 v false,valid⟩⟩
  simp only [FileHistory.word,word_size]
  exact sub fixed.directory (by omega) (by omega)

private theorem packed (fixed : Fixed b d) (static : Static d) (ok : Allowed d x)
    (r : Ready d p f) (cnt : Counter d f idx p.rela) (space : Space b d x)
    {n : Nat} (pass : (packedStep d f x).2 = .published n) :
    ∀ a ∈ issued 8 false d.left (disk f) x.request, Safe b d idx a := by
  have bound := published_size 8 false d.left (disk f) x.request pass
  let table := (attempt 8 false (production 8) (reopen 8 false d.left (disk f))
    (command 8 d.left x.request)).1.image.table
  have len : table.length = n := by
    have h := atomic 8 false (production 8) (reopen 8 false d.left (disk f))
      (command 8 d.left x.request)
    change (attempt 8 false (production 8) (reopen 8 false d.left (disk f))
      (command 8 d.left x.request)).2 = .published n at pass
    rw [Atomic,pass] at h
    exact h.1
  have field (site : Nat) (mem : site ∈ d.left.fields) (v : Nat) :
      Safe b d idx (put 8 false d.left site v) := by
    refine ⟨?_, Or.inl ?_⟩
    · simpa only [put,FileHistory.word,word_size] using fixed.fields site mem
    · simpa only [put,FileHistory.word,word_size] using static.directory.2 site mem
  have last : ∀ a ∈ FileHistory.publication 8 false d.left x.request.destination table, Safe b d idx a := by
    simp only [FileHistory.publication,List.forall_mem_cons,List.not_mem_nil,false_implies,
      implies_true,and_true]
    refine ⟨tag fixed r cnt _ _ (.inl rfl),tag fixed r cnt _ _ (.inr (.inl rfl)),?_,Or.inl ?_⟩
    · exact sub space.left (Nat.le_refl _) (by dsimp only; omega)
    · have away := ok.stays.1
      unfold Apart at *
      dsimp only
      omega
  intro a ha
  have mem : a ∈ batch 8 false d.left x.request table (packedStep d f x).2 :=
    (List.mem_filter.mp ha).1
  rw [pass] at mem
  change (FileHistory.step 8 false d.left (disk f) x.request).2 = .published n at pass
  generalize x.request = req at mem pass last
  obtain ⟨dest,cmd⟩ := req
  cases cmd with
  | absent =>
    obtain ⟨site,here,rfl⟩ := List.mem_map.mp mem
    exact field _ here _
  | layout =>
    rcases List.mem_append.mp mem with seed | tail
    · obtain ⟨site,here,rfl⟩ := List.mem_map.mp seed
      exact field _ here _
    · exact last _ tail
  | patch gone rs mapped cap =>
    have covered := published_targets 8 false d.left (disk f) dest gone rs mapped cap pass
    rcases List.mem_append.mp mem with data | tail
    · obtain ⟨a,here,rfl⟩ := List.mem_map.mp data
      exact field _ (covered a.site (List.mem_map.mpr ⟨a,here,rfl⟩)) _
    · exact last _ tail

private theorem residual (space : Space b d x) (ok : Allowed d x)
    {a : Write} (lo : d.right.offset x.address ≤ a.offset)
    (hi : stop a ≤ d.right.offset x.address + x.capacity) : Safe b d idx a := by
  refine ⟨sub space.right lo hi, Or.inl ?_⟩
  have away := ok.outside
  unfold stop at hi
  unfold Apart at *
  omega


private theorem picked {flag : Bool} {o : Nat}
    (found : Strategy.use d x f p.rela flag (predict d p x).2 = some o) :
    d.region.locate f countKey = some o ∧ (assess d x (candidate d p x)).ok ∧
      Anchored d x f p.rela := by
  unfold Strategy.use at found
  split at found
  · rename_i matchAll
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at matchAll
    exact ⟨found, matchAll.1.1.1.2, matchAll.1.1.2,
      by rw [Compact.holds, raw_eq]; exact matchAll.1.2, matchAll.2⟩
  · cases found

private theorem passed (static : Static d) (ok : Allowed d x)
    (r : Ready d p f) (pass : (assess d x (candidate d p x)).ok) :
    (∃ n, (packedStep d f x).2 = .published n) ∧
    (encodeRela (candidate d p x).1.rela).length ≤ x.capacity := by
  obtain ⟨success,checked⟩ := screened_success (candidate_exact static ok r).1 pass
  exact ⟨success,(screened (p := (candidate d p x).1) (predict_correct r.valid x).2 checked).2⟩

/-- This includes *actual sparse stores*, even when the sparse writer
uses a donor from the portion removed from the end of the table. -/
theorem ranges (fixed : Fixed b d) (static : Static d) (ok : Allowed d x)
    (r : Ready d p f) (cnt : Counter d f idx p.rela) (space : Space b d x)
    (flag : Bool) :
    let ws := writes d idx f p x flag
    InBounds d.left ws ∧ Restart.Keeps b ws ∧ ∀ a ∈ ws, confined .rebuild d idx a := by
  suffices claim : InBounds d.left (writes d idx f p x flag) ∧
      ∀ a ∈ writes d idx f p x flag, Safe b d idx a from
    ⟨claim.1, fun a ha => (claim.2 a ha).1, fun a ha => (claim.2 a ha).2⟩
  unfold writes Strategy.choose
  cases use : Strategy.use d x f p.rela flag (predict d p x).2 with
  | none =>
    refine ⟨(advances static ok r cnt).1, ?_⟩
    by_cases pass : (assess d x (candidate d p x)).ok
    · obtain ⟨⟨_,success⟩,fit⟩ := passed static ok r pass
      have head := packed fixed static ok r cnt space success
      simp only [issued, r.packed, (predict_correct r.valid x).1] at head
      rw [records]
      simp only [pass, ite_true, List.forall_mem_append]
      refine ⟨head, ?_⟩
      intro a ha
      rcases List.mem_append.mp (List.mem_filter.mp ha).1 with data | num
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at data
        rcases data with rfl | rfl | rfl
        · exact residual space ok (Nat.le_refl _) (Nat.add_le_add_left fit _)
        · exact tag fixed r cnt _ _ (.inr (.inr (.inl rfl)))
        · exact tag fixed r cnt _ _ (.inr (.inr (.inr (.inl rfl))))
      · cases idx with
        | none => cases num
        | some o =>
          obtain rfl := List.mem_singleton.mp num
          exact tag fixed r cnt _ _ (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))
    · simp [records,pass]
  | some o =>
    obtain ⟨found,pass,original⟩ := picked use
    have eq := cnt.1.symm.trans found
    subst idx
    obtain ⟨⟨_,success⟩,fit⟩ := passed static ok r pass
    have size : (encodeRela (packedOrder x p.rela)).length ≤ x.capacity := by
      rw [rela_size,(order_perm x p.rela).length_eq,← rela_size]
      exact fit
    refine ⟨bounded static ok cnt original size, ?_⟩
    simp only [sparseBatch, changes, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    refine ⟨packed fixed static ok r cnt space success, ?_,
      tag fixed r cnt _ _ (.inr (.inr (.inr (.inl rfl)))),
      tag fixed r cnt _ _ (.inr (.inr (.inr (.inr ⟨rfl,rfl⟩))))⟩
    intro a ha
    obtain ⟨lo,hi⟩ := (Compact.sparse_wire (gone x) width p.rela (incoming x)
      _ f original.data).2 a ha
    rw [rela_size, packedOrder, (Compact.sparse_exact (gone x) p.rela (incoming x)).2.2.2] at size
    exact residual space ok lo (Nat.le_trans hi (Nat.add_le_add_left size _))

end Relr.Elf.Cold
