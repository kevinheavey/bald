import PeOffsets
import PeLinkRoom

/-! The offsets that Bald gives out in the words of the claim: nothing overlaps, and neighbors are close. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std bald_pe_section_offsets
open bald_pe_write_plan (OutSec)
open OffsetRuns PeOffsets PeLink.Meaning
namespace PeOffsetsSound

/-- Contribution `j` has the offset `p` in the output section `o`. -/
structure At (cs : List Row) (ns : List Needs) (offs : List Std.U64) (j o p : Nat) (n : Needs) : Prop where
  row : ∃ c, cs[j]? = some c ∧ out c = o
  needs : ns[j]? = some n
  offset : ∃ v, offs[j]? = some v ∧ v.val = p

private theorem wrote_at {e : Nat} {ns : List Needs} {offs : List Std.U64} (wrote : Wrote e ns offs) {j : Nat} {n : Needs} (hn : ns[j]? = some n) :
    ∃ v, offs[j]? = some v ∧ 2^n.align.val ∣ v.val ∧ e ≤ v.val ∧ v.val+n.reserved.val ≤ stop e (ns.map piece) ∧
      ∀ j' w, j < j' → offs[j']? = some w → v.val+n.reserved.val ≤ w.val := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨p,hp,le,dvd,fits,after_⟩ := offsets_apart (ns.map piece) e j (by simpa using lt)
  rw [← wrote,List.getElem?_map] at hp
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hp
  simp only [List.getElem_map,piece] at dvd fits after_
  exact ⟨v,hv,dvd,le,fits,fun j' w l hw => after_ j' _ l (by rw [← wrote,List.getElem?_map,hw]; rfl)⟩

private theorem At.first {cs cs' : List Row} {ns ns' : List Needs} {offs offs' : List Std.U64} (one : cs.length = ns.length) (two : offs.length = ns.length)
    {j o p n} (h : At (cs++cs') (ns++ns') (offs++offs') j o p n) (lt : j < ns.length) : At cs ns offs j o p n := by
  obtain ⟨⟨c,hc,oc⟩,hn,v,hv,ev⟩ := h
  rw [List.getElem?_append_left (by omega)] at hc hn hv
  exact ⟨⟨c,hc,oc⟩,hn,v,hv,ev⟩

private theorem At.second {cs cs' : List Row} {ns ns' : List Needs} {offs offs' : List Std.U64} (one : cs.length = ns.length) (two : offs.length = ns.length)
    {j o p n} (h : At (cs++cs') (ns++ns') (offs++offs') j o p n) (ge : ns.length ≤ j) : At cs' ns' offs' (j-ns.length) o p n := by
  obtain ⟨⟨c,hc,oc⟩,hn,v,hv,ev⟩ := h
  rw [List.getElem?_append_right (by omega)] at hc hn hv
  exact ⟨⟨c,by rw [one] at hc; exact hc,oc⟩,hn,v,by rw [two] at hv; exact hv,ev⟩

/-- **Each contribution has room of its own,** in its output section and at a multiple of its alignment. -/
theorem laid_at {k : Nat} {cs : List Row} {ns : List Needs} {oss oss' : List OutSec} {offs : List Std.U64} (h : Laid k cs ns oss offs oss') :
    cs.length = ns.length ∧ offs.length = ns.length ∧ oss'.length = oss.length ∧ (∀ c ∈ cs, k ≤ out c) ∧
    (∀ j n, ns[j]? = some n → ∃ o p, At cs ns offs j (k+o) p n ∧ 2^n.align.val ∣ p ∧ ∃ os', oss'[o]? = some os' ∧ p+n.reserved.val ≤ os'.size.val) ∧
    (∀ j j' o p p' n n', j < j' → At cs ns offs j o p n → At cs ns offs j' o p' n' → p+n.reserved.val ≤ p') ∧
    (∀ j o p p' n n', At cs ns offs j o p n → At cs ns offs (j+1) o p' n' → p' = (piece n').at_ (p+n.reserved.val)) := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl,by simp,by simp,fun _ _ _ _ _ _ _ _ h => by have := h.needs; simp at this,fun _ _ _ _ _ _ h => by have := h.needs; simp at this⟩
  | @cons k cs cs' ns ns' os oss offs offs' os' oss' own count wrote grown rest ih =>
    obtain ⟨c2,o2,l2,from_,room,apart,near⟩ := ih
    have o1 : offs.length = ns.length := by
      have := congrArg List.length wrote
      simpa [offsets_length] using this
    refine ⟨by simp [count,c2],by simp [o1,o2],by simp [l2],?_,?_,?_,?_⟩
    · intro c hc
      rcases List.mem_append.mp hc with h | h
      · exact Nat.le_of_eq (own c h).symm
      · have := from_ c h; omega
    · intro j n hn
      by_cases lt : j < ns.length
      · rw [List.getElem?_append_left lt] at hn
        obtain ⟨v,hv,dvd,_,fits,_⟩ := wrote_at wrote hn
        have hc := List.getElem?_eq_getElem (show j < cs.length by omega)
        refine ⟨0,v.val,⟨⟨_,by rw [List.getElem?_append_left (by omega)]; exact hc,own _ (List.getElem_mem _)⟩,by rw [List.getElem?_append_left lt]; exact hn,
          v,by rw [List.getElem?_append_left (by omega)]; exact hv,rfl⟩,dvd,os',rfl,?_⟩
        rw [grown.2.1]; exact fits
      · rw [List.getElem?_append_right (by omega)] at hn
        obtain ⟨o,p,⟨⟨c,hc,oc⟩,_,v,hv,ev⟩,dvd,os2,hos,fits⟩ := room _ _ hn
        refine ⟨o+1,p,⟨⟨c,by rw [List.getElem?_append_right (by omega),count]; exact hc,by omega⟩,by rw [List.getElem?_append_right (by omega)]; exact hn,
          v,by rw [List.getElem?_append_right (by omega),o1]; exact hv,ev⟩,dvd,os2,by simpa using hos,fits⟩
    · intro j j' o p p' n n' lt h h'
      by_cases a : j' < ns.length
      · obtain ⟨_,hn,v,hv,rfl⟩ := h.first count o1 (by omega)
        obtain ⟨_,_,w,hw,rfl⟩ := h'.first count o1 a
        obtain ⟨u,hu,_,_,_,after_⟩ := wrote_at wrote hn
        cases hu.symm.trans hv
        exact after_ j' w lt hw
      · by_cases b : j < ns.length
        · obtain ⟨⟨c,hc,oc⟩,_⟩ := h.first count o1 b
          obtain ⟨⟨c',hc',oc'⟩,_⟩ := h'.second count o1 (by omega)
          have := own c (List.mem_of_getElem? hc)
          have := from_ c' (List.mem_of_getElem? hc')
          omega
        · exact apart _ _ _ _ _ _ _ (by omega) (h.second count o1 (by omega)) (h'.second count o1 (by omega))
    · intro j o p p' n n' h h'
      by_cases a : j+1 < ns.length
      · obtain ⟨_,hn,v,hv,rfl⟩ := h.first count o1 (by omega)
        obtain ⟨_,hn',w,hw,rfl⟩ := h'.first count o1 a
        have := offsets_next (ns.map piece) os.size.val j (by simpa using a) v.val (by rw [← wrote,List.getElem?_map,hv]; rfl)
        rw [← wrote,List.getElem?_map,hw] at this
        obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hn
        obtain ⟨_,rfl⟩ := List.getElem?_eq_some_iff.mp hn'
        simpa [piece] using this
      · by_cases b : j < ns.length
        · obtain ⟨⟨c,hc,oc⟩,_⟩ := h.first count o1 b
          obtain ⟨⟨c',hc',oc'⟩,_⟩ := h'.second count o1 (by omega)
          have := own c (List.mem_of_getElem? hc)
          have := from_ c' (List.mem_of_getElem? hc')
          omega
        · have h2 := h'.second count o1 (by omega)
          rw [show j+1-ns.length = j-ns.length+1 by omega] at h2
          exact near _ _ _ _ _ _ (h.second count o1 (by omega)) h2

/-- **An output section is as aligned as each of its contributions.** -/
theorem laid_aligned {k : Nat} {cs : List Row} {ns : List Needs} {oss oss' : List OutSec} {offs : List Std.U64} (h : Laid k cs ns oss offs oss')
    (aligns : ∀ s ∈ oss, ∃ k < 64, s.align.val = 2^k) (small : ∀ n ∈ ns, n.align.val < 64) :
    ∀ (j : Nat) (c : Row) (n : Needs) (os : OutSec), cs[j]? = some c → ns[j]? = some n → k ≤ out c → oss'[out c-k]? = some os → 2^n.align.val ∣ os.align.val := by
  induction h with
  | nil => intro j c n os hc; simp at hc
  | @cons k cs cs' ns ns' os oss offs offs' os' oss' own count wrote grown rest ih =>
    intro j c n s hc hn le hs
    by_cases lt : j < cs.length
    · rw [List.getElem?_append_left lt] at hc
      rw [List.getElem?_append_left (by omega)] at hn
      rw [own c (List.mem_of_getElem? hc),Nat.sub_self] at hs
      cases hs
      rw [grown.2.2.2.1]
      exact powers_dvd (widest_power ns (aligns os (by simp)) fun m hm => small m (List.mem_append_left _ hm)) (widest_has (List.mem_of_getElem? hn))
    · rw [List.getElem?_append_right (by omega)] at hc hn
      have := (laid_at rest).2.2.2.1 c (List.mem_of_getElem? hc)
      rw [show out c-k = (out c-(k+1))+1 by omega] at hs
      exact ih (fun s hs => aligns s (List.mem_cons_of_mem _ hs)) (fun m hm => small m (List.mem_append_right _ hm)) (j-cs.length) c n s hc (count ▸ hn) (by omega) hs

/-- What discovery owes for each contribution: `key` is what it is. -/
structure Discovered (key : Nat → Key) (need : Key → Need) (cs : List Row) (ns : List Needs) : Prop where
  once : ∀ i j, i < cs.length → j < cs.length → key i = key j → i = j
  size : ∀ (j : Nat) (n : Needs), ns[j]? = some n → (need (key j)).size ≤ n.reserved.val
  align : ∀ (j : Nat) (n : Needs), ns[j]? = some n → (need (key j)).align ∣ 2^n.align.val

open Classical in
/-- The layout after `offsets_by_output`. -/
noncomputable def packed (key : Nat → Key) (cs : List Row) (offs : List Std.U64) (oss : List OutSec) : Packed where
  outs := oss.map fun os => (os.size.val,os.align.val)
  spot k := if h : ∃ j < cs.length, key j = k then do return (out (← cs[h.choose]?),(← offs[h.choose]?).val) else none

/-- **Nothing overlaps.** -/
theorem packed_sound {key : Nat → Key} {need : Key → Need} {cs : List Row} {ns : List Needs} {oss oss' : List OutSec} {offs : List Std.U64}
    (h : Laid 0 cs ns oss offs oss') (known : Discovered key need cs ns)
    (aligns : ∀ s ∈ oss, ∃ k < 64, s.align.val = 2^k) (small : ∀ n ∈ ns, n.align.val < 64) : (packed key cs offs oss').Sound need := by
  obtain ⟨len,_,_,_,room,apart,_⟩ := laid_at h
  have spot : ∀ {k i p}, (packed key cs offs oss').spot k = some (i,p) → ∃ j n, j < cs.length ∧ key j = k ∧ At cs ns offs j i p n := by
    intro k i p hk
    unfold packed at hk
    dsimp only at hk
    split at hk
    · rename_i ex
      obtain ⟨lt,is⟩ := ex.choose_spec
      obtain ⟨c,hc,hk⟩ := Option.bind_eq_some_iff.mp hk
      obtain ⟨v,hv,hk⟩ := Option.bind_eq_some_iff.mp hk
      cases hk
      exact ⟨ex.choose,_,lt,is,⟨c,hc,rfl⟩,List.getElem?_eq_getElem (len ▸ lt),v,hv,rfl⟩
    · cases hk
  constructor
  · intro k i p hk
    obtain ⟨j,n,lt,rfl,at_⟩ := spot hk
    obtain ⟨o,q,at',dvd,os,hos,fits⟩ := room j n at_.needs
    obtain ⟨⟨c,hc,oc⟩,hn,v,hv,ev⟩ := at_
    obtain ⟨⟨c',hc',oc'⟩,_,v',hv',ev'⟩ := at'
    cases hc.symm.trans hc'
    cases hv.symm.trans hv'
    have io : i = o := by omega
    subst io
    subst ev
    subst ev'
    refine ⟨os.size.val,os.align.val,by simp [packed,hos],?_,Nat.dvd_trans (known.align j n hn) dvd,
      Nat.dvd_trans (known.align j n hn) (laid_aligned h aligns small j c n os hc hn (Nat.zero_le _) (oc ▸ hos))⟩
    have := known.size j n hn
    omega
  · intro k k' i p p' ne hk hk' _ _
    obtain ⟨j,n,lt,rfl,at_⟩ := spot hk
    obtain ⟨j',n',lt',rfl,at'⟩ := spot hk'
    have s := known.size j n at_.needs
    have s' := known.size j' n' at'.needs
    rcases Nat.lt_trichotomy j j' with h | h | h
    · have := apart j j' i p p' n n' h at_ at'
      exact .inl (by omega)
    · exact (ne (congrArg key h)).elim
    · have := apart j' j i p' p n' n h at' at_
      exact .inr (.inl (by omega))

#print axioms laid_at
#print axioms laid_aligned
#print axioms packed_sound

end PeOffsetsSound
