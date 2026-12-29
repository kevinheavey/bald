import PeLinkFields
import PeLinkRebase

/-! The stage of contents, from what the writers do for each part. See clanker-docs/pe-link-claim.md. -/
namespace PeLink.Meaning
open CoreLink CoreLink.Patch PeLink.Link Relr

/-- Where a part of `s.size` bytes is in the finished file: in a region with the access that it needs. The file has what the writer of its fields
left, `d`, apart from bytes that are finished later, and then zeros. -/
structure Landed (l : Link) (out : Output) (f n at_ : Nat) (s : Section) (d : ByteArray) (r : Region) : Prop where
  region : out.mapped.region at_ s.size = some r
  access : allows (l.flags s) r = true
  fits : s.data.size ≤ s.size
  stored : s.data.size = 0 ∨ at_-r.address+s.data.size ≤ r.stored
  inside : r.offset+(at_-r.address)+s.data.size ≤ out.bytes.size
  same : ∀ j, j < s.data.size → (∀ t ∈ l.finishing f n, j < t.1 ∨ t.1+t.2 ≤ j) → out.bytes.data[r.offset+(at_-r.address)+j]? = d.data[j]?
  zeros : Zeros out.bytes (r.offset+(at_-r.address)+s.data.size) (r.offset+min (at_-r.address+s.size) r.stored)

/-- **What the writers owe for a part** at `at_`: it is in the file, and each field got the number for what Bald takes it to lead to. -/
structure Wrote (l : Link) (x : Selected) (a : Assigned) (out : Output) (im : Image) (f n at_ : Nat) (s : Section) : Prop where
  tidy : l.Tidy f n s
  is : ∃ d r, Landed l out f n at_ s d r ∧
    Filled l.width (fun q old v => l.lists f q = true ∨ ∃ m, x.Leads a l f q m ∧ Computed l out im f at_ q m old v) s.fixups.toList s.data d

/-- **Contents** of a linker that keeps what its parts need and writes each of them. -/
theorem contents {l : Link} {x : Selected} {a : Assigned} {out : Output} {im : Image} {kept : Thing → Bool} (hx : x.Fits l) (ha : a.Fits x l im)
    (keeps : Keeps l kept) (places : Places l kept im) (covered : Covered l x im)
    (empty : ∀ f n s, l.section? f n = some s → s.size = 0 → s.fixups.size = 0)
    (sections : ∀ f n at_, im.at (.part f n) = some at_ → ∃ s, l.section? f n = some s)
    (wrote : ∀ f n at_ s, im.at (.part f n) = some at_ → ((l.pointer? f n).any fun slot => im.at slot == some at_) = false →
      l.section? f n = some s → s.size ≠ 0 → Wrote l x a out im f n at_ s) : Contents l out im := by
  intro f n at_ placed
  cases slot : (l.pointer? f n).any fun slot => im.at slot == some at_ with
  | true => exact .inl rfl
  | false =>
    obtain ⟨s,hs⟩ := sections f n at_ placed
    refine .inr ⟨s,hs,fun full => ?_,empty f n s hs⟩
    obtain ⟨tidy,d,r,landed,filled⟩ := wrote f n at_ s placed slot hs full
    have there : kept (.part f n) = true := by rw [← places.all,placed]; rfl
    have gives := filled.weaken (other := l.Gives out im f at_) fun q mem old v h => by
      cases own : l.lists f q with
      | true => exact .inl own
      | false =>
        rcases h with h | ⟨m,leads,h⟩
        · rw [own] at h; cases h
        obtain ⟨rule,_,hr,_⟩ := h.is
        obtain ⟨rule',hr',leads'⟩ := keeps.fields f n s there hs q mem
        cases hr.symm.trans hr'
        obtain ⟨to,ht,kept'⟩ := leads' rfl own
        refine computed_gives hx ha leads (covered.symbols f n s hs q mem) ⟨to,ht,?_⟩ h
        cases to with
        | number => trivial
        | place t | imported t => exact (places.all t).trans kept'
    let p := r.offset+(at_-r.address)
    have size : (out.bytes.extract p (p+s.data.size)).size = s.data.size := by
      have := landed.inside
      rw [ByteArray.size_extract]
      omega
    refine ⟨r,out.bytes.extract p (p+s.data.size),⟨landed.region,by rw [size]; exact landed.fits,by rw [size]; exact landed.stored,by rw [size],
      by rw [size]; exact landed.zeros⟩,landed.access,copied tidy gives (size.trans filled.size.symm) fun j out_ => ?_⟩
    by_cases lt : j < s.data.size
    · rw [← landed.same j lt out_]
      rw [ByteArray.data_extract]
      rw [Array.getElem?_extract]
      have inside : p+s.data.size ≤ out.bytes.data.size := landed.inside
      rw [ite_eq_left_iff.mpr fun h => absurd (by omega) h]
    · have : d.data.size = s.data.size := filled.size
      have size : (out.bytes.extract p (p+s.data.size)).data.size = s.data.size := size
      rw [Array.getElem?_eq_none (by omega),Array.getElem?_eq_none (by omega)]

end PeLink.Meaning
