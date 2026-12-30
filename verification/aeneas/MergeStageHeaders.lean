import MergeHanded
import MergeNamesFit

/-! What `merge_names` hands to the routes that merge the sections, in terms of the headers of the merge inputs. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_finish
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open _root_.bald_layout_bin_merge_names (NameInputs Header Named SameNames Reads keyOfH traitOfH)
open _root_.bald_layout_bin_merge_dedup (bytesIn)

variable {ν : Type} [_root_.bald_layout_bin_merge_names.Foreign ν] [_root_.bald_layout_bin_merge_names.ForeignCalls ν]

/-- What Bald knows of a merge input before it scans it (`read_header_ends`). The claim is not about GNU MBIND sections. -/
def Fit (h : Header) : Prop := (∃ k, h.align.val = 2^k) ∧ h.data.val.length ≤ h.size.val ∧ h.data.val ≠ [] ∧ h.meta.mbind = 0#u32

/-- The names of the inputs with these headers. -/
structure Knows (hs : List Header) (names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames) : Prop where
  metadata : names.names.val.length = names.name_meta.val.length
  aligns : names.names.val.length = names.name_align.val.length
  differ : names.names.val.Nodup
  flat : ∀ q ∈ names.name_meta.val, q.mbind = 0#u32
  pow : ∀ a ∈ names.name_align.val, ∃ k, max 1 a.val = 2^k
  few : names.names.val.length ≤ hs.length
  counts : names.representative_frags_by_name.val.length = names.names.val.length
  datas : names.merge_data.val = hs.map (·.data)
  sec_align : names.sec_align.val = hs.map (·.align)
  size : names.sec_ni.val.length = hs.length
  known : ∀ q ∈ names.sec_ni.val, q.val < names.names.val.length
  /-- Inputs of one key have one name. -/
  share : ∀ (i j : Nat) (h h' : Header), hs[i]? = some h → hs[j]? = some h' → keyOfH h' = keyOfH h → names.sec_ni.val[j]? = names.sec_ni.val[i]?
  /-- A name has the largest alignment of its inputs. -/
  most : ∀ (i : Nat) (h : Header), hs[i]? = some h → ∃ ni most, names.sec_ni.val[i]? = some ni ∧ names.name_align.val[ni.val]? = some most ∧ h.align.val ≤ most.val
  /-- It is loaded if one of them is. -/
  loaded : ∀ (i : Nat) (h : Header), hs[i]? = some h → h.meta.flags.val.testBit 1 = true → ∀ ni mt, names.sec_ni.val[i]? = some ni → names.name_meta.val[ni.val]? = some mt → mt.flags.val.testBit 1 = true
  /-- `dedup_named` reads this from a separate list. -/
  alloc : ∀ (i : Nat) (h : Header), hs[i]? = some h → h.meta.flags.val.testBit 1 = true → ∀ ni : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNameId,
    names.sec_ni.val[i]? = some ni → names.name_alloc.val[ni.val]? = some true

theorem Knows.header {hs : List Header} {names} (k : Knows hs names) {j : Nat} {h : Header} (at_ : hs[j]? = some h) : bytesIn names.merge_data.deref j = h.data ∧ names.sec_align.val[j]? = some h.align := by
  refine ⟨?_,by rw [k.sec_align,List.getElem?_map,at_]; rfl⟩
  unfold bytesIn
  rw [_root_.bald_layout_bin_merge_dedup.read_vec,k.datas,List.getElem?_map,at_]
  rfl

theorem Knows.powers {hs : List Header} {names} (k : Knows hs names) (fit : ∀ h ∈ hs, Fit h) : ∀ a ∈ names.sec_align.val, ∃ k, a.val = 2^k := fun a ma => by
  rw [k.sec_align] at ma
  obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ma
  exact (fit h mh).1

theorem knows_of_named {inp : NameInputs (σ := ν)} {hs : List Header} {rows} {n1 : _root_.bald_layout_bin_merge_names.MergeNames} (named : Named inp hs rows n1)
    {names : _root_.bald_layout_bin_merge_dedup.bald_layout_bin_merge_names.MergeNames} (same1 : SameNames n1 names) (fit : ∀ h ∈ hs, Fit h) : Knows hs names := by
  -- Names have what their sections have.
  have every := named.every (fun k a => k.1 = 0#u32 ∧ ∃ e, max 1 a = 2^e) fun h mh => by
    obtain ⟨⟨e,pow⟩,_,_,flat⟩ := fit h mh
    have := Nat.two_pow_pos e
    exact ⟨⟨flat,0,rfl⟩,flat,e,by rw [pow]; exact Nat.max_eq_right (by omega)⟩
  have flat : ∀ q ∈ n1.name_meta.val, q.mbind = 0#u32 := fun q mq => by
    have : q.mbind ∈ rows.map (·.1.1) := by rw [← named.meta_]; exact List.mem_map_of_mem mq
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp this
    rw [← eq]; exact (every r mr).1.1
  obtain ⟨metadata,aligns,differ⟩ := named.differ flat
  have count : names.names.val.length = rows.length := by rw [same1.names,named.names,List.length_map]
  refine ⟨by rw [same1.names,metadata]; simpa using (congrArg List.length same1.meta_).symm,by rw [same1.names,same1.name_align]; exact aligns,by rw [same1.names]; exact differ,fun q mq => ?_,fun a ma => ?_,
    by rw [count]; exact named.few,by rw [count,same1.frags]; simpa using congrArg List.length named.frags,by rw [same1.merge_data,named.merge_data],by rw [same1.sec_align,named.sec_align],
    by rw [same1.sec_ni,named.numbered],fun q mq => ?_,fun i j h h' hi hj key => ?_,fun i h hi => ?_,fun j h hj on ni mt n1_ n2_ => ?_,fun j h hj on ni n1_ => ?_⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mq
    obtain ⟨q',h1,h2⟩ := mapped_at same1.meta_ hi
    simp only [Prod.mk.injEq] at h2
    rw [h2.2.2]; exact flat q' (List.mem_of_getElem? h1)
  · rw [same1.name_align] at ma
    have : a.val ∈ rows.map (·.2.1.align) := by rw [← named.name_align]; exact List.mem_map_of_mem ma
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp this
    obtain ⟨e,h⟩ := (every r mr).2.2
    exact ⟨e,by rw [← eq]; exact h⟩
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mq
    rw [same1.sec_ni] at hi
    have li : i < hs.length := by rw [← named.numbered]; exact (List.getElem?_eq_some_iff.mp hi).1
    obtain ⟨a,x,_,h1,h2,_⟩ := named.each i _ (List.getElem?_eq_getElem li)
    rw [h1] at hi
    cases hi
    rw [count]
    exact (List.getElem?_eq_some_iff.mp h2).1
  · obtain ⟨a,x,_,h1,h2,_⟩ := named.each i h hi
    obtain ⟨b,y,_,g1,g2,_⟩ := named.each j h' hj
    rw [same1.sec_ni,h1,g1]
    have la := (List.getElem?_eq_some_iff.mp h2).1
    have lb := (List.getElem?_eq_some_iff.mp g2).1
    have eq : (a : Std.U32).val = (b : Std.U32).val := by
      refine (List.Nodup.getElem?_inj (xs := rows.map (·.1)) (by rw [List.length_map]; exact la) named.apart).mp ?_
      rw [List.getElem?_map,List.getElem?_map,h2,g2]
      simp only [Option.map_some,key]
    exact congrArg some (UScalar.eq_of_val_eq eq).symm
  · obtain ⟨ni,a,m,n1_,n2_,n3⟩ := named.each _ h hi
    have lt := (List.getElem?_eq_some_iff.mp n2_).1
    obtain ⟨most,m1,m2⟩ : ∃ most, n1.name_align.val[(ni : Std.U32).val]? = some most ∧ most.val = a.align := by
      have : (n1.name_align.val.map (·.val))[(ni : Std.U32).val]? = some a.align := by rw [named.name_align,List.getElem?_map,n2_]; rfl
      rw [List.getElem?_map] at this
      exact Option.map_eq_some_iff.mp this
    exact ⟨ni,most,by rw [same1.sec_ni]; exact n1_,by rw [same1.name_align]; exact m1,by have := n3.1; simp only [traitOfH] at this; omega⟩
  · obtain ⟨a,x,_,h1,h2,h3⟩ := named.each j h hj
    rw [same1.sec_ni,h1] at n1_
    cases n1_
    obtain ⟨mt',g1,g2⟩ := mapped_at same1.meta_ n2_
    simp only [Prod.mk.injEq] at g2
    have : (n1.name_meta.val.map (·.flags.val))[(ni : Std.U32).val]? = some x.flags := by rw [named.flags,List.getElem?_map,h2]; rfl
    rw [List.getElem?_map,g1] at this
    have this : mt'.flags.val = x.flags := Option.some.inj this
    rw [g2.1,this]
    exact h3.2.1 1 on
  · obtain ⟨a,x,_,h1,h2,h3⟩ := named.each j h hj
    rw [same1.sec_ni,h1] at n1_
    cases n1_
    rw [same1.name_alloc,named.alloc,List.getElem?_map,h2]
    exact congrArg some (h3.2.2 on)

#print axioms knows_of_named
end bald_layout_bin_merge_finish
