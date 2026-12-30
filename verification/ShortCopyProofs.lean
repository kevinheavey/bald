import ShortCopyAgree
import ShortLaidProofs

/-! A program has the copies of variables that the short description asks for (`Copied`). -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open CoreLink (letters)
open Relr

variable {x : Inputs} {c : Case} {moves : Bool} {r : Request}

theorem Agree.unprotected_iff {b : ByteArray} {a n : Nat} : Agree.unprotected b a n = true ↔ Unprotected b a n := by
  unfold Agree.unprotected Unprotected
  simp only [List.all_eq_true,Bool.or_eq_true,bne_iff_ne,decide_eq_true_eq]
  refine forall_congr' fun h => forall_congr' fun _ => ?_
  constructor
  · intro ok is; have := ok.resolve_left fun no => no is; simpa [or_assoc] using this
  · intro ok
    by_cases is : h.kind = 0x6474e552
    · exact .inr (by simpa [or_assoc] using ok is)
    · exact .inl is

namespace Loaded

/-- The size of a copy is that of its row. -/
theorem copy_size (h : Loaded c moves) {e : SystemLink.Entry} (code : e.code = 5) {s : View.Symbol} (at_ : c.view.symbol c.bytes e.row = some s) :
    c.view.written c.bytes e = (nameRow c.bytes e.row).size := by
  have request : c.view.machine.request e.code = some .copy := by rw [(linked_reads h.read).machine,code]; decide
  have same : c.view.written c.bytes e = ((c.view.attributes c.bytes e.row).map (·.2.2)).getD 0 := by
    unfold View.written View.attributes
    rw [request]
    dsimp only
    cases c.view.tags.lookup 6 with
    | none => rfl
    | some t =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases c.view.offset c.bytes (t+c.view.machine.format.symbol*e.row) c.view.machine.format.symbol <;> rfl
  have some_ : (c.view.attributes c.bytes e.row).isSome = true := by
    unfold View.symbol at at_
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at at_
    obtain ⟨t,tag6,p,off,_⟩ := at_
    unfold View.attributes
    simp [tag6,off]
  obtain ⟨⟨info,other,n⟩,at_⟩ := Option.isSome_iff_exists.mp some_
  rw [same,at_,(linked_attributes h.mappable h.read at_).2.2.2]
  rfl

/-- What the detailed description leaves open after the loader is done stays writable. -/
theorem open_unprotected (h : Loaded c moves) (pages : c.pages = true) {a n : Nat}
    (ok : (c.sealed.all fun (p,q) => decide (q ≤ p) || decide (a+n ≤ p) || decide (q ≤ a)) = true) : Unprotected c.bytes a n := by
  intro g mg kind
  have segments := (linked_reads h.read).segments
  -- There is only one such header.
  have found : c.view.segments.find? (·.kind == 0x6474e552) = some g.segment := by
    have few : (c.view.segments.filter (·.kind == 0x6474e552)).length ≤ 1 := by
      unfold Case.pages at pages
      simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pages
      exact pages.2 _ (by simp)
    have mem : g.segment ∈ c.view.segments.filter (·.kind == 0x6474e552) :=
      List.mem_filter.mpr ⟨by rw [segments]; exact List.mem_map_of_mem mg,by simp [Header.segment,kind]⟩
    rw [← List.head?_filter]
    generalize c.view.segments.filter (·.kind == 0x6474e552) = all at few mem
    cases all with
    | nil => cases mem
    | cons q qs =>
      cases qs with
      | nil => rw [List.mem_singleton.mp mem]; rfl
      | cons _ _ => simp at few
  unfold Case.sealed at ok
  rw [found] at ok
  simp only [Option.map_some,Option.all_some,Bool.or_eq_true,decide_eq_true_eq,Header.segment] at ok
  unfold page
  simpa [or_assoc] using ok

/-- **The program has a copy of the variable as the short description asks for.** Its address, size, access and protection come from the detailed description. -/
theorem copied_ (h : Loaded c moves) (o : OrderedCase c) (t : PlainTables c) (guarded : c.guarded = true) (pages : c.pages = true) (shared : c.shared = r.shared)
    (agree : Agree.copies (Agree.exporting x r c) c (Agree.refers x) = true) : ∀ e ∈ entries c.bytes, e.kind = 5 → Copied x r c.bytes e := by
  intro e me five
  have readable := t.readable o.loaded o.requests
  have one : Agree.copy (Agree.exporting x r c) c (Agree.refers x) e = true :=
    List.all_eq_true.mp agree e (List.mem_filter.mpr ⟨me,by simp [five]⟩)
  unfold Agree.copy at one
  simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at one
  obtain ⟨⟨⟨alone,place⟩,site⟩,source⟩ := one
  obtain ⟨f,at_site,site⟩ := (Option.any_eq_true ..).mp site
  simp only [Bool.and_eq_true,beq_iff_eq] at site
  obtain ⟨code,row⟩ := site
  obtain ⟨⟨u,d⟩,found,one⟩ := (Option.any_eq_true ..).mp source
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at one
  obtain ⟨⟨⟨⟨shown,sort_⟩,lends⟩,fixed⟩,spread⟩ := one
  obtain ⟨l,_,lends⟩ := List.any_eq_true.mp lends
  obtain ⟨i,_,lends⟩ := List.any_eq_true.mp lends
  unfold Agree.lends at lends
  simp only [Bool.and_eq_true,beq_iff_eq,Array.all_eq_true_iff_forall_mem,Bool.or_eq_true,Bool.not_eq_true'] at lends
  obtain ⟨⟨⟨⟨value,whole⟩,copied⟩,align⟩,sizes⟩ := lends
  -- The detailed description of this copy.
  unfold Case.copied at copied
  dsimp only at copied
  rw [at_site,whole] at copied
  simp only [Option.any_some,Bool.and_eq_true] at copied
  obtain ⟨s,at_,copied⟩ := (Option.any_eq_true ..).mp copied.2
  simp only [Bool.and_eq_true,beq_iff_eq,beq_self_eq_true,ite_true] at copied
  obtain ⟨⟨⟨⟨⟨here,allowed⟩,aligned⟩,_⟩,lent⟩,_⟩ := copied
  obtain ⟨w,mw,lent⟩ := Array.any_eq_true'.mp lent
  simp only [Bool.and_eq_true,beq_iff_eq,bne_self_eq_false,Bool.false_and,Bool.or_false] at lent
  obtain ⟨⟨⟨⟨⟨defined,same⟩,name⟩,size⟩,seen⟩,_⟩ := lent
  have both := linked_symbol h.mappable h.read at_
  have facts : s.name = (nameRow c.bytes f.row).name ∧ s.value = (nameRow c.bytes f.row).value := by
    cases table : tag c.bytes 0x6ffffff0 with
    | none => exact ⟨(both.2 table).1,(both.2 table).2.2.1⟩
    | some _ => obtain ⟨_,q⟩ := both.1 (by rw [table]; rfl); exact ⟨q.name,q.value⟩
  have written := h.copy_size code at_
  rw [row] at facts written
  have extent : d.size = (nameRow c.bytes e.symbol).size := by
    have := (sizes w mw).resolve_left (by simp [defined,same,name,facts.1])
    rw [← this,size,written]
  rw [written] at allowed
  -- glibc finds the row.
  unfold Case.found at seen
  simp only [Bool.and_eq_true] at seen
  obtain ⟨⟨info,other,n⟩,attributes,seen⟩ := (Option.any_eq_true ..).mp seen.1
  have attributes := linked_attributes h.mappable h.read attributes
  rw [row] at attributes
  simp only [Bool.and_eq_true] at seen
  refine ⟨shared ▸ alone,place,?_,?_,facts.2.symm.trans here,(u,d),found,shown,sort_,extent,?_,?_,?_,?_⟩
  · rw [attributes.2.2.1]
    have := seen.1.2
    simpa using this
  · rw [attributes.1]
    have := seen.1.1
    intro z
    rw [z] at this
    cases this
  · -- The alignment of the library's variable.
    have divides : Nat.gcd (alignmentAt u.bytes d.value) d.value ∣ e.site := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero align) (Nat.dvd_of_mod_eq_zero aligned)
    exact Nat.mod_eq_zero_of_dvd divides
  · -- The program can read and write it, and no segment that it can write has code.
    intro j lt
    obtain ⟨g,mg,flags,low,high⟩ := allows_header (linked_reads h.read) allowed
    have flagged : access c.bytes (e.site+j) = g.flags := by
      unfold access
      rw [covers_only h.mappable mg (covers_inside (by omega) (by omega))]
      rfl
    rw [flagged]
    have heads := o.headers
    unfold Case.headers at heads
    simp only [Bool.and_eq_true] at heads
    obtain ⟨mem,one⟩ := mem_loads.mp mg
    have mine := List.all_eq_true.mp heads.2 (g.segment,g.flags,g.align) (by rw [(linked_reads h.read).access]; exact List.mem_map_of_mem mem)
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,Header.segment] at mine
    have mine := mine.1.1.1.1.1.1
    have apart : g.flags &&& 3 ≠ 3 := by
      rcases mine with (no | zero) | both
      · exact absurd one no
      · omega
      · exact both.1
    have low3 : ∀ m < 8, m &&& 6 = 6 → m &&& 3 ≠ 3 → m = 6 := by decide
    have cut : ∀ k, k &&& 7 = k → (g.flags%8) &&& k = g.flags &&& k := by
      intro k e
      rw [show g.flags%8 = g.flags &&& 7 from (Nat.and_two_pow_sub_one_eq_mod g.flags 3).symm,Nat.and_assoc,Nat.and_comm 7 k,e]
    exact low3 _ (Nat.mod_lt _ (by decide)) (by rw [cut 6 (by decide)]; exact flags) (by rw [cut 3 (by decide)]; exact apart)
  · intro writes free_
    obtain ⟨g,mg,rfl⟩ := h.entry_of me
    have request : c.view.machine.request g.code = some .copy := by rw [(linked_reads h.read).machine,show g.code = 5 from five]; decide
    refine h.open_unprotected pages ?_
    unfold Case.guarded at guarded
    dsimp only at guarded
    split at guarded
    · rw [Option.isNone_iff_eq_none.mp guarded]; rfl
    · simp only [Bool.and_eq_true,List.all_eq_true] at guarded
      have mine := guarded.2 g mg
      rw [request] at mine
      obtain ⟨s',at_'⟩ := Option.isSome_iff_exists.mp (show (c.view.symbol c.bytes g.row).isSome = true by
        have : g.row = f.row := row.symm
        rw [this,at_]; rfl)
      rw [h.copy_size five at_'] at mine
      rcases Bool.or_eq_true_iff.mp mine with yes | no
      · exact yes
      · exfalso
        have twin : s' = s := by
          have : g.row = f.row := row.symm
          rw [this,at_] at at_'
          exact (Option.some.inj at_').symm
        subst twin
        rw [at_'] at no
        obtain ⟨lib,ml,no⟩ := Array.any_eq_true'.mp no
        obtain ⟨v,mv,no⟩ := Array.any_eq_true'.mp no
        simp only [Bool.and_eq_true,beq_iff_eq] at no
        unfold Agree.fixed at fixed
        simp only [Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne] at fixed
        rcases fixed with (all | no') | no'
        · have := Array.all_eq_true_iff_forall_mem.mp (Array.all_eq_true_iff_forall_mem.mp all lib ml) v mv
          simp only [Bool.not_eq_true'] at this
          rw [no.1.1,show letters v.name = (nameRow c.bytes (asFixup g).symbol).name from no.1.2.trans facts.1,no.2] at this
          simp at this
        · exact no' writes
        · rw [← extent] at free_
          rw [Agree.unprotected_iff.mpr free_] at no'
          cases no'
  · intro q mq defines at_v kind
    have one := List.all_eq_true.mp spread q mq
    simp only [Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at one
    obtain ⟨small,names⟩ := one.resolve_left (by simp [defines,at_v,kind])
    refine ⟨extent ▸ small,fun n mn own supplier needed => ?_⟩
    rcases names n mn with ((no | no) | no) | leads
    · have no : (ownDefinition x n).isSome = true := no
      rw [own] at no
      cases no
    · rw [show (Agree.exporting x r c).supplied n = supplied x n from rfl,supplier] at no
      simp at no
    · rw [Bool.or_eq_false_iff] at no
      rcases needed with one | ⟨o',mo,w',mw',bind,name'⟩
      · simp [one] at no
      · have : Agree.refers x n = true := Array.any_eq_true'.mpr ⟨o',mo,Array.any_eq_true'.mpr ⟨w',mw',by simp [bind,name']⟩⟩
        rw [this] at no
        cases no.2
    · obtain ⟨j,inside,leads⟩ := List.any_eq_true.mp leads
      simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,bne_iff_ne] at leads
      obtain ⟨⟨⟨⟨called,there⟩,at_e⟩,version⟩,hidden⟩ := leads
      obtain ⟨u',mu,mj⟩ := h.defined_found o.hashed t.tagged readable (List.mem_range.mp inside) there
      exact ⟨u',mu,j,called ▸ mj,there,at_e,version,fun yes => hidden.resolve_left (by rw [yes]; decide)⟩

end Loaded
end Short
