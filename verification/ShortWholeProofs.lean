import ShortProgramProofs

/-! The detailed description of a static program implies the short one. This part is about the program as a whole: no two things share memory,
each thread finds its template, and RELRO covers no data that stays writable. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-! ## No two sections share memory -/

/-- Neighbours are apart, so all are. -/
theorem neighbours_apart : ∀ {xs : List (Nat × Nat)}, ((xs.zip (xs.drop 1)).all fun (s,t) => decide (s.1+s.2 ≤ t.1)) = true →
    xs.Pairwise fun s t => s.1+s.2 ≤ t.1 := by
  intro xs
  induction xs with
  | nil => intro _; exact .nil
  | cons a xs ih =>
    intro ok
    cases xs with
    | nil => simp
    | cons b xs =>
      simp only [List.drop_succ_cons,List.drop_zero,List.zip_cons_cons,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok ih
      have rest := ih ok.2
      refine List.pairwise_cons.mpr ⟨?_,rest⟩
      intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ok.1
      · exact Nat.le_trans ok.1 (Nat.le_trans (Nat.le_add_right _ _) ((List.pairwise_cons.mp rest).1 t mem))

theorem present_nodup : c.present.Pairwise fun p q => p.1 < q.1 := by
  unfold Case.present
  refine List.pairwise_filterMap.mpr ?_
  refine List.Pairwise.imp ?_ List.pairwise_lt_range
  intro i j lt p hp q hq
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hq
  exact lt

theorem mem_present {i base : Nat} : (i,base) ∈ c.present ↔ i < c.program.atoms.size ∧
    c.places.base[(c.program.atoms[i]!.file,c.program.atoms[i]!.data.index)]? = some base := by
  unfold Case.present
  simp only [List.mem_filterMap,List.mem_range,Option.map_eq_some_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨j,lt,b,at_,rfl,rfl⟩
    exact ⟨lt,at_⟩
  · rintro ⟨lt,at_⟩
    exact ⟨i,lt,base,at_,rfl,rfl⟩

/-- What one half of `Case.apart` says. -/
def ApartIf (c : Case) (keep : SystemLink.Contribution → Bool) : Prop :=
  ∀ i a j b, (i,a) ∈ c.present → (j,b) ∈ c.present → i ≠ j → (c.data i).size ≠ 0 → (c.data j).size ≠ 0 → Case.whole (c.data i) = true → Case.whole (c.data j) = true →
    keep (c.data i) = true → keep (c.data j) = true → a+(c.data i).size ≤ b ∨ b+(c.data j).size ≤ a

theorem apart_if {keep : SystemLink.Contribution → Bool}
    (ok : (let spans := (c.present.filterMap fun (i,base) =>
        let d := c.data i
        if d.size != 0 && Case.whole d && keep d then some (base,d.size) else none).mergeSort fun s t => s.1 ≤ t.1
      (spans.zip (spans.drop 1)).all fun (s,t) => decide (s.1+s.2 ≤ t.1)) = true) : ApartIf c keep := by
  dsimp only at ok
  have sorted := neighbours_apart ok
  have sym : ∀ {s t : Nat × Nat}, (s.1+s.2 ≤ t.1 ∨ t.1+t.2 ≤ s.1) → (t.1+t.2 ≤ s.1 ∨ s.1+s.2 ≤ t.1) := fun h => h.symm
  have all := (List.Perm.pairwise_iff sym (List.mergeSort_perm _ _)).mp (sorted.imp fun h => Or.inl h)
  have pairs := (List.pairwise_filterMap.mp all).and present_nodup
  have both : ∀ i a j b, (i,a) ∈ c.present → (j,b) ∈ c.present → i < j → (c.data i).size ≠ 0 → (c.data j).size ≠ 0 → Case.whole (c.data i) = true →
      Case.whole (c.data j) = true → keep (c.data i) = true → keep (c.data j) = true → a+(c.data i).size ≤ b ∨ b+(c.data j).size ≤ a := by
    intro i a j b mi mj lt si sj wi wj ki kj
    obtain ⟨m,hm,em⟩ := List.getElem_of_mem mi
    obtain ⟨n,hn,en⟩ := List.getElem_of_mem mj
    have get := List.pairwise_iff_getElem.mp pairs
    rcases Nat.lt_trichotomy m n with h | h | h
    · have := (get m n hm hn h).1
      rw [em,en] at this
      exact this (a,(c.data i).size) (by simp [si,wi,ki]) (b,(c.data j).size) (by simp [sj,wj,kj])
    · subst h
      rw [em] at en
      cases en
      omega
    · have := (get n m hn hm h).2
      rw [em,en] at this
      dsimp only at this
      omega
  intro i a j b mi mj ne si sj wi wj ki kj
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · exact both i a j b mi mj lt si sj wi wj ki kj
  · exact (both j b i a mj mi gt sj si wj wi kj ki).symm

theorem apart_two (ok : c.apart = true) : ApartIf c (fun d => !(d.zero && d.tls)) ∧ ApartIf c (·.tls) := by
  unfold Case.apart at ok
  dsimp only at ok
  rw [Bool.and_eq_true] at ok
  exact ⟨apart_if ok.1,apart_if ok.2⟩

/-! ## Names -/

theorem ascii_append (a b : String) : ascii (a++b) = ascii a ++ ascii b := by simp [ascii]

theorem ascii_prefix {p n : String} (h : n.startsWith p = true) : (ascii p).isPrefixOf (ascii n) = true := by
  have := String.startsWith_string_iff.mp h
  rw [List.isPrefixOf_iff_prefix]
  exact this.map _

/-- What the detailed description takes for data that only startup writes, the short one does too. -/
theorem settled_name {n : String} (h : SystemLink.outputName n ∈ [".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"]) :
   (families ++ [".data.rel.ro",".bss.rel.ro",".gnu.linkonce.d.rel.ro",".ctors",".dtors",".jcr",".dynamic",".got"].map ascii).any (fun m =>
    ascii n == m || (m ++ [46]).isPrefixOf (ascii n)) = true := by
  have use : ∀ f : String, f ∈ [".preinit_array",".init_array",".fini_array",".data.rel.ro",".bss.rel.ro",".gnu.linkonce.d.rel.ro",".ctors",".dtors",".jcr",".dynamic",".got"] →
      (n == f || n.startsWith (f++".")) = true → (families ++ [".data.rel.ro",".bss.rel.ro",".gnu.linkonce.d.rel.ro",".ctors",".dtors",".jcr",".dynamic",".got"].map ascii).any (fun m =>
        ascii n == m || (m ++ [46]).isPrefixOf (ascii n)) = true := by
    intro f mem hit
    refine List.any_eq_true.mpr ⟨ascii f,by rw [families,← List.map_append]; exact List.mem_map_of_mem mem,?_⟩
    rcases Bool.or_eq_true _ _ ▸ hit with e | e
    · rw [beq_iff_eq.mp e]; simp
    · have := ascii_prefix e
      rw [ascii_append] at this
      rw [show ([46] : List Nat) = ascii "." from by decide,this,Bool.or_true]
  -- The last step turns three names into others.
  have last : ∀ b : String, (match b with
      | ".ctors" => ".init_array" | ".dtors" => ".fini_array" | ".bss.rel.ro" => ".data.rel.ro" | s => s) ∈
        [".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"] →
      b ∈ [".ctors",".dtors",".bss.rel.ro",".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"] := by
    intro b
    split <;> intro h
    · simp
    · simp
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have regular : ∀ f : String, f ∈ [".ctors",".dtors",".bss.rel.ro",".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"] →
      f ∈ [".preinit_array",".init_array",".fini_array",".data.rel.ro",".bss.rel.ro",".gnu.linkonce.d.rel.ro",".ctors",".dtors",".jcr",".dynamic",".got"] := by
    intro f mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    rcases mem with h | h | h | h | h | h | h | h <;> simp only [h,true_or,or_true]
  unfold SystemLink.outputName at h
  dsimp only at h
  have := last _ h
  clear h last
  split at this
  · rename_i f found
    have hit := List.find?_some found
    exact use f (regular f this) hit
  · cases once : List.find? (fun (q : String × String) => n.startsWith q.1) [(".gnu.linkonce.t.",".text"),(".gnu.linkonce.r.",".rodata"),(".gnu.linkonce.d.rel.ro.",".data.rel.ro"),
      (".gnu.linkonce.d.",".data"),(".gnu.linkonce.b.",".bss"),(".gnu.linkonce.td.",".tdata"),(".gnu.linkonce.tb.",".tbss"),
      (".gnu.linkonce.armexidx.",".ARM.exidx"),(".gnu.linkonce.armextab.",".ARM.extab")] with
    | none =>
      rw [once] at this
      exact use n (regular n this) (by simp)
    | some q =>
      rw [once,Option.map_some,Option.getD_some] at this
      have hit := List.find?_some once
      have mem := List.mem_of_find?_eq_some once
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at this
      exact use ".gnu.linkonce.d.rel.ro" (by simp) (Bool.or_eq_true _ _ |>.mpr (.inr hit))

/-! ## The placement -/

/-- Storage for a COMMON name of this size and alignment. -/
structure Storage (d : SystemLink.Contribution) (n : Nat × Nat) : Prop where
  size : d.size = n.1
  align : d.align = max 1 n.2
  zero : d.zero = true
  tls : d.tls = false
  writes : d.writes = true
  code : d.code = false
  whole : Case.whole d = true
  settled : Case.settled d = false
  output : SystemLink.outputName d.name = ".bss"

/-- The layout has the places of the detailed description. `origin` says which section of an input or COMMON name each of its sections is. -/
structure Placed (x : Inputs) (l : Layout) (c : Case) (origin : Nat → (Nat × Nat) ⊕ Name) : Prop where
  once : l.kept.Nodup ∧ l.commons.Nodup
  section_ : ∀ q ∈ l.kept, (x.at_ q).merges = false → (x.at_ q).frames = false →
    ∃ i, (i,l.start q) ∈ c.present ∧ origin i = .inl q ∧ Whole x l c q i ∧ Case.whole (c.data i) = true
  common : ∀ n ∈ l.commons, ∃ i, (i,l.common n) ∈ c.present ∧ origin i = .inr n ∧ Storage (c.data i) (commonSize x n)

namespace Placed
variable {origin : Nat → (Nat × Nat) ⊕ Name}

theorem apart (p : Placed x l c origin) (ok : c.apart = true) : (l.data x).Pairwise fun d e => d.1+d.2.1 ≤ e.1 ∨ e.1+e.2.1 ≤ d.1 := by
  have two := (apart_two ok).1
  -- Each thing in the list is one section of the detailed description.
  have here : ∀ q ∈ l.kept, ∀ d, (let s := x.at_ q; if s.size == 0 || s.merges || s.frames || s.threads && s.zeros then none else some (l.start q,s.size,s.writes)) = some d →
      ∃ i, (i,d.1) ∈ c.present ∧ origin i = .inl q ∧ (c.data i).size = d.2.1 ∧ d.2.1 ≠ 0 ∧ Case.whole (c.data i) = true ∧ (!((c.data i).zero && (c.data i).tls)) = true := by
    intro q mem d eq
    dsimp only at eq
    split at eq
    · cases eq
    · rename_i no
      cases eq
      simp only [Bool.not_eq_true,Bool.or_eq_false_iff,beq_eq_false_iff_ne] at no
      obtain ⟨⟨⟨size,merges⟩,frames⟩,solid⟩ := no
      obtain ⟨i,at_,from_,w,whole⟩ := p.section_ q mem merges frames
      refine ⟨i,at_,from_,w.size,size,whole,?_⟩
      rw [w.zero,w.tls,Bool.and_comm,solid]
      rfl
  have there : ∀ n ∈ l.commons, ∃ i, (i,l.common n) ∈ c.present ∧ origin i = .inr n ∧ (c.data i).size = (commonSize x n).1 ∧
      Case.whole (c.data i) = true ∧ (!((c.data i).zero && (c.data i).tls)) = true := by
    intro n mem
    obtain ⟨i,at_,from_,s⟩ := p.common n mem
    exact ⟨i,at_,from_,s.size,s.whole,by rw [s.tls]; simp⟩
  unfold Layout.data
  refine List.pairwise_append.mpr ⟨List.pairwise_filterMap.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
  · refine p.once.1.imp_of_mem ?_
    intro q r mq mr ne d hd e he
    obtain ⟨i,a1,a2,a3,a4,a5,a6⟩ := here q mq d hd
    obtain ⟨j,b1,b2,b3,b4,b5,b6⟩ := here r mr e he
    rw [← a3,← b3]
    exact two i d.1 j e.1 a1 b1 (by rintro rfl; rw [a2] at b2; cases b2; exact ne rfl) (a3.symm ▸ a4) (b3.symm ▸ b4) a5 b5 a6 b6
  · refine (p.once.2.filter _).imp_of_mem ?_
    intro m n mm mn ne
    obtain ⟨mm,sm⟩ := List.mem_filter.mp mm
    obtain ⟨mn,sn⟩ := List.mem_filter.mp mn
    simp only [bne_iff_ne] at sm sn
    obtain ⟨i,a1,a2,a3,a5,a6⟩ := there m mm
    obtain ⟨j,b1,b2,b3,b5,b6⟩ := there n mn
    dsimp only
    rw [← a3,← b3]
    exact two i _ j _ a1 b1 (by rintro rfl; rw [a2] at b2; cases b2; exact ne rfl) (a3.symm ▸ sm) (b3.symm ▸ sn) a5 b5 a6 b6
  · intro d hd e he
    obtain ⟨q,mq,hd⟩ := List.mem_filterMap.mp hd
    obtain ⟨n,mn,rfl⟩ := List.mem_map.mp he
    obtain ⟨mn,sn⟩ := List.mem_filter.mp mn
    simp only [bne_iff_ne] at sn
    obtain ⟨i,a1,a2,a3,a4,a5,a6⟩ := here q mq d hd
    obtain ⟨j,b1,b2,b3,b5,b6⟩ := there n mn
    dsimp only
    rw [← a3,← b3]
    exact two i _ j _ a1 b1 (by rintro rfl; rw [a2] at b2; cases b2) (a3.symm ▸ a4) (b3.symm ▸ sn) a5 b5 a6 b6

theorem threadsApart (p : Placed x l c origin) (ok : c.apart = true) (plain : ∀ q ∈ l.kept, (x.at_ q).threads = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false) :
    (l.kept.filter fun q => (x.at_ q).threads && (x.at_ q).size != 0).Pairwise fun p q =>
      l.start p+(x.at_ p).size ≤ l.start q ∨ l.start q+(x.at_ q).size ≤ l.start p := by
  refine (p.once.1.filter _).imp_of_mem ?_
  intro q r mq mr ne
  obtain ⟨mq,sq⟩ := List.mem_filter.mp mq
  obtain ⟨mr,sr⟩ := List.mem_filter.mp mr
  simp only [Bool.and_eq_true,bne_iff_ne] at sq sr
  obtain ⟨i,a1,a2,w,a3⟩ := p.section_ q mq (plain q mq sq.1).1 (plain q mq sq.1).2
  obtain ⟨j,b1,b2,v,b3⟩ := p.section_ r mr (plain r mr sr.1).1 (plain r mr sr.1).2
  rw [← w.size,← v.size]
  exact (apart_two ok).2 i _ j _ a1 b1 (by rintro rfl; rw [a2] at b2; cases b2; exact ne rfl) (by rw [w.size]; exact sq.2) (by rw [v.size]; exact sr.2) a3 b3
    (w.tls.trans sq.1) (v.tls.trans sr.1)

/-- There is at most one header of some kinds. -/
theorem only (h : Alone c β) (pages : c.pages = true) {k : Nat} (kind : k ∈ [2,7,0x6474e552]) {g : Header} (mem : g ∈ headers c.bytes) (is : g.kind = k) :
    (headers c.bytes).filter (·.kind == k) = [g] := by
  unfold Case.pages at pages
  simp only [Bool.and_eq_true] at pages
  have := List.all_eq_true.mp pages.2 k kind
  rw [h.reads.segments,List.filter_map,List.length_map,decide_eq_true_eq] at this
  change ((headers c.bytes).filter (·.kind == k)).length ≤ 1 at this
  have at_ : g ∈ (headers c.bytes).filter (·.kind == k) := List.mem_filter.mpr ⟨mem,by simpa using is⟩
  generalize (headers c.bytes).filter (·.kind == k) = fs at this at_ ⊢
  cases fs with
  | nil => cases at_
  | cons a fs => cases fs with
    | nil => rw [List.mem_singleton.mp at_]
    | cons b fs => simp only [List.length_cons] at this; omega

/-- Every thread-local section lies in the template. -/
theorem threads (h : Alone c β) (p : Placed x l c origin) (pages : c.pages = true) (heads : c.headers = true)
    (plain : ∀ q ∈ l.kept, (x.at_ q).threads = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false) :
    ∀ q ∈ l.kept, let s := x.at_ q
      s.threads = true → s.size ≠ 0 → ∃ t ∈ template (image c β).headers, t.address % max 1 t.align = 0 ∧ t.align % max 1 s.align = 0 ∧
        t.address+(if s.zeros then t.stored else 0) ≤ l.start q ∧ l.start q+s.size ≤ t.address+(if s.zeros then t.size else t.stored) := by
  intro q mem
  dsimp only
  intro tls some_
  obtain ⟨i,_,_,w,_⟩ := p.section_ q mem (plain q mem tls).1 (plain q mem tls).2
  have ok := holds_threaded w.holds (by rw [w.size]; exact some_) (by rw [w.tls]; exact tls)
  unfold Case.threaded View.template at ok
  rw [h.reads.access] at ok
  obtain ⟨⟨a,stored,size,align⟩,at_,ok⟩ := any_some ok
  obtain ⟨⟨s,f,al⟩,at_,e⟩ := Option.map_eq_some_iff.mp at_
  cases e
  have is := List.find?_some at_
  obtain ⟨t,mt,e⟩ := List.mem_map.mp (List.mem_of_find?_eq_some at_)
  cases e
  have is : t.kind = 7 := by simpa [Header.segment] using is
  have one := only h pages (k := 7) (by simp) mt is
  refine ⟨t,by rw [image_headers]; change Short.template (headers c.bytes) = some t; unfold Short.template; rw [one],?_⟩
  unfold Case.headers at heads
  simp only [Bool.and_eq_true] at heads
  have mine := List.all_eq_true.mp heads.2 (t.segment,t.flags,t.align) (by rw [h.reads.access]; exact List.mem_map_of_mem mt)
  simp only [Header.segment,is] at mine ok
  rw [w.contents.align,w.zero,w.size] at ok
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at mine ok
  obtain ⟨⟨_,low⟩,start⟩ := mine.1.1.2.resolve_left (by simp)
  refine ⟨by rw [Nat.max_eq_right (by omega)]; exact start,ok.1,?_⟩
  have here := ok.2
  cases zeros : (x.at_ q).zeros <;> rw [zeros] at here <;> simpa using here

/-- The pages that become read-only have nothing that the program still writes. -/
theorem protected_ (h : Alone c β) (p : Placed x l c origin) (pages : c.pages = true) (ok : c.guarded = true)
    (plain : ∀ q ∈ l.kept, (x.at_ q).writes = true → (x.at_ q).merges = false ∧ (x.at_ q).frames = false) :
    ∀ g ∈ (image c β).headers, g.kind = 0x6474e552 →
      let first := g.address/page*page
      let last := (g.address+g.size)/page*page
      let free := fun a n => n = 0 ∨ last ≤ first ∨ a+n ≤ first ∨ last ≤ a
      (∀ q ∈ l.kept, let s := x.at_ q
        s.writes = true → s.settled = false → free (l.start q) s.size) ∧ ∀ n ∈ l.commons, free (l.common n) (commonSize x n).1 := by
  intro g mem is
  rw [image_headers] at mem
  have one := only h pages (k := 0x6474e552) (by simp) mem is
  have sealed_ : c.sealed = some (g.address/4096*4096,(g.address+g.size)/4096*4096) := by
    unfold Case.sealed
    rw [h.reads.segments,List.find?_map]
    have : (headers c.bytes).find? ((fun s => s.kind == 0x6474e552) ∘ Header.segment) = some g := by
      change (headers c.bytes).find? (fun g => g.kind == 0x6474e552) = some g
      rw [← List.head?_filter,one]
      rfl
    rw [this]
    rfl
  unfold Case.guarded at ok
  rw [sealed_] at ok
  dsimp only at ok
  split at ok
  · cases ok
  simp only [Bool.and_eq_true] at ok
  have all := List.all_eq_true.mp ok.1.1
  clear ok
  refine ⟨fun q mq => ?_,fun n mn => ?_⟩
  · dsimp only
    intro writes open_
    obtain ⟨i,at_,_,w,whole⟩ := p.section_ q mq (plain q mq writes).1 (plain q mq writes).2
    have := all _ at_
    dsimp only at this
    have no : Case.settled (c.data i) = false := by
      rw [Bool.eq_false_iff]
      intro yes
      have : (x.at_ q).settled = true := by
        unfold Section.settled
        rw [w.contents.name,← w.contents.tls]
        unfold Case.settled at yes
        simp only [Bool.or_eq_true] at yes
        rcases yes with (tls | array) | other
        · rw [tls,Bool.true_or]
        · rw [settled_name (by simpa [Case.arrays] using Or.imp_right (Or.imp_right Or.inl) (by simpa [Case.arrays] using array)),Bool.or_true]
        · rw [settled_name (by simp only [List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] at other ⊢; rcases other with h | h <;> simp [h]),Bool.or_true]
      rw [this] at open_
      cases open_
    have tls : (c.data i).tls = false := by
      unfold Case.settled at no
      simp only [Bool.or_eq_false_iff] at no
      exact no.1.1
    rw [no,tls,whole,w.writes,writes,w.size] at this
    simpa [page,or_assoc] using this
  · obtain ⟨i,at_,_,s⟩ := p.common n mn
    have := all _ at_
    dsimp only at this
    rw [s.settled,s.tls,s.whole,s.writes,s.size] at this
    simpa [page,or_assoc] using this

/-! ## COMMON storage -/

/-- COMMON storage is clear, aligned, and the program can write it but not run it. -/
theorem storage (h : Alone c β) (p : Placed x l c origin) (sections : c.sections = true) (split : ∀ g ∈ loads c.bytes, g.size ≠ 0 → g.flags &&& 3 ≠ 3) :
    ∀ n ∈ l.commons, l.common n % max 1 (commonSize x n).2 = 0 ∧ ∀ i < (commonSize x n).1,
      (image c β).memory (l.common n+i) = some (.byte 0) ∧ (image c β).access (l.common n+i) % 8 = 6 := by
  intro n mn
  obtain ⟨i,at_,_,s⟩ := p.common n mn
  have holds : c.holds i (l.common n) = true := by
    have := List.all_eq_true.mp sections _ at_
    simpa [s.whole] using this
  refine ⟨by rw [← s.align]; exact holds_align holds,fun j lt => ?_⟩
  have some_ : (c.data i).size ≠ 0 := by rw [s.size]; omega
  obtain ⟨clear,still⟩ := holds_zero holds some_ s.zero s.tls
  rw [s.size] at clear still
  constructor
  · rw [h.still_byte (h.still still) lt,zeros_mapped h.reads h.loads clear lt]
    rfl
  · have access := holds_access holds some_ (by rw [s.tls,Bool.and_false])
    rw [s.writes,s.code,s.size] at access
    obtain ⟨g,mem,flags,low,high⟩ := allows_header h.reads access
    have : (image c β).access (l.common n+j) = g.flags := by rw [image_access]; exact access_header h.loads mem (by omega) (by omega)
    rw [this]
    have no := split g mem (by omega)
    have mask : ∀ m, 7 &&& m = m → g.flags &&& m = (g.flags % 8) &&& m := fun m eq => by
      rw [show g.flags % 8 = g.flags &&& 7 from (Nat.and_two_pow_sub_one_eq_mod g.flags 3).symm,Nat.and_assoc,eq]
    rw [mask _ (by decide)] at flags no
    have small : g.flags % 8 < 8 := Nat.mod_lt _ (by decide)
    generalize g.flags % 8 = f at flags no small ⊢
    exact (by decide : ∀ f < 8, f &&& 6 = 6 → f &&& 3 ≠ 3 → f = 6) f small flags no

/-- The kept sections are different sections of the inputs that take part. -/
theorem aligned (p : Placed x l c origin) : ∀ q ∈ l.kept, (x.at_ q).merges = false → (x.at_ q).frames = false → ∀ i < (x.at_ q).size, l.omits q.1 q.2 i = false → i % max 1 (x.at_ q).align = 0 →
    i = 0 ∨ cut x[q.1]! (x.at_ q) i = true → l.place q.1 q.2 i % max 1 (x.at_ q).align = 0 := by
  intro q mq merges frames
  obtain ⟨_,_,_,w,_⟩ := p.section_ q mq merges frames
  exact w.aligned

end Placed

end Short
