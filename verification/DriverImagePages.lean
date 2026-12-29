import DriverMappedHeaders
import DriverProtectPairCore
import DynPlaceMir

/-! Page checks for the GNU pair. The inputs are projections of
DriverProductionHeaders.Readback, DriverHeaderRows.Emitted and the
Sited and Alone proofs for the same placement. No reference addresses
or section sizes enter the argument. -/
namespace LinkReference.Equivalence.DriverImagePages
open SystemLink SystemLink.Meaning Relr.Dynamic.Place.Mir DriverProtectPair

/-- The exclusive end can equal the next page boundary. Even one byte
past that boundary consumes the entire next page. -/
theorem boundary_iff (stop start : Nat) :
    Relr.Dynamic.Place.Mir.up stop 4096 ≤ start ↔ alignUp stop 4096 ≤ start / 4096 * 4096 := by
  simp only [Relr.Dynamic.Place.Mir.up,skew,Nat.zero_mod,Nat.add_zero,alignUp,show (4096 : Nat) ≠ 0 by decide,ite_false]
  split <;> omega

def Before (p q : Program) : Prop :=
  Relr.Dynamic.Place.Mir.up (p.segment.vaddr + p.segment.memsz) 4096 ≤ q.segment.vaddr

/-- Count the unclassified rows without prescribing their position. -/
private theorem capacity (ps : List Program) (k : Nat) (other : k ≠ 1) :
    (ps.filter (·.segment.kind == 1)).length +
      (ps.filter (·.segment.kind == k)).length ≤ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    by_cases load : p.segment.kind = 1
    · simp [load,Ne.symm other]
      omega
    · by_cases hit : p.segment.kind = k <;> simp [load,hit,other] <;> omega

variable {b : ByteArray} {ps : List Program}

/-- The pair has exactly three LOADs. The fourth row alone cannot
duplicate any of PT_DYNAMIC, PT_TLS or PT_GNU_RELRO. -/
theorem unique (four : Relr.Elf.number b 56 2 = 4)
    (loaded : (loads b).filter (·.segment.kind == 1) = ps)
    (perm : ps.map (·.flags) = [4,5,6]) (k : Nat) (other : k ≠ 1) :
    ((segments b).filter (·.kind == k)).length ≤ 1 := by
  have three := congrArg List.length perm
  rw [List.length_map] at three
  have n : (loads b).length = 4 := by simp [loads,four]
  have bound := capacity (loads b) k other
  rw [loaded,n,three] at bound
  rw [segments,List.filter_map,List.length_map]
  exact Nat.le_of_add_le_add_left (show 3 + _ ≤ 3 + 1 from bound)

private theorem triple (perm : ps.map (·.flags) = [4,5,6]) :
    ∃ r x w, ps = [r,x,w] ∧ r.flags = 4 ∧ x.flags = 5 ∧ w.flags = 6 := by
  match ps with
  | [r,x,w] => exact ⟨r,x,w,rfl,by simpa using perm⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at perm

/-- The native RX and RW loads cannot touch the same page. Include
non-LOAD rows in the actual access list, wherever they were emitted. -/
theorem permissions (headers : DriverOpenStatic.Headers b)
    (loaded : (loads b).filter (·.segment.kind == 1) = ps)
    (perm : ps.map (·.flags) = [4,5,6]) (alone : ps.Pairwise Before) :
    wx (DriverLoadAlign.rows b) = true := by
  obtain ⟨r,x,w,rfl,fr,fx,fw⟩ := triple perm
  have xw : Before x w := (List.pairwise_cons.mp
    (List.pairwise_cons.mp alone).2).1 _ List.mem_cons_self
  have gap := Nat.le_trans (CoreLink.Layout.le_alignUp _ _) ((boundary_iff ..).mp xw)
  rw [DriverMappedHeaders.access headers,wx,List.all_eq_true]
  intro h m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true]
  by_cases lp : p.segment.kind = 1
  · by_cases xp : p.flags &&& 1 = 0
    · exact .inl (.inr xp)
    refine .inr ?_
    intro t mt
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mt
    by_cases lq : q.segment.kind = 1
    · by_cases wq : q.flags &&& 2 = 0
      · exact .inl (.inl (.inr wq))
      have mp : p ∈ [r,x,w] := by rw [← loaded]; exact List.mem_filter.mpr ⟨hp,by simp [lp]⟩
      have mq : q ∈ [r,x,w] := by rw [← loaded]; exact List.mem_filter.mpr ⟨hq,by simp [lq]⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mp mq
      obtain rfl : p = x := by
        rcases mp with e|e|e
        · exact False.elim (xp (by rw [e,fr]; decide))
        · exact e
        · exact False.elim (xp (by rw [e,fw]; decide))
      obtain rfl : q = w := by
        rcases mq with e|e|e
        · exact False.elim (wq (by rw [e,fr]; decide))
        · exact False.elim (wq (by rw [e,fx]; decide))
        · exact e
      exact .inl (.inr (decide_eq_true gap))
    · exact .inl (.inl (.inl lq))
  · exact .inl (.inl lp)

/-- Use the actual File.open result, including when supplied by the
universal quantifier of DriverScopeJoin.Image.fields. -/
theorem pages (headers : DriverOpenStatic.Headers b)
    (four : Relr.Elf.number b 56 2 = 4)
    (loaded : (loads b).filter (·.segment.kind == 1) = ps)
    (perm : ps.map (·.flags) = [4,5,6])
    (page : ∀ h ∈ ps, h.segment.offset % 4096 = h.segment.vaddr % 4096)
    (low : ∀ h ∈ ps, h.segment.vaddr + h.segment.memsz < 2^47)
    (alone : ps.Pairwise Before)
    {point : Nat} {f : File} (read : File.open b (some (point,point)) = .ok f)
    (p : Selection) (w : Places) : (Case.mk p w f).pages = true := by
  obtain ⟨g,ok,_,_,seen,_⟩ := headers.opened point
  obtain rfl : g = f := Except.ok.inj (ok.symm.trans read)
  have rows : (segments b).filter (·.kind == 1) = ps.map Program.segment := by
    rw [segments,List.filter_map,← loaded]
    rfl
  simp only [Case.pages,Case.view,seen,rows,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,fun k m => unique four loaded perm k (by simp at m; omega)⟩
  · intro s m
    obtain ⟨h,mem,rfl⟩ := List.mem_map.mp m
    exact ⟨page h mem,Nat.le_of_lt (low h mem)⟩
  · obtain ⟨r,x,w,rfl,_⟩ := triple perm
    have rx := (List.pairwise_cons.mp alone).1 _ List.mem_cons_self
    have xw := (List.pairwise_cons.mp (List.pairwise_cons.mp alone).2).1 _ List.mem_cons_self
    change ∀ t ∈ [(r.segment,x.segment),(x.segment,w.segment)], _
    intro t m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact (boundary_iff ..).mp rx
    · exact (boundary_iff ..).mp xw

#print axioms permissions
#print axioms pages
end LinkReference.Equivalence.DriverImagePages
