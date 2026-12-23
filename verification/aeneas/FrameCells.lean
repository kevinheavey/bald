import LinkReferenceUnwind

/-! The cells that the reference writes for some CIEs with their FDEs and for the `.eh_frame_hdr`, without loops. -/
open LinkObjects LinkObjects.Unwind LinkPlan LinkLayout Relr.Elf Relr.Elf.Objects LinkReference LinkReference.Frames
namespace FrameCells

/-- The value of `relative`, when it has one. -/
def offset (dest base : Nat) : Nat := Form.signed.bits ((dest : Int)-base)

theorem relative_value {dest base v : Nat} (h : Frames.relative dest base = .ok v) : v = offset dest base := by
  cases c : (decide (-2147483648 ≤ (dest : Int)-base) && decide ((dest : Int)-base < 2147483648)) with
  | false => simp only [Frames.relative,c] at h; cases h
  | true =>
  simp only [Frames.relative,c] at h
  have result : (pure (Form.signed.bits ((dest : Int)-base)) : ResultOf Nat) = .ok v := h
  simp only [pure,Except.pure,Except.ok.injEq] at result
  exact result.symm

/-- The four words and the instructions of the FDE at `off`, whose CIE is at `origin`. -/
def record (base file origin off : Nat) (r : Live) : List Cell :=
  [⟨file+off,4,16+r.instructions.length-4⟩,⟨file+off+4,4,off+4-origin⟩,⟨file+off+8,4,offset r.span.start (base+off+8)⟩,
    ⟨file+off+12,4,r.span.size⟩] ++ literalCells (file+off+16) r.instructions

/-- The FDEs one after another from `off`. -/
def records (base file origin : Nat) : Nat → List Live → List Cell
  | _, [] => []
  | off, r :: rs => record base file origin off r ++ records base file origin (off+(16+r.instructions.length)) rs

/-- Where the FDEs that start at `off` end. -/
def stop : Nat → List Live → Nat
  | off, [] => off
  | off, r :: rs => stop (off+(16+r.instructions.length)) rs

/-- The range and address of each FDE. -/
def rows (base : Nat) : Nat → List Live → List Unwind.Row
  | _, [] => []
  | off, r :: rs => ⟨r.span,base+off⟩ :: rows base (off+(16+r.instructions.length)) rs

/-- Every FDE reaches its code. -/
def Reach (base : Nat) : Nat → List Live → Prop
  | _, [] => True
  | off, r :: rs => (∃ v, Frames.relative r.span.start (base+off+8) = .ok v) ∧ Reach base (off+(16+r.instructions.length)) rs

/-- The CIEs from `off` on, each before its FDEs. A CIE without FDEs is left out. -/
def groupCells (base file : Nat) : Nat → List Group → List Cell
  | _, [] => []
  | off, g :: gs => if g.records.isEmpty then groupCells base file off gs else
      literalCells (file+off) g.cie ++ records base file off (off+g.cie.length) g.records ++
        groupCells base file (stop (off+g.cie.length) g.records) gs

def groupStop : Nat → List Group → Nat
  | off, [] => off
  | off, g :: gs => if g.records.isEmpty then groupStop off gs else groupStop (stop (off+g.cie.length) g.records) gs

def groupRows (base : Nat) : Nat → List Group → List Unwind.Row
  | _, [] => []
  | off, g :: gs => if g.records.isEmpty then groupRows base off gs else
      rows base (off+g.cie.length) g.records ++ groupRows base (stop (off+g.cie.length) g.records) gs

def GroupReach (base : Nat) : Nat → List Group → Prop
  | _, [] => True
  | off, g :: gs => if g.records.isEmpty then GroupReach base off gs else
      Reach base (off+g.cie.length) g.records ∧ GroupReach base (stop (off+g.cie.length) g.records) gs

/-- The rows of the search table from row `i`. -/
def table (hdr p : Nat) : Nat → List Unwind.Row → List Cell
  | _, [] => []
  | i, r :: rs => ⟨p+12+8*i,4,offset r.span.start hdr⟩ :: ⟨p+16+8*i,4,offset r.fde hdr⟩ :: table hdr p (i+1) rs

/-- The whole header at file position `p`. -/
def header (base hdr p : Nat) (index : List Unwind.Row) : List Cell :=
  [⟨p,4,0x3b031b01⟩,⟨p+4,4,offset base (hdr+4)⟩,⟨p+8,4,index.length⟩] ++ table hdr p 0 index

theorem ok_bind {α β : Type} {r : ResultOf α} {f : α → ResultOf β} {y : β} (h : (r >>= f) = .ok y) :
    ∃ x, r = .ok x ∧ f x = .ok y := by
  cases r with
  | error e => cases h
  | ok x => exact ⟨x,rfl,h⟩

private theorem records_loop (base file origin : Nat) (f : Live → Array Cell × Nat × List Unwind.Row →
      ResultOf (ForInStep (Array Cell × Nat × List Unwind.Row)))
    (is : ∀ r s, f r s = (do
      let pc ← Frames.relative r.span.start (base+s.2.1+8)
      pure (.yield (((((s.1.push ⟨file+s.2.1,4,16+r.instructions.length-4⟩).push ⟨file+s.2.1+4,4,s.2.1+4-origin⟩).push
        ⟨file+s.2.1+8,4,pc⟩).push ⟨file+s.2.1+12,4,r.span.size⟩) ++ (literalCells (file+s.2.1+16) r.instructions).toArray,
        s.2.1+(16+r.instructions.length),⟨r.span,base+s.2.1⟩ :: s.2.2)))) :
    ∀ (rs : List Live) (s t : Array Cell × Nat × List Unwind.Row), forIn rs s f = .ok t →
      t.1.toList = s.1.toList ++ records base file origin s.2.1 rs ∧ t.2.1 = stop s.2.1 rs ∧
      t.2.2 = (rows base s.2.1 rs).reverse ++ s.2.2 ∧ Reach base s.2.1 rs
  | [], s, t, h => by
    simp only [List.forIn_nil,pure,Except.pure,Except.ok.injEq] at h
    subst h
    simp [records,stop,rows,Reach]
  | r :: rs, s, t, h => by
    rw [List.forIn_cons] at h
    obtain ⟨x,step,rest⟩ := ok_bind h
    rw [is] at step
    obtain ⟨pc,reach,step⟩ := ok_bind step
    simp only [pure,Except.pure,Except.ok.injEq] at step
    subst step
    obtain ⟨a,b,c,d⟩ := records_loop base file origin f is rs _ t rest
    refine ⟨?_,b,?_,⟨pc,reach⟩,d⟩
    · rw [a,records,record,relative_value reach]; simp
    · rw [c,rows]; simp

private theorem table_loop (hdr p : Nat) (f : Nat × Unwind.Row → Array Cell → ResultOf (ForInStep (Array Cell)))
    (is : ∀ x s, f x s = (do
      let key ← Frames.relative x.2.span.start hdr
      let ptr ← Frames.relative x.2.fde hdr
      pure (.yield ((s.push ⟨p+12+8*x.1,4,key⟩).push ⟨p+16+8*x.1,4,ptr⟩)))) :
    ∀ (rs : List Unwind.Row) (i : Nat) (s t : Array Cell), forIn (rs.indexedFrom i) s f = .ok t →
      t.toList = s.toList ++ table hdr p i rs ∧
      ∀ r ∈ rs, (∃ v, Frames.relative r.span.start hdr = .ok v) ∧ ∃ v, Frames.relative r.fde hdr = .ok v
  | [], i, s, t, h => by
    simp only [List.indexedFrom,List.zipIdx_nil,List.map_nil,List.forIn_nil,pure,Except.pure,Except.ok.injEq] at h
    subst h
    simp [table]
  | r :: rs, i, s, t, h => by
    rw [show (r :: rs).indexedFrom i = (i,r) :: rs.indexedFrom (i+1) by simp [List.indexedFrom],List.forIn_cons] at h
    obtain ⟨x,step,rest⟩ := ok_bind h
    rw [is] at step
    obtain ⟨key,a,step⟩ := ok_bind step
    obtain ⟨ptr,b,step⟩ := ok_bind step
    simp only [pure,Except.pure,Except.ok.injEq] at step
    subst step
    obtain ⟨c,d⟩ := table_loop hdr p f is rs (i+1) _ t rest
    refine ⟨by rw [c,table,relative_value a,relative_value b]; simp,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨⟨_,a⟩,⟨_,b⟩⟩
    · exact d x hx

private theorem groups_loop (base file : Nat) (f : Group → Array Cell × Nat × List Unwind.Row →
      ResultOf (ForInStep (Array Cell × Nat × List Unwind.Row)))
    (skip : ∀ g s, g.records.isEmpty = true → f g s = .ok (.yield s))
    (is : ∀ g s t, g.records.isEmpty = false → f g s = .ok t → ∃ u, t = .yield u ∧
      u.1.toList = s.1.toList ++ literalCells (file+s.2.1) g.cie ++ records base file s.2.1 (s.2.1+g.cie.length) g.records ∧
      u.2.1 = stop (s.2.1+g.cie.length) g.records ∧
      u.2.2 = (rows base (s.2.1+g.cie.length) g.records).reverse ++ s.2.2 ∧
      Reach base (s.2.1+g.cie.length) g.records) :
    ∀ (gs : List Group) (s t : Array Cell × Nat × List Unwind.Row), forIn gs s f = .ok t →
      t.1.toList = s.1.toList ++ groupCells base file s.2.1 gs ∧ t.2.1 = groupStop s.2.1 gs ∧
      t.2.2 = (groupRows base s.2.1 gs).reverse ++ s.2.2 ∧ GroupReach base s.2.1 gs
  | [], s, t, h => by
    simp only [List.forIn_nil,pure,Except.pure,Except.ok.injEq] at h
    subst h
    simp [groupCells,groupStop,groupRows,GroupReach]
  | g :: gs, s, t, h => by
    rw [List.forIn_cons] at h
    obtain ⟨x,step,rest⟩ := ok_bind h
    cases e : g.records.isEmpty with
    | true =>
      rw [skip g s e] at step
      cases step
      simpa only [groupCells,groupStop,groupRows,GroupReach,e,ite_true] using groups_loop base file f skip is gs s t rest
    | false =>
      obtain ⟨u,rfl,a,b,c,d⟩ := is g s x e step
      obtain ⟨a',b',c',d'⟩ := groups_loop base file f skip is gs u t rest
      simp only [groupCells,groupStop,groupRows,GroupReach,e,Bool.false_eq_true,ite_false]
      rw [b] at a' b' c' d'
      exact ⟨by rw [a',a]; simp,b',by rw [c',c]; simp,d,d'⟩

/-- All cells of the CIEs, their FDEs and the header at `hdr`, which follows them in the file. -/
theorem encoded (base file hdr : Nat) (gs : List Group) (enc : Encoded) (some_ : groupRows base 0 gs ≠ [])
    (h : encodeGroups base file gs (some hdr) = .ok enc) :
    enc.cells = groupCells base file 0 gs ++ [⟨file+groupStop 0 gs,4,0⟩] ++
      header base hdr (file+(groupStop 0 gs+4)) (index (groupRows base 0 gs).reverse) ∧
    GroupReach base 0 gs ∧ (index (groupRows base 0 gs).reverse).Pairwise Before ∧
    (∃ v, Frames.relative base (hdr+4) = .ok v) ∧
    ∀ r ∈ index (groupRows base 0 gs).reverse,
      (∃ v, Frames.relative r.span.start hdr = .ok v) ∧ ∃ v, Frames.relative r.fde hdr = .ok v := by
  simp only [encodeGroups,Option.getD_some] at h
  obtain ⟨y,first,h⟩ := ok_bind h
  obtain ⟨a,b,c,d⟩ := groups_loop base file _ (by
      intro g s e
      simp only [e,ite_true]
      rfl) (by
      intro g s t e h
      simp only [e,Bool.false_eq_true,ite_false] at h
      obtain ⟨u,loop,last⟩ := ok_bind h
      simp only [pure,Except.pure,Except.ok.injEq] at last
      obtain ⟨a,b,c,d⟩ := records_loop base file s.2.1 _ (fun _ _ => rfl) g.records _ _ loop
      exact ⟨_,last.symm,by simpa using a,b,c,d⟩) gs _ _ first
  simp only [List.append_nil] at a b c d
  have some' : y.2.2.isEmpty = false := by
    rw [c]; simpa using some_
  simp only [some',Bool.false_eq_true,ite_false] at h
  obtain ⟨_,apart,h⟩ := ok_bind h
  obtain ⟨back,near,h⟩ := ok_bind h
  obtain ⟨t,loop',h⟩ := ok_bind h
  simp only [pure,Except.pure,Except.ok.injEq] at h
  subst h
  obtain ⟨e,g⟩ := table_loop hdr (file+(y.2.1+4)) _ (fun _ _ => rfl) (index y.2.2) 0 _ _ loop'
  rw [c] at e g apart
  simp only [Array.toList_push,a,b] at e
  refine ⟨?_,d,?_,⟨back,near⟩,g⟩
  · rw [e,relative_value near]
    simp [header]
  · refine Classical.byContradiction fun n => ?_
    rw [decide_eq_false n] at apart
    cases apart

#print axioms encoded
end FrameCells
