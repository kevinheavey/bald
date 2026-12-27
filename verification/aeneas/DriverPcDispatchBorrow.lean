import DriverPcDispatchMir

/-! Refine the raw sink and iterator projection. In particular the MIR
statement does not ask the caller to supply a SerialRows derivation. -/
open Aeneas Aeneas.Std Result bald_layout_bin_serial
open DriverPcHosts
namespace DriverPcDispatch
open Mir

theorem Row.sink {x j out table next after} (r : Row x j out table next after) :
    Mir.sink 62#u16 j x out table next after := by
  cases x with
  | none => exact r
  | some x =>
    obtain ⟨n,i,o,e,c⟩ := r
    obtain ⟨mid,k,s,t,g,idx,pos,st,w,u⟩ := c.actual
    exact ⟨n,i,mid,k,s,o,t,e,g,idx,pos,st,w,u⟩

theorem Mir.sink.unique {machine x j out table a u b v}
    (p : Mir.sink machine j x out table a u) (q : Mir.sink machine j x out table b v) :
    a = b ∧ u = v := by
  cases x with
  | none => exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
  | some x =>
    obtain ⟨n,_,_,_,_,_,_,e,g,i,k,s,w,rfl⟩ := p
    obtain ⟨n',_,_,_,_,_,_,e',g',i',k',s',w',rfl⟩ := q
    obtain rfl : n = n' := UScalar.eq_of_val_eq (e.trans e'.symm)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (DefaultStage.inj (g.symm.trans g'))
    obtain rfl := DefaultStage.inj (i.symm.trans i')
    obtain rfl := Option.some.inj (k.symm.trans k')
    obtain ⟨e,rfl⟩ := Prod.mk.inj (DefaultStage.inj (s.symm.trans s'))
    obtain rfl := core.result.Result.Ok.inj e
    exact ⟨rfl,DefaultStage.inj (w.symm.trans w')⟩

theorem Rows.classify {row order out table last final}
    (r : Rows row order out table last final) :
    Mir.classify 62#u16 row order out table last final := by
  induction r with
  | nil => exact ⟨rfl,rfl⟩
  | cons one _ ih => exact ⟨_,_,one.sink,ih⟩

theorem Mir.classify.unique {machine row order out table a u b v}
    (p : Mir.classify machine row order out table a u)
    (q : Mir.classify machine row order out table b v) : a = b ∧ u = v := by
  induction order generalizing out table with
  | nil => exact ⟨p.1.trans q.1.symm,p.2.trans q.2.symm⟩
  | cons j js ih =>
    unfold Mir.classify at p q
    rw [List.foldr_cons] at p q
    obtain ⟨_,_,x,xs⟩ := p
    obtain ⟨_,_,y,ys⟩ := q
    obtain ⟨rfl,rfl⟩ := Mir.sink.unique x y
    exact ih xs ys

theorem finalOrder (linkOrder : Nat → Bool) (n : Nat) :
    indices false linkOrder n = List.range n := by
  simp [indices]

/-- The indices of each file are derived from its own slice length.
The first table is pushed before the second arena borrow begins. -/
theorem pair {a b : Mir.File} (first : a.count = 8) (second : b.count = 6)
    (emit : Emit) (links : Nat → Nat → Bool) (last tables) :
    Mir.run [a,b] emit links last tables ↔
      ∃ mid u v, Mir.classify a.machine (emit 0) (List.range 8) initial (blank 8#usize) mid u ∧
        Mir.classify b.machine (emit 1) (List.range 6) mid (blank 6#usize) last v ∧ tables = [u,v] := by
  unfold Mir.run
  rw [show (List.range [a,b].length).drop 0 = [0,1] by rfl]
  simp only [List.foldr_cons,List.foldr_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.some.injEq,finalOrder,List.nil_append,List.cons_append]
  constructor
  · rintro ⟨_,n,mid,u,rfl,e,x,_,m,last',v,rfl,f,y,rfl,rfl⟩
    rw [first] at e x
    rw [second] at f y
    obtain rfl : n = 8#usize := UScalar.eq_of_val_eq e
    obtain rfl : m = 6#usize := UScalar.eq_of_val_eq f
    exact ⟨mid,u,v,x,y,rfl⟩
  · rintro ⟨mid,u,v,x,y,rfl⟩
    refine ⟨a,8#usize,mid,u,rfl,first.symm,?_,b,6#usize,last,v,rfl,second.symm,?_,rfl,rfl⟩
    · rw [first]; exact x
    · rw [second]; exact y

theorem exactRun {a b : Mir.File} (first : a.count = 8) (second : b.count = 6)
    (ma : a.machine = 62#u16) (mb : b.machine = 62#u16) {emit : Emit} (h : Classifies emit)
    (links : Nat → Nat → Bool) (last tables) :
    Mir.run [a,b] emit links last tables ↔ Dispatch emit (List.range 8) (List.range 6) last tables := by
  rw [pair first second,ma,mb]
  constructor
  · rintro ⟨mid,u,v,x,y,rfl⟩
    obtain ⟨out,rows,d,_⟩ := execute h
    obtain ⟨_,_,_,p,q,rfl⟩ := d
    obtain ⟨rfl,rfl⟩ := x.unique p.classify
    obtain ⟨rfl,rfl⟩ := y.unique q.classify
    exact ⟨_,_,_,p,q,rfl⟩
  · rintro ⟨_,_,_,p,q,rfl⟩
    exact ⟨_,_,_,p.classify,q.classify,rfl⟩

#print axioms Mir.sink.unique
#print axioms Mir.classify.unique
#print axioms finalOrder
#print axioms pair
#print axioms exactRun
end DriverPcDispatch
