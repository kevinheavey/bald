import LinkPatchProgram

/-! Describe a relaxed section by deleting input bytes, independently
of the Rust gap planner. The rank of an input position is the number
of surviving bytes before it. Compress the relocation windows with
the same rank function, including windows deleted in their entirety. -/
namespace LinkPatch.Relax
open Relr.Store

abbrev Cuts := List Window

def keep (ds : Cuts) (n : Nat) :=
  (List.range n).filter fun i => !protectedAt ds i

def rank (ds : Cuts) (n : Nat) := (keep ds n).length

def thin (ds : Cuts) (xs : List Nat) :=
  (keep ds xs.length).map fun i => xs[i]?.getD 0

def shift (ds : Cuts) (w : Window) := Window.mk (rank ds w.start) (rank ds w.stop)

def reduce (c : Copy) (ds : Cuts) : Copy :=
  ⟨c.base,thin ds c.input,c.windows.map (shift ds)⟩

def admits (c : Copy) (ds : Cuts) :=
  valid c.input.length 0 c.windows && valid c.input.length 0 ds &&
    ds.all fun d => d.start < d.stop &&
      c.windows.any fun w => w.start ≤ d.start && d.stop ≤ w.stop

variable {ds ws : List Window} {i n : Nat}

theorem zero (ds : Cuts) : rank ds 0 = 0 := rfl

theorem length (ds : Cuts) (xs : List Nat) : (thin ds xs).length = rank ds xs.length :=
  List.length_map _

theorem mono (ds : Cuts) {a b : Nat} (le : a ≤ b) : rank ds a ≤ rank ds b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step step ih =>
    simp only [rank,keep,List.range_succ,List.filter_append,List.length_append]
    exact Nat.le_trans ih (Nat.le_add_right ..)

private theorem at_rank (survives : protectedAt ds i = false) (le : i < n) :
    ∃ suffix, keep ds n = keep ds i ++ i::suffix := by
  obtain ⟨k,h⟩ := Nat.exists_eq_add_of_le le
  rw [h]
  unfold keep
  rw [List.range_add,List.range_succ]
  simp [List.filter_append,survives,List.append_assoc]

theorem strict (survives : protectedAt ds i = false) (le : i < n) : rank ds i < rank ds n := by
  obtain ⟨tail,h⟩ := at_rank survives le
  simp [rank,h]

theorem kept (survives : protectedAt ds i = false) {xs : List Nat} (inBounds : i < xs.length) :
    (thin ds xs)[rank ds i]? = some xs[i] := by
  obtain ⟨tail,h⟩ := at_rank survives inBounds
  simp [thin,rank,h,List.getElem?_eq_getElem inBounds]

theorem ordered (ds : Cuts) (h : valid n i ws) :
    valid (rank ds n) (rank ds i) (ws.map (shift ds)) := by
  induction ws generalizing i with
  | nil => exact decide_eq_true (mono ds (of_decide_eq_true h))
  | cons w ws ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    simp only [List.map_cons,valid,shift,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨mono ds h.1.1,mono ds h.1.2.1,mono ds h.1.2.2⟩,ih h.2⟩

theorem protects (ws : List Window) (survives : protectedAt ds i = false) :
    protectedAt (ws.map (shift ds)) (rank ds i) = protectedAt ws i := by
  apply Bool.eq_iff_iff.mpr
  simp only [protectedAt,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨r,mem,lo,hi⟩
    obtain ⟨w,win,rfl⟩ := List.mem_map.mp mem
    simp only [shift] at lo hi
    exact ⟨w,win,Nat.le_of_not_lt (fun gt => Nat.not_lt_of_le lo (strict survives gt)),
      Nat.lt_of_not_ge (fun ge => Nat.not_lt_of_le (mono ds ge) hi)⟩
  · rintro ⟨w,mem,lo,hi⟩
    exact ⟨shift ds w,List.mem_map_of_mem mem,mono ds lo,strict survives hi⟩

theorem outside {c : Copy} (ok : admits c ds) (plain : protectedAt c.windows i = false) :
    protectedAt ds i = false := by
  simp only [admits,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    decide_eq_true_eq] at ok
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [protectedAt,List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨d,mem,lo,hi⟩ := h
  obtain ⟨w,win,x,y⟩ := (ok.2 d mem).2
  have yes : protectedAt c.windows i :=
    List.any_eq_true.mpr ⟨w,win,decide_eq_true ⟨by omega,by omega⟩⟩
  simp [plain] at yes

end LinkPatch.Relax
