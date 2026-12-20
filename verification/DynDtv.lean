import DynTlsElf

/-!
Dynamic x86-64 TLS. Loader events are serialized. A thread catches up to
the loader generation on demand. Physical storage can be reused, including
at the exact address of an older incarnation of the same module ID.
-/
namespace Relr.Dynamic.Dtv

structure Image where
  generation : Nat
  align : Nat
  data : List Nat

structure Cell where
  generation : Nat
  base : Nat
  data : List Nat

structure World where
  epoch : Nat
  live : Nat → Option Image
  seen : Nat → Nat
  slot : Nat → Nat → Option Cell

def empty : World := ⟨0,fun _ => none,fun _ => 0,fun _ _ => none⟩

def load (w : World) (id : Nat) (m : Image) : Option World :=
  if (w.live id).isNone ∧ w.epoch < m.generation then
    some {w with epoch := m.generation, live := fun i => if i = id then some m else w.live i}
  else none

/-- Unloading the last reference invalidates the binding immediately.
Per-thread storage may be reclaimed later, when that thread catches up. -/
def unload (w : World) (id : Nat) : World :=
  {w with epoch := w.epoch+1, live := fun i => if i = id then none else w.live i}

def visible (w : World) (tp id : Nat) : Option Cell :=
  match w.live id, w.slot tp id with
  | some m, some c => if c.generation = m.generation then some c else none
  | _, _ => none

def refresh (w : World) (tp : Nat) : World :=
  {w with seen := fun t => if t = tp then w.epoch else w.seen t
          slot := fun t => if t = tp then visible w t else w.slot t}

def exitThread (w : World) (tp : Nat) : World :=
  {w with seen := fun t => if t = tp then 0 else w.seen t
          slot := fun t => if t = tp then fun _ => none else w.slot t}

def put (w : World) (tp id : Nat) (c : Cell) : World :=
  {w with slot := fun t i => if t = tp ∧ i = id then some c else w.slot t i}

def fits (m : Image) (base : Nat) : Prop :=
  0 < m.align ∧ 0 < base ∧ base % m.align = 0 ∧ base + m.data.length ≤ 2^64
instance (m : Image) (base : Nat) : Decidable (fits m base) := by unfold fits; infer_instance

/-- A generation-tagged reference is valid only during its defining load.
On a hit the allocator input is ignored. Its placement must be fresh among
live blocks on a miss. That separation is checked by the replay driver. -/
def access (w : World) (tp id gen off base : Nat) : Option World :=
  match w.live id with
  | none => none
  | some m =>
    if gen = m.generation ∧ off < m.data.length then
      match visible w tp id with
      | some _ => some (refresh w tp)
      | none => if fits m base then
                  some (put (refresh w tp) tp id ⟨gen,base,m.data⟩)
                else none
    else none

def replace (w : World) (tp id : Nat) (data : List Nat) : Option World :=
  match visible w tp id with
  | none => none
  | some c => if c.data.length = data.length then some (put w tp id {c with data}) else none

def Valid (w : World) : Prop :=
  (∀ i m, w.live i = some m → m.generation ≤ w.epoch) ∧
  (∀ t, w.seen t ≤ w.epoch) ∧
  (∀ t i c, w.slot t i = some c → c.generation ≤ w.seen t)

section
variable {w v : World} {tp id gen off base : Nat} {m : Image} {c : Cell}

theorem present (h : visible w tp id = some c) : w.slot tp id = some c := by
  unfold visible at h
  split at h
  · split at h
    · cases h; assumption
    · contradiction
  · contradiction

private theorem refreshed (ok : Valid w) (tp : Nat) : Valid (refresh w tp) := by
  refine ⟨ok.1,fun t => ?_,fun t i x hx => ?_⟩
  · simp only [refresh]; split
    · exact Nat.le_refl _
    · exact ok.2.1 _
  · simp only [refresh] at hx ⊢
    split at hx
    · rename_i h
      rw [ite_eq_left h]
      exact Nat.le_trans (ok.2.2 _ _ _ (present hx)) (ok.2.1 _)
    · rename_i h
      rw [ite_eq_right h]
      exact ok.2.2 _ _ _ hx

private theorem stored (ok : Valid w) (h : c.generation ≤ w.seen tp) (i : Nat) :
    Valid (put w tp i c) := by
  refine ⟨ok.1,ok.2.1,fun t j x hx => ?_⟩
  simp only [put] at hx ⊢
  split at hx
  · rename_i he
    cases hx
    exact he.1.symm ▸ h
  · exact ok.2.2 _ _ _ hx

end
inductive Reachable : World → Prop where
  | start : Reachable empty
  | openModule : Reachable w → load w idx m = some v → Reachable v
  | close : Reachable w → (i : Nat) → Reachable (unload w i)
  | catchUp : Reachable w → (t : Nat) → Reachable (refresh w t)
  | stop : Reachable w → (t : Nat) → Reachable (exitThread w t)
  | resolve : Reachable w → access w tp idx gen off base = some v → Reachable v
  | modify : Reachable w → replace w tp idx data = some v → Reachable v

section
variable {w v : World} {tp id gen off base : Nat} {m : Image} {c : Cell}
/-- No future incarnation can already be in a thread's DTV, after any
finite interleaving of loader operations, accesses, writes and exits. -/
theorem progress (h : Reachable w) : Valid w := by
  induction h with
  | start => simp [Valid,empty]
  | openModule _ op ih =>
    unfold load at op
    split at op
    · rename_i he
      cases op
      refine ⟨fun i x hx => ?_,fun t => Nat.le_trans (ih.2.1 t) (Nat.le_of_lt he.2),ih.2.2⟩
      dsimp only at hx
      split at hx
      · cases hx; exact Nat.le_refl _
      · exact Nat.le_trans (ih.1 i x hx) (Nat.le_of_lt he.2)
    · contradiction
  | close _ i ih =>
    refine ⟨fun j x hx => ?_,fun t => Nat.le_succ_of_le (ih.2.1 t),ih.2.2⟩
    simp only [unload] at hx
    split at hx
    · contradiction
    · exact Nat.le_succ_of_le (ih.1 _ _ hx)
  | catchUp _ _ ih => exact refreshed ih _
  | stop _ _ ih =>
    refine ⟨ih.1,fun t => ?_,fun t i x hx => ?_⟩
    · simp only [exitThread]; split
      · exact Nat.zero_le _
      · exact ih.2.1 _
    · simp only [exitThread] at hx ⊢
      split at hx
      · contradiction
      · rename_i he
        rw [ite_eq_right he]
        exact ih.2.2 _ _ _ hx
  | resolve _ op ih =>
    unfold access at op
    split at op
    · contradiction
    rename_i x hx
    split at op
    · rename_i hg
      split at op
      · cases op; exact refreshed ih _
      · split at op
        · cases op
          apply stored (refreshed ih _)
          simp only [refresh,ite_true,hg.1]
          exact ih.1 _ _ hx
        · contradiction
    · contradiction
  | modify _ op ih =>
    unfold replace at op
    split at op
    · contradiction
    rename_i x hx
    split at op
    · cases op
      apply stored ih
      exact ih.2.2 _ _ x (present hx)
    · contradiction

theorem retired (w : World) (tp id gen off base : Nat) :
    visible (unload w id) tp id = none ∧
    access (unload w id) tp id gen off base = none ∧
    (refresh (unload w id) tp).slot tp id = none ∧
    (exitThread w tp).slot tp id = none := by
  simp [visible,access,refresh,unload,exitThread]

/-- Even if an allocator recycles the old address, reuse never serves
old bytes. A reference from any prior epoch is no longer valid. -/
theorem reused (h : Reachable w) (op : load (unload w id) id m = some v)
    (old : gen ≤ w.epoch) (bound : off < m.data.length) (place : fits m base) (t : Nat) :
    visible v t id = none ∧ access v t id gen off base = none ∧
    access v t id m.generation off base =
      some (put (refresh v t) t id ⟨m.generation,base,m.data⟩) := by
  unfold load at op
  split at op
  · rename_i he
    have fresh : w.epoch+1 < m.generation := he.2
    have neq : gen ≠ m.generation := by omega
    cases op
    simp only [unload,visible,access,ite_true]
    cases hx : w.slot t id with
    | none => simp [neq,bound,place]
    | some x =>
      have ok := progress h
      have prev := Nat.le_trans (ok.2.2 _ _ _ hx) (ok.2.1 _)
      have different : x.generation ≠ m.generation := by omega
      simp [neq,bound,place,different]
  · contradiction

theorem hit (live : w.live id = some m) (cached : visible w tp id = some c)
    (bound : off < m.data.length) (p : Nat) :
    access w tp id m.generation off p = some (refresh w tp) ∧
    (refresh w tp).slot tp id = some c := by
  simp [access,live,bound,cached,refresh]

theorem isolated (op : access w tp id gen off base = some v) (other : Nat) (ne : other ≠ tp) :
    v.slot other = w.slot other ∧ v.seen other = w.seen other := by
  unfold access at op
  split at op
  · contradiction
  split at op
  · split at op
    · cases op; simp [refresh,ne]
    · split at op
      · cases op; simp [put,refresh,ne]
      · contradiction
  · contradiction

theorem write_isolated {data : List Nat} (op : replace w tp id data = some v)
    {t i : Nat} (ne : t ≠ tp ∨ i ≠ id) : v.slot t i = w.slot t i := by
  unfold replace at op
  split at op
  · contradiction
  split at op
  · cases op
    rcases ne with ne|ne <;> simp [put,ne]
  · contradiction

def gd (c : Cell) (off : Nat) := (c.base + off) % 2^64
def resolver (c : Cell) (tp off : Nat) := (c.base + off + 2^64 - tp) % 2^64
def desc (c : Cell) (tp off : Nat) := Tls.ie tp (resolver c tp off)

/-- The descriptor returns a signed TP-relative displacement as a machine
word. The block can be above or below the thread pointer. -/
theorem addresses (width : tp < 2^64) (fit : c.base + c.data.length ≤ 2^64)
    (inside : off < c.data.length) :
    gd c off = c.base + off ∧ desc c tp off = c.base + off := by
  unfold gd desc resolver Tls.ie
  omega

/-- A cold access publishes the loader's generation and the whole
module image to the caller. The two access models pick the same byte. -/
theorem installed (ok : Reachable w) (live : w.live id = some m)
    (miss : visible w tp id = none) (width : tp < 2^64)
    (bound : off < m.data.length) (place : fits m base) :
    ∃ next x, access w tp id m.generation off base = some next ∧
      Reachable next ∧ next.seen tp = w.epoch ∧ visible next tp id = some x ∧
      x.data = m.data ∧ gd x off = base + off ∧ desc x tp off = base + off := by
  let x : Cell := ⟨m.generation,base,m.data⟩
  let next := put (refresh w tp) tp id x
  have step : access w tp id m.generation off base = some next := by
    simp [access,live,miss,bound,place,next,x]
  exact ⟨next,x,step,.resolve ok step,by simp [next,put,refresh],
    by simp [visible,next,put,refresh,live,x],rfl,
    addresses (c := x) width place.2.2.2 bound⟩

/-- Slot generations are logical provenance. A real thread can use its
DTV generation to decide whether it can safely read an untagged slot. -/
def Coherent (w : World) : Prop :=
  ∀ t i x m, w.live i = some m → m.generation ≤ w.seen t → w.slot t i = some x →
    x.generation = m.generation

private theorem visible_generation (live : w.live id = some m) (h : visible w tp id = some c) :
    c.generation = m.generation := by
  have hs := present h
  simp [visible,live,hs] at h
  exact h

private theorem refresh_coherent (h : Coherent w) (tp : Nat) : Coherent (refresh w tp) := by
  intro t i x a hl hg hs
  simp only [refresh] at hs hg hl
  split at hs
  · exact visible_generation hl hs
  · rename_i ne
    rw [ite_eq_right ne] at hg
    exact h t i x a hl hg hs

private theorem put_coherent (h : Coherent w) (hl : w.live id = some m)
    (hc : c.generation = m.generation) (t : Nat) : Coherent (put w t id c) := by
  intro u j x a ha hg hs
  simp only [put] at hs ha
  split at hs
  · rename_i he
    rw [he.2,hl] at ha
    cases ha
    cases hs
    exact hc
  · exact h u j x a ha hg hs

theorem coherent (ok : Reachable w) : Coherent w := by
  induction ok with
  | start => simp [Coherent,empty]
  | openModule prior op ih =>
    unfold load at op
    split at op
    · rename_i fresh
      cases op
      intro t i x a hl hg hs
      dsimp only at hs hg hl
      split at hl
      · cases hl
        exact False.elim (Nat.not_lt_of_ge (Nat.le_trans hg ((progress prior).2.1 t)) fresh.2)
      · exact ih t i x a hl hg hs
    · contradiction
  | close _ i ih =>
    intro t j x a hl hg hs
    simp only [unload] at hl
    split at hl
    · contradiction
    · exact ih t j x a hl hg hs
  | catchUp _ _ ih => exact refresh_coherent ih _
  | stop _ _ ih =>
    intro t i x a hl hg hs
    simp only [exitThread] at hs hg
    split at hs
    · contradiction
    · rename_i ne
      rw [ite_eq_right ne] at hg
      exact ih t i x a hl hg hs
  | resolve _ op ih =>
    unfold access at op
    split at op
    · contradiction
    rename_i a hl
    split at op
    · rename_i good
      split at op
      · cases op; exact refresh_coherent ih _
      · split at op
        · cases op
          apply put_coherent (m := a) (refresh_coherent ih _) hl
          exact good.1
        · contradiction
    · contradiction
  | modify _ op ih =>
    unfold replace at op
    split at op
    · contradiction
    rename_i x hx
    split at op
    · cases op
      unfold visible at hx
      split at hx
      · rename_i a y hl hs
        split at hx
        · rename_i hg
          cases hx
          apply put_coherent (m := a) ih hl
          exact hg
        · contradiction
      · contradiction
    · contradiction

/-- A null slot still takes the slow path. A generation check suffices
for any populated slot, with no per-slot tag comparison at runtime. -/
theorem fast_path (ok : Reachable w) (live : w.live id = some m)
    (ready : m.generation ≤ w.seen tp) :
    visible w tp id = w.slot tp id := by
  cases hs : w.slot tp id with
  | none => simp [visible,live,hs]
  | some x =>
    have current := coherent ok tp id x m live ready hs
    simp [visible,live,hs,current]

def fast (w : World) (tp id gen : Nat) :=
  if gen ≤ w.seen tp then w.slot tp id else none

/-- A DTV generation check also forces the slow path whenever a new
incarnation appears. A slot holding that incarnation would contradict
the upper bound on the slot generation established by progress. -/
theorem fast_exact (ok : Reachable w) (live : w.live id = some m) (t : Nat) :
    fast w t id m.generation = visible w t id := by
  unfold fast
  split
  · rename_i ready
    exact (fast_path ok live ready).symm
  · rename_i old
    cases h : visible w t id with
    | none => rfl
    | some x =>
      have upper := (progress ok).2.2 t id x (present h)
      rw [visible_generation live h] at upper
      exact False.elim (old upper)

/-- Every current slot retains the geometry of its allocating image.
Retired, unsynchronized slots are deliberately outside this relation. -/
def Safe (w : World) : Prop :=
  ∀ t i x m, w.slot t i = some x → w.live i = some m → x.generation = m.generation →
    fits m x.base ∧ x.data.length = m.data.length

private theorem refresh_safe (h : Safe w) (tp : Nat) : Safe (refresh w tp) := by
  intro t i x a hs hl hg
  simp only [refresh] at hs
  split at hs
  · exact h t i x a (present hs) hl hg
  · exact h t i x a hs hl hg

private theorem put_safe (h : Safe w) (hl : w.live id = some m)
    (hc : fits m c.base ∧ c.data.length = m.data.length) (t : Nat) : Safe (put w t id c) := by
  intro u j x a hs ha hg
  simp only [put] at hs ha
  split at hs
  · rename_i he
    rw [he.2,hl] at ha
    cases ha
    cases hs
    exact hc
  · exact h u j x a hs ha hg

theorem geometry (ok : Reachable w) : Safe w := by
  induction ok with
  | start => simp [Safe,empty]
  | openModule prior op ih =>
    unfold load at op
    split at op
    · rename_i fresh
      cases op
      intro t i x a hs hl hg
      dsimp only at hs hl
      split at hl
      · cases hl
        have valid := progress prior
        have old := Nat.le_trans (valid.2.2 t i x hs) (valid.2.1 t)
        exact False.elim (Nat.not_lt_of_ge old (by rw [hg]; exact fresh.2))
      · exact ih t i x a hs hl hg
    · contradiction
  | close _ i ih =>
    intro t j x a hs hl hg
    simp only [unload] at hl
    split at hl
    · contradiction
    · exact ih t j x a hs hl hg
  | catchUp _ _ ih => exact refresh_safe ih _
  | stop _ _ ih =>
    intro t i x a hs hl hg
    simp only [exitThread] at hs
    split at hs
    · contradiction
    · exact ih t i x a hs hl hg
  | resolve _ op ih =>
    unfold access at op
    split at op
    · contradiction
    rename_i a hl
    split at op
    · split at op
      · cases op; exact refresh_safe ih _
      · split at op
        · rename_i fit
          cases op
          apply put_safe (m := a) (refresh_safe ih _) hl
          exact ⟨fit,rfl⟩
        · contradiction
    · contradiction
  | modify _ op ih =>
    unfold replace at op
    split at op
    · contradiction
    rename_i x hx
    split at op
    · rename_i len
      cases op
      unfold visible at hx
      split at hx
      · rename_i a y hl hs
        split at hx
        · rename_i hg
          cases hx
          have prior := ih _ _ _ _ hs hl hg
          apply put_safe (m := a) ih hl
          exact ⟨prior.1,len.symm.trans prior.2⟩
        · contradiction
      · contradiction
    · contradiction

/-- Both a miss and a hit yield the same GD and TLSDESC address inside
the current block, including after arbitrary successful writes. -/
theorem resolved (ok : Reachable w) (width : tp < 2^64)
    (step : access w tp id gen off base = some v) :
    ∃ x, visible v tp id = some x ∧ x.generation = gen ∧ off < x.data.length ∧
      gd x off = x.base + off ∧ desc x tp off = x.base + off := by
  have safe := geometry (Reachable.resolve ok step)
  unfold access at step
  split at step
  · contradiction
  rename_i a hl
  split at step
  · rename_i bound
    split at step
    · rename_i x hx
      cases step
      have eq := visible_generation hl hx
      have pub : (refresh w tp).slot tp id = some x := by simp [refresh,hx]
      have shape := safe tp id x a pub hl eq
      have inside : off < x.data.length := by rw [shape.2]; exact bound.2
      exact ⟨x,by simp [visible,pub,show (refresh w tp).live id = some a from hl,eq],
        eq.trans bound.1.symm,inside,addresses width (by rw [shape.2]; exact shape.1.2.2.2) inside⟩
    · split at step
      · rename_i fit
        cases step
        let x : Cell := ⟨gen,base,a.data⟩
        exact ⟨x,by simp [visible,put,refresh,hl,bound.1,x],rfl,bound.2,
          addresses (c := x) width fit.2.2.2 bound.2⟩
      · contradiction
  · contradiction

end

open Elf

/-- The all-dynamic consumer only has the GD pair and a TLSDESC. -/
structure Group where
  site : Nat
  ref : DynSym
  sym : DynSym
  addend : Nat

def Group.off (g : Group) := Tls.dtpoff g.sym.value g.addend

def decodeAt (b : ByteArray) (refs defs : List DynSym) (p idx site a : Nat) : Option Group :=
  match refs[idx]? with
  | none => none
  | some ref =>
    match defs.find? (fun s => s.name == ref.name) with
    | none => none
    | some sym =>
      if ref.info == 0x16 && ref.shndx == 0 && ref.visibility == 0 &&
         Tls.row b p site idx 16 0 && Tls.row b (p+24) (site+8) idx 17 a &&
         Tls.row b (p+48) (site+16) idx 36 a then some ⟨site,ref,sym,a⟩ else none

theorem decodedAt {idx site a : Nat} {b : ByteArray} {refs defs : List DynSym} {p : Nat} {g : Group}
    (h : decodeAt b refs defs p idx site a = some g) :
    g.sym ∈ defs ∧ g.sym.name = g.ref.name ∧ g.ref.info = 0x16 ∧
    g.ref.shndx = 0 ∧ g.ref.visibility = 0 ∧
    ∃ idx, refs[idx]? = some g.ref ∧ Tls.row b p g.site idx 16 0 ∧
      Tls.row b (p+24) (g.site+8) idx 17 g.addend ∧
      Tls.row b (p+48) (g.site+16) idx 36 g.addend := by
  unfold decodeAt at h
  split at h
  · contradiction
  rename_i ref hr
  split at h
  · contradiction
  rename_i sym hs
  split at h
  · rename_i valid
    cases h
    simp only [Bool.and_eq_true,beq_iff_eq] at valid
    obtain ⟨⟨⟨⟨⟨info,und⟩,vis⟩,a⟩,b'⟩,c'⟩ := valid
    obtain ⟨eq,pre,post,ord,_⟩ := List.find?_eq_some_iff_append.mp hs
    exact ⟨by rw [ord]; simp,eq_of_beq eq,info,und,vis,_,hr,a,b',c'⟩
  · contradiction

def decode (b : ByteArray) (refs defs : List DynSym) (p : Nat) : Option Group :=
  decodeAt b refs defs p (number b (p+12) 4) (number b p 8) (number b (p+40) 8)

theorem decoded {b : ByteArray} {refs defs : List DynSym} {p : Nat} {g : Group}
    (h : decode b refs defs p = some g) :
    g.sym ∈ defs ∧ g.sym.name = g.ref.name ∧ g.ref.info = 0x16 ∧
    g.ref.shndx = 0 ∧ g.ref.visibility = 0 ∧
    ∃ idx, refs[idx]? = some g.ref ∧ Tls.row b p g.site idx 16 0 ∧
      Tls.row b (p+24) (g.site+8) idx 17 g.addend ∧
      Tls.row b (p+48) (g.site+16) idx 36 g.addend := by
  exact decodedAt h

end Relr.Dynamic.Dtv
