import ElfReplaceSettle
import PartialLoop
import SettledObjectsCases
import YieldLoop

/-! What `settle` returns: what each object keeps from its first roots and from all that the others ask of it, and nothing
that no one asks for. The claims are about a run that ends: a run that fails makes no patch. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop bald_elf_replace_settle
namespace SettledObjects
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- An object and a section of it. -/
abbrev Ask := Std.Usize × Std.Usize

/-- Hand each to `ask`. -/
def tell {T O : Type} (inst : rounds.Objects O T) (o : O) (states : Slice (Option T)) : rounds.Asked → List Ask → Result rounds.Asked
  | a,[] => ok a
  | a,x :: rest => do
    let b ← rounds.Asked.ask inst a o states x.1 x.2
    tell inst o states b rest

/-- The objects, without the order in which they are worked out. -/
structure Rules (T : Type) where
  /-- What an object keeps from roots. -/
  keep : Nat → List Nat → T
  has : T → Nat → Bool
  /-- What a section asks. -/
  uses : Nat → Nat → List Ask
  /-- What all that an object keeps asks. -/
  whole : Nat → T → List Ask

/-- The roots of object `k`. -/
def rootsOf (l : List (alloc.vec.Vec Std.Usize)) (k : Nat) : List Nat := ((l[k]?.map (·.val.map (·.val))).getD [])

/-- The callbacks follow the rules. -/
structure Follows {T O : Type} (inst : rounds.Objects O T) (o : O) (g : Rules T) : Prop where
  keep : ∀ again roots states, Gives (inst.keep o again roots states) fun r => r.1 = .Ok () → r.2.val.length = states.val.length ∧
    ∀ k, (k < states.val.length → k ∈ again.val.map (·.val) → r.2.val[k]? = some (some (g.keep k (rootsOf roots.val k)))) ∧
      (k ∉ again.val.map (·.val) → r.2.val[k]? = states.val[k]?)
  has : ∀ t s, inst.has o t s = ok (g.has t s.val)
  uses : ∀ k s states a, inst.uses o k s states a = tell inst o states a (g.uses k.val s.val)
  whole : ∀ k t states a, inst.whole o k t states a = tell inst o states a (g.whole k.val t)

/-- More roots keep no less. -/
def Grows {T : Type} (g : Rules T) : Prop := ∀ k r r' s, (∀ x ∈ r, x ∈ r') → g.has (g.keep k r) s = true → g.has (g.keep k r') s = true

/-- What a set of sections `M` needs so that no section has to be added: what its sections keep and ask for is in it. -/
structure Closed {T : Type} (g : Rules T) (M : Nat → Nat → Prop) : Prop where
  keeps : ∀ k r, (∀ x ∈ r, M k x) → ∀ s, g.has (g.keep k r) s = true → M k s
  uses : ∀ k s, M k s → ∀ x ∈ g.uses k s, M x.1.val x.2.val
  whole : ∀ k r, (∀ x ∈ r, M k x) → ∀ x ∈ g.whole k (g.keep k r), M x.1.val x.2.val

def Marked (m : List (alloc.vec.Vec Bool)) (k s : Nat) : Prop := ∃ row, m[k]? = some row ∧ row.val[s]? = some true

section
variable {T O : Type} {inst : rounds.Objects O T} {o : O} {g : Rules T}

/-- Section `s` of object `j` is a root, or kept. -/
def Met (g : Rules T) (roots : List (alloc.vec.Vec Std.Usize)) (S : List (Option T)) (j s : Nat) : Prop :=
  s ∈ rootsOf roots j ∨ ∃ t, S[j]? = some (some t) ∧ g.has t s = true

structure Inv (g : Rules T) (M : Nat → Nat → Prop) (first : Nat → List Nat) (a : rounds.Asked) (S : List (Option T)) : Prop where
  marked : ∀ j s, Marked a.rooted.val j s → s ∈ rootsOf a.roots.val j
  queued : ∀ j : Nat, a.queued.val[j]? = some true → j ∈ a.next.val.map (·.val)
  size : a.roots.val.length = S.length
  first : ∀ k, ∀ x ∈ first k, x ∈ rootsOf a.roots.val k
  below : ∀ k, ∀ x ∈ rootsOf a.roots.val k, M k x
  state : ∀ k t, S[k]? = some (some t) → ∃ r, t = g.keep k r ∧ (∀ x ∈ r, x ∈ rootsOf a.roots.val k) ∧
    (k ∉ a.next.val.map (·.val) → r = rootsOf a.roots.val k)

/-- What a section marked as read asked for is met. -/
def Told (g : Rules T) (roots : List (alloc.vec.Vec Std.Usize)) (S : List (Option T)) (k : Nat) (row : List Bool) : Prop :=
  ∀ s : Nat, row[s]? = some true → ∀ x ∈ g.uses k s, Met g roots S x.1.val x.2.val

/-- All that object `k` keeps was read, and what it asked for is met. -/
def Done (g : Rules T) (roots : List (alloc.vec.Vec Std.Usize)) (S : List (Option T)) (k : Nat) (row : List Bool) : Prop :=
  ∀ t, S[k]? = some (some t) → (∀ s, s < row.length → g.has t s = true → row[s]? = some true) ∧
    ∀ x ∈ g.whole k t, Met g roots S x.1.val x.2.val

def More (a b : List (alloc.vec.Vec Std.Usize)) : Prop := ∀ k, ∀ x ∈ rootsOf a k, x ∈ rootsOf b k

theorem Met.more {a b} {S : List (Option T)} {j s} (h : Met g a S j s) (more : More a b) : Met g b S j s := h.imp_left (more j s)

theorem Told.more {a b} {S : List (Option T)} {k row} (h : Told g a S k row) (more : More a b) : Told g b S k row :=
  fun s yes x mem => (h s yes x mem).more more

theorem Done.more {a b} {S : List (Option T)} {k row} (h : Done g a S k row) (more : More a b) : Done g b S k row :=
  fun t here => ⟨(h t here).1,fun x mem => ((h t here).2 x mem).more more⟩

theorem got_slice {α : Type} {s : Slice α} {i : Std.Usize} : Gives (Slice.index_usize s i) fun x => s.val[i.val]? = some x := by
  intro x ran
  unfold Slice.index_usize at ran
  split at ran
  · simp at ran
  · rename_i y eq
    have : y = x := by simpa using ran
    simpa [this] using eq

theorem rootsOf_set {l : List (alloc.vec.Vec Std.Usize)} {j : Nat} {v w : alloc.vec.Vec Std.Usize} {x : Std.Usize} (at_ : l[j]? = some v)
    (add : w.val = v.val ++ [x]) (k : Nat) : rootsOf (l.set j w) k = rootsOf l k ++ if k = j then [x.val] else [] := by
  have lt := (List.getElem?_eq_some_iff.mp at_).choose
  by_cases h : k = j
  · subst h; simp only [rootsOf,List.getElem?_set_self lt,at_]; simp [add]
  · simp [rootsOf,List.getElem?_set_ne (Ne.symm h),h]

theorem ask_inv {M first} {a : rounds.Asked} {states : Slice (Option T)} (rules : Follows inst o g) (inv : Inv g M first a states.val) (j s : Std.Usize)
    (inside : M j.val s.val) : Gives (rounds.Asked.ask inst a o states j s) fun b =>
      Inv g M first b states.val ∧ Met g b.roots.val states.val j.val s.val ∧ More a.roots.val b.roots.val := by
  unfold rounds.Asked.ask
  refine .step fun st load => ?_
  have load := got_slice st load
  refine .step fun kept run => ?_
  have kept_ : kept = true → ∃ t, states.val[j.val]? = some (some t) ∧ g.has t s.val = true := by
    intro yes
    cases st with
    | none => simp [yes] at run
    | some t =>
      change inst.has o t s = _ at run
      rw [rules.has] at run
      exact ⟨t,load,by simpa [yes] using run⟩
  split
  · rename_i yes
    exact .ret ⟨inv,.inr (kept_ yes),fun _ _ h => h⟩
  refine .step fun row at_row => .step fun mark at_mark => ?_
  have at_row := got row at_row
  have at_mark := got mark at_mark
  split
  · rename_i yes
    exact .ret ⟨inv,.inl (inv.marked _ _ ⟨row,at_row,by rw [at_mark,yes]⟩),fun _ _ h => h⟩
  refine .step fun p1 r1 => .step fun p2 r2 => .step fun p3 r3 => .step fun list grown => .step fun waits q => ?_
  obtain ⟨g1,s1⟩ := got_mut p1 r1
  obtain ⟨g2,s2⟩ := got_mut p2 r2
  obtain ⟨g3,s3⟩ := got_mut p3 r3
  have grown := pushed list grown
  have q := got waits q
  have rooted : ((p1.2 (p2.2 true)).val) = a.rooted.val.set j.val (p2.2 true) := s1 _
  have roots : (p3.2 list).val = a.roots.val.set j.val list := s3 _
  have are := rootsOf_set g3 grown
  have more : More a.roots.val (p3.2 list).val := by
    intro k x h; rw [roots,are]; exact List.mem_append_left _ h
  have there : s.val ∈ rootsOf (p3.2 list).val j.val := by rw [roots,are]; simp
  have marked : ∀ k x, Marked (p1.2 (p2.2 true)).val k x → x ∈ rootsOf (p3.2 list).val k := by
    rintro k x ⟨r,at_,yes⟩
    rw [rooted] at at_
    by_cases same : k = j.val
    · subst same
      have lt := (List.getElem?_eq_some_iff.mp g1).choose
      rw [List.getElem?_set_self lt] at at_
      obtain rfl := Option.some.inj at_
      rw [s2] at yes
      by_cases one : x = s.val
      · exact one ▸ there
      · rw [List.getElem?_set_ne (Ne.symm one)] at yes
        exact more _ _ (inv.marked _ _ ⟨p1.1,g1,yes⟩)
    · rw [List.getElem?_set_ne (Ne.symm same)] at at_
      exact more _ _ (inv.marked _ _ ⟨r,at_,yes⟩)
  have below : ∀ k, ∀ x ∈ rootsOf (p3.2 list).val k, M k x := by
    intro k x h
    rw [roots,are] at h
    rcases List.mem_append.mp h with h | h
    · exact inv.below k x h
    · by_cases same : k = j.val
      · rw [ite_eq_left same] at h
        rw [same,List.mem_singleton.mp h]
        exact inside
      · simp [same] at h
  have size : (p3.2 list).val.length = states.val.length := by rw [roots,List.length_set]; exact inv.size
  have state (next : List Nat) (all : ∀ x ∈ a.next.val.map (·.val), x ∈ next) (one : j.val ∈ next) : ∀ k t, states.val[k]? = some (some t) → ∃ r, t = g.keep k r ∧ (∀ x ∈ r, x ∈ rootsOf (p3.2 list).val k) ∧
      (k ∉ next → r = rootsOf (p3.2 list).val k) := by
    intro k t h
    obtain ⟨r,eq,sub,now⟩ := inv.state k t h
    refine ⟨r,eq,fun x h => more _ _ (sub x h),fun no => ?_⟩
    have other : k ≠ j.val := fun h => no (h ▸ one)
    rw [now fun h => no (all _ h),roots,are,ite_eq_right other,List.append_nil]
  split
  · rename_i yes
    refine .ret ⟨⟨marked,inv.queued,size,fun k x h => more _ _ (inv.first k x h),below,state _ (fun _ h => h) (inv.queued _ (by rw [q,yes]))⟩,.inl there,more⟩
  · refine .step fun p4 r4 => .step fun next add => .ret ?_
    obtain ⟨g4,s4⟩ := got_mut p4 r4
    have add := pushed next add
    refine ⟨⟨marked,fun k h => ?_,size,fun k x h => more _ _ (inv.first k x h),below,state _ (fun x h => ?_) ?_⟩,.inl there,more⟩
    · change (p4.2 true).val[k]? = _ at h
      change k ∈ next.val.map _
      rw [add,List.map_append]
      by_cases same : k = j.val
      · simp [same]
      · rw [s4,List.getElem?_set_ne (Ne.symm same)] at h
        exact List.mem_append_left _ (inv.queued _ h)
    · change x ∈ next.val.map _
      rw [add,List.map_append]; exact List.mem_append_left _ h
    · change j.val ∈ next.val.map _
      rw [add]; simp

theorem tell_inv {M first} {states : Slice (Option T)} (rules : Follows inst o g) : ∀ (l : List Ask) {a : rounds.Asked},
    Inv g M first a states.val → (∀ x ∈ l, M x.1.val x.2.val) → Gives (tell inst o states a l) fun b =>
      Inv g M first b states.val ∧ (∀ x ∈ l, Met g b.roots.val states.val x.1.val x.2.val) ∧ More a.roots.val b.roots.val
  | [],a,inv,_ => .ret ⟨inv,by simp,fun _ _ h => h⟩
  | x :: rest,a,inv,inside => by
    refine .step fun b ran => ?_
    obtain ⟨good,met,more⟩ := ask_inv rules inv x.1 x.2 (inside x (by simp)) b ran
    refine (tell_inv rules rest good fun y h => inside y (by simp [h])).imp fun c h => ⟨h.1,fun y mem => ?_,fun k z h' => h.2.2 _ _ (more _ _ h')⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact met.more h.2.2
    · exact h.2.1 y mem

theorem next (j k : Std.Usize) (h : j.val < k.val) : Gives (lift (Std.Usize.wrapping_add j 1#usize)) (fun x => x.val = j.val + 1) ∧
    Gives (j + 1#usize) (fun x => x.val = j.val + 1) := by
  obtain ⟨x,run,is⟩ := Straight.result (Std.Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
  have is : x.val = j.val + 1 := is
  refine ⟨.ret ?_,fun y ran => ?_⟩
  · rw [Std.Usize.wrapping_add_val_eq,UScalar.size_def]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (UScalar.hBounds k))
  · rw [run] at ran
    obtain rfl : x = y := by simpa using ran
    exact is

theorem put {s : Slice Bool} {i : Std.Usize} {b : Bool} : Gives (Slice.update s i b) fun t => t.val = s.val.set i.val b := by
  intro t ran
  unfold Slice.update at ran
  split at ran
  · simp at ran
  · have := (show _ = t by simpa using ran)
    subst this
    simp

theorem read_inv {M first} {a : rounds.Asked} {states : Slice (Option T)} (rules : Follows inst o g) (closed : Closed g M)
    (inv : Inv g M first a states.val) (k : Std.Usize) (row : Slice Bool) (told : Told g a.roots.val states.val k.val row.val) :
    Gives (rounds.Asked.read inst a o states k row) fun r => Inv g M first r.1 states.val ∧ More a.roots.val r.1.roots.val ∧
      r.2.val.length = row.val.length ∧ Told g r.1.roots.val states.val k.val r.2.val ∧ Done g r.1.roots.val states.val k.val r.2.val := by
  unfold rounds.Asked.read
  refine .step fun st load => ?_
  have load := got_slice st load
  cases st with
  | none => exact .ret ⟨inv,fun _ _ h => h,rfl,told,fun t h => by simp [load] at h⟩
  | some t =>
    obtain ⟨r,eq,sub,_⟩ := inv.state _ _ load
    have rooted : ∀ x ∈ r, M k.val x := fun x h => inv.below _ _ (sub x h)
    refine .step fun p run => ?_
    unfold rounds.Asked.read_loop at run
    have looped := Gives.loops (body := fun x => rounds.Asked.read_loop.body inst o states k t x.1 x.2.1 x.2.2)
      (post := fun p : rounds.Asked × Slice Bool => Inv g M first p.1 states.val ∧ More a.roots.val p.1.roots.val ∧ p.2.val.length = row.val.length ∧
        Told g p.1.roots.val states.val k.val p.2.val ∧ ∀ s, s < p.2.val.length → g.has t s = true → p.2.val[s]? = some true)
      (fun x : rounds.Asked × Slice Bool × Std.Usize => Inv g M first x.1 states.val ∧ More a.roots.val x.1.roots.val ∧ x.2.1.val.length = row.val.length ∧
        Told g x.1.roots.val states.val k.val x.2.1.val ∧ ∀ s, s < x.2.2.val → s < x.2.1.val.length → g.has t s = true → x.2.1.val[s]? = some true)
      (fun x here => ?_) (x := (a,row,0#usize)) ⟨inv,fun _ _ h => h,rfl,told,fun s h => by simp at h⟩ p run
    · obtain ⟨inv,more,size,told,all⟩ := looped
      obtain ⟨b,row'⟩ := p
      refine .step fun c run => ?_
      rw [rules.whole] at run
      obtain ⟨good,met,more'⟩ := tell_inv rules _ inv (fun x h => closed.whole k.val r rooted x (eq ▸ h)) c run
      refine .ret ⟨good,fun j x h => more' _ _ (more _ _ h),size,told.more more',fun t' h => ?_⟩
      obtain rfl : t = t' := by rw [load] at h; simpa using h
      exact ⟨all,met⟩
    · obtain ⟨b,now,s⟩ := x
      obtain ⟨inv,more,size,told,all⟩ := here
      dsimp only at inv more size told all ⊢
      unfold rounds.Asked.read_loop.body
      dsimp only
      split
      · rename_i lt
        have lt : s.val < now.val.length := by simpa using lt
        refine .step fun seen at_ => ?_
        have at_ := got_slice seen at_
        refine .step fun q step => ?_
        have : Inv g M first q.1 states.val ∧ More a.roots.val q.1.roots.val ∧ q.2.val.length = row.val.length ∧
            Told g q.1.roots.val states.val k.val q.2.val ∧ ∀ i, i < s.val + 1 → i < q.2.val.length → g.has t i = true → q.2.val[i]? = some true := by
          split at step
          · rename_i yes
            obtain rfl := YieldLoop.same_value step
            refine ⟨inv,more,size,told,fun i lt' inside has => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with h | rfl
            · exact all i h inside has
            · rw [at_,yes]
          · rw [rules.has] at step
            simp only [bind_ok] at step
            split at step
            · rename_i has
              obtain ⟨u,up,step⟩ := bound step
              obtain ⟨c,run,step⟩ := bound step
              obtain rfl := YieldLoop.same_value step
              have up := put u up
              rw [rules.uses] at run
              have ins : M k.val s.val := closed.keeps k.val r rooted _ (eq ▸ has)
              obtain ⟨good,met,more'⟩ := tell_inv rules _ inv (closed.uses _ _ ins) c run
              refine ⟨good,fun j x h => more' _ _ (more _ _ h),by simp [up,size],fun i yes x mem => ?_,fun i lt' inside has' => ?_⟩
              · dsimp only at yes
                rw [up] at yes
                by_cases same : i = s.val
                · exact met x (same ▸ mem)
                · rw [List.getElem?_set_ne (Ne.symm same)] at yes
                  exact (told i yes x mem).more more'
              · dsimp only
                rw [up]
                by_cases same : i = s.val
                · rw [same,List.getElem?_set_self lt]
                · rw [List.getElem?_set_ne (Ne.symm same)]
                  dsimp only at inside
                  exact all i (by omega) (by rw [size]; simpa [up,size] using inside) has'
            · rename_i no
              obtain rfl := YieldLoop.same_value step
              refine ⟨inv,more,size,told,fun i lt' inside has => ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp lt' with h | rfl
              · exact all i h inside has
              · exact absurd has no
        obtain ⟨c,row'⟩ := q
        have up := next s (Slice.len now) (by simpa using lt)
        refine .step fun m add => .ret ?_
        have add : m.val = s.val + 1 := by first | exact up.2 m add | exact up.1 m add
        simp only [add]
        exact this
      · rename_i ge
        exact .ret ⟨inv,more,size,told,fun i h => all i (by have : ¬s.val < now.val.length := by simpa using ge
                                                            dsimp only at h; omega) h⟩

theorem seen {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- One round. -/
theorem round_inv {M first} (rules : Follows inst o g) (closed : Closed g M) {states : alloc.vec.Vec (Option T)} {again : alloc.vec.Vec Std.Usize}
    {a : rounds.Asked} {rd : alloc.vec.Vec (alloc.vec.Vec Bool)} (inv : Inv g M first a states.val) {sizes : List Nat}
    (size : rd.val.map (·.val.length) = sizes)
    (rows : ∀ (k : Nat) row, rd.val[k]? = some row → Told g a.roots.val states.val k row.val ∧ (k ∉ again.val.map (·.val) → Done g a.roots.val states.val k row.val)) :
    Gives (rounds.rounds_loop0_loop0 inst a rd states o again 0#usize) fun r => Inv g M first r.1 states.val ∧ r.2.val.map (·.val.length) = sizes ∧
      ∀ (k : Nat) row, r.2.val[k]? = some row → Told g r.1.roots.val states.val k row.val ∧ Done g r.1.roots.val states.val k row.val := by
  unfold rounds.rounds_loop0_loop0
  refine .loops (fun x : rounds.Asked × alloc.vec.Vec (alloc.vec.Vec Bool) × Std.Usize => Inv g M first x.1 states.val ∧ x.2.1.val.map (·.val.length) = sizes ∧
    ∀ (k : Nat) row, x.2.1.val[k]? = some row → Told g x.1.roots.val states.val k row.val ∧
      (k ∉ (again.val.drop x.2.2.val).map (·.val) → Done g x.1.roots.val states.val k row.val)) (fun x here => ?_) ⟨inv,size,by simpa using rows⟩
  obtain ⟨b,now,at_⟩ := x
  obtain ⟨inv,size,rows⟩ := here
  dsimp only at inv size rows ⊢
  unfold rounds.rounds_loop0_loop0.body
  dsimp only
  split
  · rename_i lt
    have lt : at_.val < again.val.length := by simpa using lt
    refine .step fun k load => .step fun p open_ => .step fun q deref => .step fun c run => .step fun m add => .ret ?_
    have load := got k load
    obtain ⟨there,back⟩ := got_mut p open_
    have deref := YieldLoop.same_value deref
    obtain ⟨c,row'⟩ := c
    have slice : q.1.val = p.1.val ∧ ∀ s, (q.2 s).val = s.val := by
      rw [← deref]; exact ⟨rfl,fun s => rfl⟩
    have read := read_inv (M := M) (first := first) (states := alloc.vec.Vec.deref states) rules closed (a := b) (k := k) (row := q.1)
    rw [seen] at read
    obtain ⟨good,more,same,told,done_⟩ := read inv (by rw [slice.1]; exact (rows _ _ there).1) _ run
    have add : m.val = at_.val + 1 := by
      have up := next at_ (alloc.vec.Vec.len again) (by simpa using lt)
      first | exact up.2 m add | exact up.1 m add
    have drop : again.val.drop at_.val = k :: again.val.drop (at_.val + 1) := by
      obtain ⟨w,is⟩ := List.getElem?_eq_some_iff.mp load
      rw [List.drop_eq_getElem_cons w,is]
    have bound_ := (List.getElem?_eq_some_iff.mp there).choose
    refine ⟨good,?_,fun j row at_j => ?_⟩
    · dsimp only
      rw [back,List.map_set,slice.2,same,slice.1,← size]
      refine List.ext_getElem? fun i => ?_
      by_cases h : i = k.val
      · subst h
        rw [List.getElem?_set_self (by simpa using bound_),List.getElem?_map,there]; rfl
      · rw [List.getElem?_set_ne (Ne.symm h)]
    · dsimp only at at_j ⊢
      rw [back] at at_j
      by_cases h : j = k.val
      · rw [h,List.getElem?_set_self bound_] at at_j
        obtain rfl := Option.some.inj at_j
        rw [h,slice.2]
        exact ⟨told,fun _ => done_⟩
      · rw [List.getElem?_set_ne (Ne.symm h)] at at_j
        obtain ⟨one,two⟩ := rows j row at_j
        refine ⟨one.more more,fun no => (two fun mem => no ?_).more more⟩
        rw [drop,List.map_cons,List.mem_cons] at mem
        rw [add]
        exact mem.resolve_left h
  · rename_i ge
    refine .ret ⟨inv,size,fun k row h => ⟨(rows k row h).1,(rows k row h).2 ?_⟩⟩
    have : again.val.length ≤ at_.val := by simpa using ge
    simp [List.drop_eq_nil_of_le this]

theorem take_exact (a : rounds.Asked) (waits : ∀ j : Nat, a.queued.val[j]? = some true → j ∈ a.next.val.map (·.val)) : Gives (rounds.Asked.take a) fun r =>
    r.1.val = a.next.val ∧ r.2.roots = a.roots ∧ r.2.rooted = a.rooted ∧ r.2.next.val = [] ∧ ∀ j : Nat, r.2.queued.val[j]? ≠ some true := by
  unfold rounds.Asked.take
  refine .step fun p run => ?_
  unfold rounds.Asked.take_loop at run
  have looped := Gives.loops (body := fun x => rounds.Asked.take_loop.body x.1 x.2)
    (post := fun p => p.1 = a.roots ∧ p.2.1 = a.rooted ∧ p.2.2.1 = a.next ∧ ∀ j : Nat, p.2.2.2.val[j]? ≠ some true)
    (fun x : rounds.Asked × Std.Usize => x.1.roots = a.roots ∧ x.1.rooted = a.rooted ∧ x.1.next = a.next ∧
      ∀ j : Nat, x.1.queued.val[j]? = some true → j ∈ (a.next.val.drop x.2.val).map (·.val))
    (fun x here => ?_) (x := (a,0#usize)) ⟨rfl,rfl,rfl,by simpa using waits⟩ p run
  · obtain ⟨roots,rooted,next_,clear⟩ := looped
    refine .step fun q run => ?_
    have run : (do let fresh ← ok (alloc.vec.Vec.new Std.Usize); ok (p.2.2.1,fresh)) = ok q := run
    simp only [bind_ok] at run
    obtain rfl := YieldLoop.same_value run
    exact .ret ⟨by rw [← next_],roots,rooted,rfl,clear⟩
  · obtain ⟨b,at_⟩ := x
    obtain ⟨roots,rooted,next_,clear⟩ := here
    dsimp only at roots rooted next_ clear ⊢
    unfold rounds.Asked.take_loop.body
    dsimp only
    split
    · rename_i lt
      have lt : at_.val < b.next.val.length := by simpa using lt
      refine .step fun k load => .step fun p open_ => .step fun m add => .ret ?_
      have load := got k load
      obtain ⟨_,back⟩ := got_mut p open_
      have add : m.val = at_.val + 1 := by
        have up := next at_ (alloc.vec.Vec.len b.next) (by simpa using lt)
        first | exact up.2 m add | exact up.1 m add
      refine ⟨roots,rooted,next_,fun j yes => ?_⟩
      dsimp only at yes ⊢
      rw [back] at yes
      by_cases h : j = k.val
      · rw [h] at yes
        by_cases w : k.val < b.queued.val.length
        · simp [List.getElem?_set_self w] at yes
        · rw [List.getElem?_eq_none (by simpa using w)] at yes; simp at yes
      · rw [List.getElem?_set_ne (Ne.symm h)] at yes
        have mem := clear j yes
        rw [next_] at load
        obtain ⟨w,is⟩ := List.getElem?_eq_some_iff.mp load
        rw [List.drop_eq_getElem_cons w,is,List.map_cons,List.mem_cons] at mem
        rw [add]
        exact mem.resolve_left h
    · rename_i ge
      have : a.next.val.length ≤ at_.val := by rw [← next_]; simpa using ge
      refine .ret ⟨roots,rooted,next_,fun j yes => ?_⟩
      have := clear j yes
      simp [List.drop_eq_nil_of_le ‹_›] at this

/-- Between two rounds. -/
structure Between (g : Rules T) (M : Nat → Nat → Prop) (first : Nat → List Nat) (sizes : List Nat) (a : rounds.Asked)
    (rd : List (alloc.vec.Vec Bool)) (S : List (Option T)) : Prop where
  inv : Inv g M first a S
  size : rd.map (·.val.length) = sizes
  rows : ∀ k row, rd[k]? = some row → Told g a.roots.val S k row.val ∧ Done g a.roots.val S k row.val
  worked : ∀ k, k < S.length → k ∉ a.next.val.map (·.val) → ∃ t, S[k]? = some (some t)

theorem rounds_exact {M first sizes} (rules : Follows inst o g) (closed : Closed g M) (grows : Grows g) {a : rounds.Asked}
    {rd : alloc.vec.Vec (alloc.vec.Vec Bool)} {states : alloc.vec.Vec (Option T)} (start : Between g M first sizes a rd.val states.val) :
    Gives (rounds.rounds inst a rd states o) fun r => ∀ out, r = .Ok out → out.val.length = states.val.length ∧
      ∃ b rd', Between g M first sizes b rd' out.val ∧ b.next.val = [] := by
  unfold rounds.rounds rounds.rounds_loop0
  refine .loops (fun x : rounds.Asked × alloc.vec.Vec (alloc.vec.Vec Bool) × alloc.vec.Vec (Option T) =>
    Between g M first sizes x.1 x.2.1.val x.2.2.val ∧ x.2.2.val.length = states.val.length) (fun x here => ?_) ⟨start,rfl⟩
  obtain ⟨b,now,S⟩ := x
  obtain ⟨here,long⟩ := here
  dsimp only at here long ⊢
  unfold rounds.rounds_loop0.body
  refine .step fun p take => ?_
  obtain ⟨again,c⟩ := p
  obtain ⟨list,roots,rooted,none_,clear⟩ := take_exact b here.inv.queued _ take
  dsimp only at list roots rooted none_ clear ⊢
  refine .step fun e empty => ?_
  have empty : e = decide (again.val = []) := by
    have := YieldLoop.same_value empty
    rw [← this]; simp
  split
  · rename_i yes
    refine .ret fun out is => ?_
    obtain rfl : S = out := by simpa using is
    exact ⟨long,b,_,here,by rw [← list]; simpa [empty] using yes⟩
  refine .step fun p open_ => ?_
  have open_ := YieldLoop.same_value open_
  have slice : p.1.val = S.val ∧ ∀ s, (p.2 s).val = s.val := by
    rw [← open_]; exact ⟨rfl,fun s => rfl⟩
  refine .step fun q kept => .step fun flow goes => ?_
  have kept_ := rules.keep _ _ _ q kept
  rw [seen,seen] at kept_
  have kept : q.1 = .Ok () → q.2.val.length = p.1.val.length ∧ ∀ k, (k < p.1.val.length → k ∈ again.val.map (·.val) →
      q.2.val[k]? = some (some (g.keep k (rootsOf c.roots.val k)))) ∧ (k ∉ again.val.map (·.val) → q.2.val[k]? = p.1.val[k]?) := kept_
  obtain ⟨result,s3⟩ := q
  cases result with
  | Err e =>
    obtain rfl := YieldLoop.same_value goes
    dsimp only
    refine .step fun r ran => .ret fun out is => ?_
    subst is
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
  | Ok u =>
    obtain rfl := YieldLoop.same_value goes
    dsimp only at kept ⊢
    obtain ⟨len,put⟩ := kept rfl
    rw [slice.1] at len put
    have worked : ∀ k, k ∈ again.val.map (·.val) → k < S.val.length → (p.2 s3).val[k]? = some (some (g.keep k (rootsOf c.roots.val k))) := by
      intro k mem lt; rw [slice.2]; exact (put k).1 lt mem
    have others : ∀ k, k ∉ again.val.map (·.val) → (p.2 s3).val[k]? = S.val[k]? := by
      intro k no; rw [slice.2]; exact (put k).2 no
    have inv := here.inv
    have met : ∀ {j s}, Met g b.roots.val S.val j s → Met g c.roots.val (p.2 s3).val j s := by
      rintro j s (root | ⟨t,at_,has⟩)
      · exact .inl (roots ▸ root)
      · by_cases mem : j ∈ again.val.map (·.val)
        · obtain ⟨r,eq,sub,_⟩ := inv.state j t at_
          exact .inr ⟨_,worked j mem (List.getElem?_eq_some_iff.mp at_).choose,grows j r _ s (by rw [roots]; exact sub) (eq ▸ has)⟩
        · exact .inr ⟨t,by rw [others j mem]; exact at_,has⟩
    have now_ : Inv g M first c (p.2 s3).val := by
      refine ⟨by rw [rooted,roots]; exact inv.marked,fun j h => absurd h (clear j),?_,by rw [roots]; exact inv.first,by rw [roots]; exact inv.below,?_⟩
      · rw [roots,inv.size,slice.2,len]
      · intro k t at_
        by_cases mem : k ∈ again.val.map (·.val)
        · have lt := (List.getElem?_eq_some_iff.mp at_).choose
          rw [slice.2,len] at lt
          rw [worked k mem lt] at at_
          exact ⟨_,by simpa using at_.symm,fun _ h => h,fun _ => rfl⟩
        · rw [others k mem] at at_
          obtain ⟨r,eq,sub,all⟩ := inv.state k t at_
          rw [roots]
          exact ⟨r,eq,sub,fun _ => all (list ▸ mem)⟩
    refine .step fun r run => .ret ?_
    obtain ⟨good,size,rows⟩ := round_inv rules closed now_ here.size (fun k row at_ => by
      obtain ⟨told,done_⟩ := here.rows k row at_
      refine ⟨fun s yes x mem => met (told s yes x mem),fun no t is => ?_⟩
      rw [others k no] at is
      exact ⟨(done_ t is).1,fun x mem => met ((done_ t is).2 x mem)⟩) r run
    refine ⟨⟨good,size,rows,fun k lt _ => ?_⟩,by dsimp only; rw [slice.2,len]; exact long⟩
    dsimp only at lt ⊢
    by_cases mem : k ∈ again.val.map (·.val)
    · exact ⟨_,worked k mem (by rw [slice.2,len] at lt; exact lt)⟩
    · rw [others k mem]
      exact here.worked k (by rw [slice.2,len] at lt; exact lt) (list ▸ mem)

end

theorem fresh (α : Type) (n : Std.Usize) : (alloc.vec.Vec.with_capacity α n).val = [] := by simp [alloc.vec.Vec.with_capacity]

theorem new_exact (roots : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (read : Slice (alloc.vec.Vec Bool)) :
    Gives (rounds.Asked.new roots read) fun a => a.roots = roots ∧ (∀ j s, Marked a.rooted.val j s → s ∈ rootsOf roots.val j) ∧
      a.next.val.map (·.val) = List.range roots.val.length ∧ ∀ j : Nat, a.queued.val[j]? ≠ some true := by
  unfold rounds.Asked.new
  refine .step fun p run => .step fun waits fill => .ret ?_
  have fill := YieldLoop.filled _ _ _ (fun _ => rfl) waits fill
  unfold rounds.Asked.new_loop0 at run
  have looped := Gives.loops (body := fun x => rounds.Asked.new_loop0.body roots read x.1 x.2.1 x.2.2)
    (post := fun p => (∀ j s, Marked p.1.val j s → s ∈ rootsOf roots.val j) ∧ p.2.val.map (·.val) = List.range roots.val.length)
    (fun x : alloc.vec.Vec (alloc.vec.Vec Bool) × alloc.vec.Vec Std.Usize × Std.Usize => (∀ j s, Marked x.1.val j s → s ∈ rootsOf roots.val j) ∧
      x.1.val.length = x.2.2.val ∧ x.2.1.val.map (·.val) = List.range x.2.2.val ∧ x.2.2.val ≤ roots.val.length)
    (fun x here => ?_) (x := (alloc.vec.Vec.with_capacity _ _,alloc.vec.Vec.with_capacity _ _,0#usize))
    ⟨fun j s ⟨_,h,_⟩ => by simp [fresh] at h,by simp [fresh],by simp [fresh],by simp⟩ p run
  · exact ⟨rfl,looped.1,looped.2,fun j h => by dsimp only at h; rw [fill,List.getElem?_replicate] at h; split at h <;> simp at h⟩
  obtain ⟨rooted,queue,k⟩ := x
  obtain ⟨marked,long,list,le⟩ := here
  dsimp only at marked long list le ⊢
  unfold rounds.Asked.new_loop0.body
  dsimp only
  split
  · rename_i lt
    have lt : k.val < roots.val.length := by simpa using lt
    refine .step fun row _ => .step fun blank fill => .step fun marks run => .step fun rooted' add => .step fun queue' put_ => .step fun m plus => .ret ?_
    have fill := YieldLoop.filled _ _ _ (fun _ => rfl) blank fill
    have add := pushed rooted' add
    have put_ := pushed queue' put_
    have plus : m.val = k.val + 1 := by
      have up := next k (alloc.vec.Vec.len roots) (by simpa using lt)
      first | exact up.2 m plus | exact up.1 m plus
    unfold rounds.Asked.new_loop0_loop0 at run
    have inner := Gives.loops (body := fun x => rounds.Asked.new_loop0_loop0.body roots k x.1 x.2)
      (post := fun v => ∀ s : Nat, v.val[s]? = some true → s ∈ rootsOf roots.val k.val)
      (fun x : alloc.vec.Vec Bool × Std.Usize => ∀ s : Nat, x.1.val[s]? = some true → s ∈ rootsOf roots.val k.val)
      (fun x here => ?_) (x := (blank,0#usize)) (fun s h => by
        dsimp only at h; rw [fill,List.getElem?_replicate] at h; split at h <;> simp at h) marks run
    · refine ⟨fun j s h => ?_,by simp [add,long,plus],?_,by dsimp only; omega⟩
      · obtain ⟨r,at_,yes⟩ := h
        dsimp only at at_
        rw [add,List.getElem?_append] at at_
        split at at_
        · exact marked j s ⟨r,at_,yes⟩
        · rename_i ge
          have zero : j - rooted.val.length = 0 := by
            by_contra no
            rw [List.getElem?_eq_none (by simp; omega)] at at_; simp at at_
          rw [zero] at at_
          obtain rfl : marks = r := by simpa using at_
          obtain rfl : j = k.val := by omega
          exact inner s yes
      · dsimp only; rw [put_,plus,List.map_append,list,List.range_succ]; rfl
    · obtain ⟨now,at_⟩ := x
      dsimp only at here ⊢
      unfold rounds.Asked.new_loop0_loop0.body
      refine .step fun v load => ?_
      have load := got v load
      dsimp only
      split
      · refine .step fun i load1 => .step fun p open_ => .step fun m _ => .ret fun s yes => ?_
        have load1 := got i load1
        obtain ⟨_,back⟩ := got_mut p open_
        dsimp only at yes
        rw [back] at yes
        by_cases h : s = i.val
        · rw [h]; simp only [rootsOf,load,Option.map_some,Option.getD_some]
          exact List.mem_map_of_mem (List.mem_of_getElem? load1)
        · rw [List.getElem?_set_ne (Ne.symm h)] at yes; exact here s yes
      · exact .ret here
  · rename_i ge
    have : k.val = roots.val.length := by
      have : ¬k.val < roots.val.length := by simpa using ge
      omega
    exact .ret ⟨marked,by rw [list,this]⟩

/-- What `settle` returned, for the first roots `first`. `sizes` has the number of sections of each object. -/
structure Settled {T : Type} (g : Rules T) (first : Nat → List Nat) (sizes : List Nat) (out : List (Option T)) (roots : Nat → List Nat) : Prop where
  /-- Each object keeps what follows from its roots. -/
  keeps : ∀ k, k < out.length → out[k]? = some (some (g.keep k (roots k)))
  given : ∀ k, ∀ x ∈ first k, x ∈ roots k
  /-- What a section that is kept asks for is a root or is kept. -/
  uses : ∀ k n s, sizes[k]? = some n → s < n → k < out.length → g.has (g.keep k (roots k)) s = true → ∀ x ∈ g.uses k s,
    x.2.val ∈ roots x.1.val ∨ g.has (g.keep x.1.val (roots x.1.val)) x.2.val = true
  whole : ∀ k, k < out.length → k < sizes.length → ∀ x ∈ g.whole k (g.keep k (roots k)),
    x.2.val ∈ roots x.1.val ∨ g.has (g.keep x.1.val (roots x.1.val)) x.2.val = true
  /-- Nothing more is a root than what has to be. -/
  least : ∀ M : Nat → Nat → Prop, Closed g M → (∀ k, ∀ x ∈ first k, M k x) → ∀ k, ∀ x ∈ roots k, M k x

/-- **`settle` keeps all that the roots and the kept sections ask for, and no more.** -/
theorem settle_exact {T O : Type} {inst : rounds.Objects O T} {o : O} {g : Rules T} (rules : Follows inst o g) (grows : Grows g)
    (roots : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (read : alloc.vec.Vec (alloc.vec.Vec Bool)) (states : alloc.vec.Vec (Option T))
    (unread : ∀ row ∈ read.val, ∀ mark ∈ row.val, mark = false) (none_ : ∀ s ∈ states.val, s = none) (same : states.val.length = roots.val.length) :
    Gives (rounds.settle inst roots read states o) fun r => ∀ out, r = .Ok out → out.val.length = roots.val.length ∧
      ∃ R, Settled g (rootsOf roots.val) (read.val.map (·.val.length)) out.val R := by
  unfold rounds.settle
  refine .step fun a run => ?_
  obtain ⟨is,marked,all,clear⟩ := new_exact roots _ a run
  let M (k s : Nat) : Prop := ∀ N : Nat → Nat → Prop, Closed g N → (∀ k, ∀ x ∈ rootsOf roots.val k, N k x) → N k s
  have closed : Closed g M := ⟨fun k r sub s has N c f => c.keeps k r (fun x h => sub x h N c f) s has,
    fun k s h x mem N c f => c.uses k s (h N c f) x mem,fun k r sub x mem N c f => c.whole k r (fun y h => sub y h N c f) x mem⟩
  have blank : ∀ k t, states.val[k]? ≠ some (some t) := fun k t h => by
    have := none_ _ (List.mem_of_getElem? h); simp at this
  have start : Between g M (rootsOf roots.val) (read.val.map (·.val.length)) a read.val states.val := by
    refine ⟨⟨by rw [is]; exact marked,fun j h => absurd h (clear j),by rw [is,same],by rw [is]; exact fun _ _ h => h,
      by rw [is]; exact fun k x h N _ f => f k x h,fun k t h => absurd h (blank k t)⟩,rfl,fun k row at_ => ⟨fun s yes => ?_,fun t h => absurd h (blank k t)⟩,
      fun k lt no => absurd (by rw [all,List.mem_range,← same]; exact lt) no⟩
    have := unread row (List.mem_of_getElem? at_) _ (List.mem_of_getElem? yes)
    simp at this
  refine (rounds_exact rules closed grows start).imp fun r h out eq => ?_
  obtain ⟨long,b,rd,done_,empty⟩ := h out eq
  have state : ∀ k t, out.val[k]? = some (some t) → t = g.keep k (rootsOf b.roots.val k) := by
    intro k t at_
    obtain ⟨r,eq,_,now⟩ := done_.inv.state k t at_
    rw [eq,now (by simp [empty])]
  have keeps : ∀ k, k < out.val.length → out.val[k]? = some (some (g.keep k (rootsOf b.roots.val k))) := by
    intro k lt
    obtain ⟨t,at_⟩ := done_.worked k lt (by simp [empty])
    rw [at_,state k t at_]
  have met : ∀ {j s}, Met g b.roots.val out.val j s → s ∈ rootsOf b.roots.val j ∨ g.has (g.keep j (rootsOf b.roots.val j)) s = true := by
    rintro j s (h | ⟨t,at_,has⟩)
    · exact .inl h
    · exact .inr (state j t at_ ▸ has)
  refine ⟨long.trans same,rootsOf b.roots.val,keeps,done_.inv.first,fun k n s size small lt has x mem => ?_,fun k lt inside x mem => ?_,
    fun N c f k x h => done_.inv.below k x h N c f⟩
  · rw [← done_.size,List.getElem?_map] at size
    obtain ⟨row,at_,rfl⟩ := Option.map_eq_some_iff.mp size
    obtain ⟨told,finished⟩ := done_.rows k row at_
    exact met (told s ((finished _ (keeps k lt)).1 s small has) x mem)
  · rw [← done_.size,List.length_map] at inside
    exact met (((done_.rows k _ (List.getElem?_eq_getElem inside)).2 _ (keeps k lt)).2 x mem)

/-! The three objects of SettledObjectsCases.lean meet the assumptions. -/
namespace Example
open SettledObjectsCases (Kept objects)

def rules : Rules Kept := ⟨fun _ r => r,fun t s => t.contains s,SettledObjectsCases.uses,SettledObjectsCases.whole⟩

theorem same_tell (states : Slice (Option Kept)) : ∀ (l : List Ask) (a : rounds.Asked),
    SettledObjectsCases.tell SettledObjectsCases.has states a l = tell objects () states a l
  | [],_ => rfl
  | x :: rest,a => by
    unfold SettledObjectsCases.tell tell
    refine congrArg (rounds.Asked.ask objects a () states x.1 x.2 >>= ·) (funext fun b => same_tell states rest b)

theorem follows : Follows objects () rules where
  keep again roots states := .ret fun _ => by
    refine ⟨by simp [SettledObjectsCases.worked],fun k => ⟨fun lt mem => ?_,fun no => ?_⟩⟩
    · simp only [SettledObjectsCases.worked,Slice.from_val,List.getElem?_mapIdx,List.getElem?_eq_getElem lt,Option.map_some,ite_eq_left mem]
      rfl
    · simp only [SettledObjectsCases.worked,Slice.from_val,List.getElem?_mapIdx,ite_eq_right no]
      simp
  has _ _ := rfl
  uses k s states a := same_tell states _ a
  whole k t states a := same_tell states _ a

theorem grows : Grows rules := fun k r r' s sub has => by
  simp only [rules,List.contains_iff_mem] at has ⊢
  exact sub s has

example : Gives (rounds.settle objects SettledObjectsCases.roots SettledObjectsCases.read SettledObjectsCases.states ()) fun r =>
    ∀ out, r = .Ok out → ∃ R, Settled rules (rootsOf SettledObjectsCases.roots.val) [3,3,3] out.val R :=
  (settle_exact follows grows _ _ _ (by simp [SettledObjectsCases.read,SettledObjectsCases.blank]) (by simp [SettledObjectsCases.states])
    (by simp [SettledObjectsCases.states,SettledObjectsCases.roots])).imp fun _ h out eq => (h out eq).2
end Example

#print axioms settle_exact
end SettledObjects
