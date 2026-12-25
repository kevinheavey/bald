import ShortVerdict
import ShortLinkProofs
import ShortInputProofs

/-! **The checker for whole commands is sound.** If it finds nothing wrong, then the file is a correct program for the words of the command. -/
namespace Short.Verdict
open Std
open SystemLink (ObjectFile Input Options Choosing)
open SystemLink.Meaning
open CoreLink (Result require bind_ok require_ok)

/-- Nothing else has to be known about the objects here. -/
local instance : Tag := ⟨fun _ _ => True⟩

theorem pairs_of {α β : Type} {f : α → Result β} {r : α → β → Prop} : ∀ {xs : List α} {ys : List β}, (∀ x ∈ xs, ∀ y, f x = .ok y → r x y) → xs.mapM f = .ok ys → Choosing.Pairs r xs ys
  | [], ys, _, ok => by cases ok; exact .nil
  | x :: xs, ys, each, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨rest,all,ok⟩ := bind_ok.mp ok
    cases ok
    exact .cons (each x List.mem_cons_self y one) (pairs_of (fun x hx => each x (List.mem_cons_of_mem _ hx)) all)

theorem object_sound {m : Candidate} {f : ObjectFile} (ok : object m = .ok f) : SameObject m.1 f := by
  unfold object at ok
  dsimp only at ok
  obtain ⟨g,read,ok⟩ := bind_ok.mp ok
  obtain ⟨_,same,ok⟩ := bind_ok.mp ok
  obtain ⟨_,machine,ok⟩ := bind_ok.mp ok
  obtain ⟨_,first,ok⟩ := bind_ok.mp ok
  obtain ⟨_,plain,ok⟩ := bind_ok.mp ok
  cases ok
  have same := beq_iff_eq.mp (require_ok.mp same)
  have machine := beq_iff_eq.mp (require_ok.mp machine)
  have first := require_ok.mp first
  have plain := List.all_eq_true.mp (require_ok.mp plain)
  rw [same]
  refine read_same read ⟨machine,fun s at_ => ?_,fun n lt => ?_,fun n lt global k place => ?_⟩
  · rw [← same] at at_
    rw [at_] at first
    simpa using first
  · have := plain n (List.mem_range.mpr lt)
    simp only [Bool.and_eq_true,beq_iff_eq] at this
    exact this.1
  · have := plain n (List.mem_range.mpr lt)
    simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at this
    have := this.2.resolve_left global
    rw [place] at this
    simpa using this

theorem archive_sound {p : Pool} {i : Input} (ok : archive p = .ok i) : SameInput [p] i := by
  unfold archive at ok
  dsimp only at ok
  obtain ⟨_,one,ok⟩ := bind_ok.mp ok
  obtain ⟨fs,all,ok⟩ := bind_ok.mp ok
  cases ok
  have one := List.all_eq_true.mp (require_ok.mp one)
  refine .archive ?_
  rw [List.toList_toArray]
  exact pairs_of (fun m hm f read => ⟨beq_iff_eq.mp (one m hm),object_sound read,trivial⟩) all

theorem group_sound : ∀ {g : Group} {is : List Input}, g.mapM archive = .ok is → Items g is
  | [], is, ok => by cases ok; exact .nil
  | p :: g, is, ok => by
    rw [List.mapM_cons] at ok
    obtain ⟨i,one,ok⟩ := bind_ok.mp ok
    obtain ⟨rest,all,ok⟩ := bind_ok.mp ok
    cases ok
    exact .cons (archive_sound one) (group_sound all)

theorem inputs_sound {gs : List Group} {is : List Input} (ok : inputs gs = .ok is) : Choosing.Pairs SameInput gs is := by
  unfold inputs at ok
  refine pairs_of (fun g _ i one => ?_) ok
  split at one
  · rename_i ps back
    have back : g = ps.reverse ++ [[]] := by rw [← List.reverse_reverse g,back]; simp
    cases e : ps.reverse.mapM archive with
    | error => rw [e] at one; cases one
    | ok all => rw [e] at one; cases one; rw [back]; exact .group (group_sound e)
  · rename_i p _ back
    have back : g = [p] := by rw [← List.reverse_reverse g,back]; rfl
    rw [back]; exact archive_sound one
  · cases one

/-- The files of a link come from the command. -/
theorem select_from {P : Object → Prop} (asked : List Name) {gs : List Group} : ∀ {x : Inputs}, (∀ g ∈ gs, ∀ p ∈ g, ∀ m ∈ p, P m.1) → (∀ o ∈ x, P o) → ∀ o ∈ select x asked gs, P o := by
  have pass_ : ∀ {ls : Looks} {x : Inputs}, (∀ l ∈ ls, P l.1.1) → (∀ o ∈ x, P o) → (∀ o ∈ (pass asked x ls).1, P o) ∧ ∀ l ∈ (pass asked x ls).2.1, P l.1.1 := by
    intro ls
    induction ls with
    | nil => intro x _ hx; exact ⟨hx,by simp [pass]⟩
    | cons l ls ih =>
      intro x hp hx
      have rest := fun k hk => hp k (List.mem_cons_of_mem _ hk)
      unfold pass
      split
      · refine ih rest fun o ho => ?_
        rcases Array.mem_push.mp ho with ho | rfl
        · exact hx o ho
        · exact hp l List.mem_cons_self
      · obtain ⟨a,b⟩ := ih rest hx
        exact ⟨a,fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hp l List.mem_cons_self) (b k)⟩
  have bare : ∀ {ls : Looks}, (∀ l ∈ ls, P l.1.1) → ∀ m ∈ ls.map (·.1), P m.1 := fun h m hm => by
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hm; exact h l hl
  have exhaust_ : ∀ (n : Nat) {ls : Looks} {x : Inputs}, (∀ l ∈ ls, P l.1.1) → (∀ o ∈ x, P o) →
      (∀ o ∈ (exhaust asked n x ls).1, P o) ∧ ∀ m ∈ (exhaust asked n x ls).2.1, P m.1 := by
    intro n
    induction n with
    | zero => intro ls x hp hx; exact ⟨hx,bare hp⟩
    | succ n ih =>
      intro ls x hp hx
      obtain ⟨a,b⟩ := pass_ hp hx
      unfold exhaust
      dsimp only
      split
      · exact ih b a
      · exact ⟨a,bare b⟩
  have turn_ : ∀ {g : Group} {x : Inputs}, (∀ p ∈ g, ∀ m ∈ p, P m.1) → (∀ o ∈ x, P o) → (∀ o ∈ (turn asked x g).1, P o) ∧ ∀ p ∈ (turn asked x g).2.1, ∀ m ∈ p, P m.1 := by
    intro g
    induction g with
    | nil => intro x _ hx; exact ⟨hx,by simp [turn]⟩
    | cons p ps ih =>
      intro x hg hx
      obtain ⟨a,b⟩ := exhaust_ (p.length+1) (ls := p.map (·,[])) (fun l hl => by
        obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hl; exact hg p List.mem_cons_self m hm) hx
      obtain ⟨d,e⟩ := ih (fun q hq => hg q (List.mem_cons_of_mem _ hq)) a
      unfold turn
      exact ⟨d,fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ b) (e q)⟩
  have rounds_ : ∀ (n : Nat) {g : Group} {x : Inputs}, (∀ p ∈ g, ∀ m ∈ p, P m.1) → (∀ o ∈ x, P o) → ∀ o ∈ turns asked n x g, P o := by
    intro n
    induction n with
    | zero => intro g x _ hx; exact hx
    | succ n ih =>
      intro g x hg hx
      obtain ⟨a,b⟩ := turn_ hg hx
      unfold turns
      dsimp only
      split
      · exact ih b a
      · exact a
  unfold select
  induction gs with
  | nil => intro x _ hx; exact hx
  | cons g gs ih =>
    intro x hg hx
    exact ih (fun h hh => hg h (List.mem_cons_of_mem _ hh)) (rounds_ _ (hg g List.mem_cons_self) hx)

/-- **A file that the checker accepts is a correct program for the command.** -/
theorem verdict_sound {files : Name → Option ByteArray} {words : List String} {b : ByteArray} (ok : verdict files words b = .ok []) : Correct files words b := by
  unfold verdict at ok
  dsimp only at ok
  split at ok
  · rename_i c command
    obtain ⟨_,still,ok⟩ := bind_ok.mp ok
    obtain ⟨_,names,ok⟩ := bind_ok.mp ok
    obtain ⟨_,libraries,ok⟩ := bind_ok.mp ok
    obtain ⟨is,read,ok⟩ := bind_ok.mp ok
    obtain ⟨y,planned,ok⟩ := bind_ok.mp ok
    obtain ⟨a,search,ok⟩ := bind_ok.mp ok
    obtain ⟨_,_,_,_,settled_,trimmed,one,two,three⟩ := prepare_plain planned
    obtain ⟨f,opened,ok⟩ := bind_ok.mp ok
    obtain ⟨_,fixed,ok⟩ := bind_ok.mp ok
    replace ok := Except.ok.inj ok
    obtain ⟨still,gnu⟩ := Bool.and_eq_true_iff.mp (require_ok.mp still)
    have gnu : c.request.lld = some false := by simpa using gnu
    have names := Bool.and_eq_true_iff.mp (require_ok.mp names)
    have libraries := require_ok.mp libraries
    have wanted := beq_iff_eq.mp names.1
    obtain ⟨failed,rest⟩ := List.append_eq_nil_iff.mp ok
    have rest := List.map_eq_nil_iff.mp rest
    · have fixed := require_ok.mp fixed
      have found : Command.inputs files words = some (select #[] c.request.names (c.items.map (·.map (·.map fun m => (c.request.wrap m.1,m.2)))),c.request) := by
        unfold Command.inputs
        rw [command]
        dsimp only [Option.bind_some]
        simp only [id,still,gnu,ite_true]
        rfl
      refine ⟨_,c.request,found,fun o mo => ?_,?_⟩
      · refine select_from (P := fun o => num o.bytes 16 2 ≠ 3) _ (fun g hg p hp m hm => ?_) (by simp) o mo
        simpa using List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp libraries g hg) p hp) m hm
      · refine links (o := options c.request (words.contains "now")) ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,by unfold options; cases c.request.moves <;> simp⟩ (fun n => ?_) (inputs_sound read) settled_ trimmed ⟨one,two,three⟩ (fun f _ lt _ _ => ?_) (extra := [])
          ⟨rfl,opened,fun t mt => ?_,rest,by simpa using fixed⟩ ⟨by unfold options; cases c.request.moves <;> rfl,fun h => h,beq_iff_eq.mp names.2,rfl,rfl⟩
        · rw [← wanted,List.mem_map]
          constructor
          · rintro ⟨m,hm,e⟩; rw [← SystemLink.letters_injective e]; exact hm
          · intro hn; exact ⟨n,hn,rfl⟩
        · dsimp only
          rw [HashSet.contains_ofList,List.contains_iff_mem,List.mem_range]
          exact lt
        · have := List.map_eq_nil_iff.mp failed
          have := List.filter_eq_nil_iff.mp this t mt
          simpa using this
  · cases ok

end Short.Verdict
