import MachoLoadLink
import MachoLoadExample
import MachoSmallLink

/-! Bald gives the image of `MachoSmallLink` the files that the Lean linker gives it. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open MachoLoadRun MachoLoadExample MachoSmallLink
namespace MachoLoadLinkExample

/-- `_f`, `_g` and `_h` are 0, 1 and 2. The library has the last. -/
def definers : Slice Std.Usize := slice [0#usize,1#usize,core.num.Usize.MAX]

section
variable (p n m k : Nat)

theorem names_are : names [a p n,b 2 m] = ["_f","_g","_h"] := rfl

theorem defines_are : ∀ i < 3, (setting start [main k] [a p n,b 2 m]).w.defines i = ([[0],[1,2],[]][i]?).getD [] ∧ (setting start [main k] [a p n,b 2 m]).w.refers i = ([[1],[],[0,2]][i]?).getD []
  | 0, _ => ⟨rfl,rfl⟩
  | 1, _ => ⟨rfl,rfl⟩
  | 2, _ => ⟨rfl,rfl⟩

theorem definers_are : ∀ i d, definers.val[i]? = some d → (setting start [main k] [a p n,b 2 m]).w.definer i = if d.val = Std.Usize.max then none else some d.val := by
  have offered : offers [a p n,b 2 m] = [("_f",0,p),("_g",1,2),("_h",1,2)] := rfl
  intro i d h
  rw [definers,slice_val] at h
  have big : ¬ 0 = Std.Usize.max ∧ ¬ 1 = Std.Usize.max := by constructor <;> scalar_tac
  match i with
  | 0 => simp at h; subst h; simp [setting,names_are,offered,provided,start,Std.HashMap.getElem?_insert,big]
  | 1 => simp at h; subst h; simp [setting,names_are,offered,provided,start,Std.HashMap.getElem?_insert,big]
  | 2 => simp at h; subst h; simp [setting,names_are,offered,provided,start]
  | i+3 => simp at h
end

/-- What the members, and then `main.o`, define and refer to. -/
def defined : List (alloc.vec.Vec Std.Usize) := [vec [0#usize],vec [1#usize,2#usize],vec []]
def undefined : List (alloc.vec.Vec Std.Usize) := [vec [1#usize],vec [],vec [0#usize,2#usize]]

theorem rows : ∀ m < 3, ∃ d u, defined[m]? = some d ∧ undefined[m]? = some u ∧ d.val.map (·.val) = ([[0],[1,2],[]][m]?).getD [] ∧ u.val.map (·.val) = ([[1],[],[0,2]][m]?).getD [] ∧
    (∀ i ∈ d.val, i.val < 3) ∧ ∀ i ∈ u.val, i.val < 3
  | 0, _ => ⟨_,_,rfl,rfl,by simp [vec_val],by simp [vec_val],by simp [vec_val],by simp [vec_val]⟩
  | 1, _ => ⟨_,_,rfl,rfl,by simp [vec_val],by simp [vec_val],by simp [vec_val],by simp [vec_val]⟩
  | 2, _ => ⟨_,_,rfl,rfl,by simp [vec_val],by simp [vec_val],by simp [vec_val],by simp [vec_val]⟩

theorem sorted (p : Nat) (le : p ≤ 2) (n m : Nat) : (offers [a p n,b 2 m]).Pairwise fun x y => x.2.2 ≤ y.2.2 := by
  rw [show offers [a p n,b 2 m] = [("_f",0,p),("_g",1,2),("_h",1,2)] from rfl]; simp [le]

/-- **`main.o library libx.a`** -/
theorem loaded : ∃ r v, MachoLink.Resolved.run start [[main 0],[a 2 1,b 2 2]] ["_main"] {} = .ok r ∧
    extract each each each MachoLoadExample.lookup silent { definers, undefined := slice (undefined.take 2) (by scalar_tac), forced := slice [] } (slice []) (slice [0#usize,2#usize])
      (slice [slice [0#usize],slice [1#usize,2#usize]]) () = ok v ∧
    r.files.toList.map some = ([main 0] ++ v.val.map fun x => file [main 0] [a 2 1,b 2 2] x.member.val).map fun c => c.file.toOption := by
  obtain ⟨r,ran⟩ := linked
  have line : (slice (undefined.take 2) (by scalar_tac)).val = undefined.take 2 := slice_val _ _
  obtain ⟨v,run,are⟩ := MachoLoadLink.link_is (many := each) (call := MachoLoadExample.lookup) (tell := silent) (first := each) (asked := each) (l := ()) (e := [main 0]) (z := [a 2 1,b 2 2])
    (input := { definers, undefined := slice (undefined.take 2) (by scalar_tac), forced := slice [] }) (eager := slice []) (roots := slice [0#usize,2#usize]) (f := slice [slice [0#usize],slice [1#usize,2#usize]])
    rfl rfl rfl (by simp [main,MachoLink.Candidate.new]) (by simp [a,b,MachoLink.Candidate.new]) (sorted 2 (by decide) 1 2) rfl rfl ran
    ⟨by rw [line]; rfl,fun m v h => (by
      rw [line,names_are] at *
      have lt : m < 2 := by simpa [undefined] using (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨_,u,_,hu,_,are,_,small⟩ := rows m (by omega)
      rw [List.getElem?_take_of_lt lt,hu] at h; cases h
      exact ⟨are.trans (defines_are 2 1 2 0 m (by omega)).2.symm,small⟩),fun m lt => (by
      have : m.val = 0 ∨ m.val = 1 := by have : m.val < 2 := lt; omega
      rcases this with h | h
      · exact ⟨slice [0#usize],⟨slice [0#usize],0⟩,[0#usize],by simp [MachoLoadExample.lookup,Slice.index_usize,slice_val,h],rfl,reads _ _,
          by rw [h]; rfl,by simp [names_are]⟩
      · exact ⟨slice [1#usize,2#usize],⟨slice [1#usize,2#usize],0⟩,[1#usize,2#usize],by simp [MachoLoadExample.lookup,Slice.index_usize,slice_val,h],rfl,
          reads _ _,by rw [h]; rfl,by simp [names_are]⟩),fun _ _ => ⟨_,rfl⟩⟩
    (slice_val _ _) (by simp [definers,slice_val,names_are]) (definers_are 2 1 2 0)
    (it1 := ⟨slice [],0⟩) (eager_ := []) rfl (reads _ _) (by simp) (fun i => iff_of_eq (congrArg (i ∈ ·) rfl))
    (it2 := ⟨slice [0#usize,2#usize],0⟩) (roots_ := [0#usize,2#usize]) rfl (reads _ _) (by simp [names_are])
    (fun i => by rw [show ["_main"].filterMap (setting start [main 0] [a 2 1,b 2 2]).number = [] from rfl,show (others [main 0] [a 2 1,b 2 2]).flatMap (setting start [main 0] [a 2 1,b 2 2]).w.refers = [0,2] from rfl]; simp)
  exact ⟨r,v,ran,run,are⟩

/-- `libx.a main.o library liby.a` -/
def line : ordered.Line :=
  { definers, defined := slice defined (by simp [defined]; scalar_tac), undefined := slice undefined (by simp [undefined]; scalar_tac), order := slice [0#usize,2#usize,1#usize],
    eager := slice [false,false,true] }

abbrev all := [a 0 0,main 1,b 2 2]

/-- **The same with archives on both sides.** -/
theorem mixed : ∃ r v, ∃ l : List Nat, MachoLink.Resolved.run start [[a 0 0],[main 1],[b 2 2]] ["_main"] { byPlace := true } = .ok r ∧ ordered.extract silent line (slice []) () = ok v ∧ l.Perm (v.val.map (·.val)) ∧
    (l.Pairwise fun x y => (file [main 1] [a 0 0,b 2 2] x).place ≤ (file [main 1] [a 0 0,b 2 2] y).place) ∧ r.files.toList.map some = l.map fun m => (file [main 1] [a 0 0,b 2 2] m).file.toOption := by
  obtain ⟨r,ran⟩ := linked_line
  obtain ⟨v,l,run,perm,places,files⟩ := MachoLoadLink.mixed_is (tell := silent) (l := ()) (line := line) (roots := slice []) (all := all) rfl rfl rfl (sorted 0 (by decide) 0 2) rfl rfl ran
    ⟨by simp only [line,slice_val]; rfl,by simp only [line,slice_val]; rfl,by simp only [line,slice_val]; rfl,by simp only [line,definers,slice_val]; rfl,fun m v h => (by
      simp only [line,slice_val] at h
      have lt : m < 3 := by simpa [defined] using (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨d,_,hd,_,are,_,small,_⟩ := rows m lt
      rw [hd] at h; cases h
      exact ⟨are.trans (defines_are 0 0 2 1 m lt).1.symm,small⟩),fun m v h => (by
      simp only [line,slice_val] at h
      have lt : m < 3 := by simpa [undefined] using (List.getElem?_eq_some_iff.mp h).1
      obtain ⟨_,u,_,hu,_,are,_,small⟩ := rows m lt
      rw [hu] at h; cases h
      exact ⟨are.trans (defines_are 0 0 2 1 m lt).2.symm,small⟩),definers_are 0 0 2 1,fun i m h => Nat.lt_trans (definer_able h) (by decide),fun _ _ => ⟨_,rfl⟩⟩
    (by simp only [line,slice_val]; rfl) (by simp only [line,slice_val]; rfl) (by simp [slice_val]) (fun i => by rw [slice_val]; exact iff_of_eq (congrArg (i ∈ ·) rfl))
  exact ⟨r,v,l,ran,run,perm,places,files⟩

/-- The members alone. The command wants all of `b.o`. -/
theorem forced : ∃ v t, extract each each each MachoLoadExample.lookup silent { definers, undefined := slice (undefined.take 2) (by scalar_tac), forced := slice [1#usize] } (slice []) (slice [0#usize,2#usize])
      (slice [slice [0#usize],slice [1#usize,2#usize]]) () = ok v ∧
    (world definers (slice [slice [0#usize],slice [1#usize,2#usize]]) (slice (undefined.take 2) (by scalar_tac))).loads 3 2 [] [0,2] [1] = .ok t ∧ values (v.val.map (·.member)) = t.placed := by
  obtain ⟨v,t,run,loads,placed⟩ := archives { definers, undefined := slice (undefined.take 2) (by scalar_tac), forced := slice [1#usize] } (slice [slice [0#usize],slice [1#usize,2#usize]]) (slice [])
    (slice [0#usize,2#usize]) (by simp [slice_val,undefined]) (by simp [slice_val,definers]) (by simp [slice_val,undefined,definers,vec_val]) (by simp [slice_val,definers,undefined])
    (by simp [slice_val]) (by simp [slice_val,definers]) (by simp [slice_val,values]) (by simp [slice_val,undefined])
  exact ⟨v,t,run,by simpa [definers,slice_val,undefined,values] using loads,placed⟩

theorem lined : MachoLoadListed.Input silent (crowd line) 3 3 line := by
  have := lines line (by simp [line,slice_val,defined,undefined]) (by simp [line,slice_val,undefined]) (by simp [line,slice_val,defined,definers,vec_val])
    (by simp [line,slice_val,undefined,definers,vec_val]) (by simp [line,slice_val,undefined,definers])
  simpa [line,slice_val,undefined,definers] using this

#print axioms loaded
#print axioms forced
#print axioms lined
#print axioms mixed
end MachoLoadLinkExample
