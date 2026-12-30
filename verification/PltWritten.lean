import SystemLinkMeaning

/-! Entries of the PLT as the claim sees them. Code that jumps through a word (`jmp *slot(%rip)`), perhaps behind `endbr64`, is an entry for this word. Until the
loader fills the word at the first call, it leads to code that names the relocation of the word and goes to the loader. These are the entries of `.plt`, `.plt.sec`
and `.iplt` on x86-64. -/
namespace SystemLink.Stages
open Std Relr Meaning

/-- A number in four bytes. -/
def four (n : Nat) : List Nat := [n%256,n/256%256,n/65536%256,n/16777216%256]

/-- The distance to `target` for an instruction that ends at `next`, in four bytes. -/
def distance (next target : Nat) : List Nat := four ((target+2^64-next) % 2^32)

/-- Such a distance fits. -/
def Reach (next target : Nat) : Prop := next ≤ target+2^31 ∧ target < next+2^31 ∧ target < 2^64

/-- Code at address `a` that nothing changes. -/
structure Code (c : Case) (a : Nat) (code : List Nat) : Prop where
  place : ∃ p, (∀ k n, 0 < n → k+n ≤ code.length → c.near (a+k) n = some (p+k)) ∧ ∀ k (h : k < code.length), Elf.bytes c.bytes (p+k) = code[k]
  fixed : ∀ k n, 0 < n → k+n ≤ code.length → c.constant (a+k) n 5 = true

theorem Code.read {c : Case} {a : Nat} {code : List Nat} (h : Code c a code) (k n : Nat) (some_ : 0 < n) (fits : k+n ≤ code.length) :
    ∃ p, c.near (a+k) n = some p ∧ (List.range n).map (fun i => Elf.bytes c.bytes (p+i)) = (code.drop k).take n := by
  obtain ⟨p,near,bytes⟩ := h.place
  refine ⟨_,near k n some_ fits,List.ext_getElem (by simp; omega) fun i low _ => ?_⟩
  have : i < n := by simpa using low
  simp [Nat.add_assoc,bytes (k+i) (by omega)]

theorem Code.drop {c : Case} {a : Nat} {code : List Nat} (h : Code c a code) (k : Nat) : Code c (a+k) (code.drop k) := by
  obtain ⟨p,near,bytes⟩ := h.place
  refine ⟨⟨p+k,fun j n some_ fits => ?_,fun j lt => ?_⟩,fun j n some_ fits => ?_⟩
  · rw [List.length_drop] at fits
    rw [Nat.add_assoc,near (k+j) n some_ (by omega),Nat.add_assoc]
  · have := lt
    rw [List.length_drop] at this
    rw [Nat.add_assoc,bytes (k+j) (by omega),List.getElem_drop]
  · rw [List.length_drop] at fits
    rw [Nat.add_assoc]; exact h.fixed (k+j) n some_ (by omega)

theorem Code.has {c : Case} {a : Nat} {code : List Nat} (h : Code c a code) (k : Nat) (l : List Nat) (some_ : 0 < l.length) (fits : k+l.length ≤ code.length) :
    c.has (a+k) l = ((code.drop k).take l.length == l) := by
  obtain ⟨p,near,read⟩ := h.read k l.length some_ fits
  have full : l.isEmpty = false := by cases l with | nil => cases some_ | cons => rfl
  simp [Case.has,near,read,full]

theorem Code.number {c : Case} {a : Nat} {code : List Nat} (h : Code c a code) (k n : Nat) (some_ : 0 < n) (fits : k+n ≤ code.length) :
    c.number (a+k) n = some (value ((code.drop k).take n)) := by
  obtain ⟨p,near,read⟩ := h.read k n some_ fits
  simp only [Case.number,near,Option.map_some,Elf.number,Store.read]
  rw [← read]

theorem value_four {n : Nat} (h : n < 2^32) : value (four n) = n := by
  simp only [four,value]
  omega

theorem Code.leads {c : Case} {a : Nat} {code : List Nat} (h : Code c a code) (k target : Nat) (fits : k+4 ≤ code.length)
    (is : (code.drop k).take 4 = distance (a+k+4) target) (reach : Reach (a+k+4) target) : c.leads (a+k) = some target := by
  obtain ⟨low,high,small⟩ := reach
  simp only [Case.leads,Case.displacement,h.number k 4 (by decide) fits,is,distance,value_four (Nat.mod_lt _ (by decide)),Option.map_some,Case.signed]
  split <;> congr 1 <;> omega

/-- An entry that jumps through the word at `site`: `[endbr64] jmp *site(%rip)`. -/
def through (front : List Nat) (a site : Nat) (rest : List Nat) : List Nat := front ++ [0xff,0x25] ++ distance (a+front.length+6) site ++ rest

/-- Code that names relocation `i` and goes to the loader: `[endbr64] push $i; jmp resolver`. -/
def late (front : List Nat) (a i resolver : Nat) (rest : List Nat) : List Nat := front ++ [0x68] ++ four i ++ [0xe9] ++ distance (a+front.length+10) resolver ++ rest

/-- The start of the PLT: `push table+8(%rip); jmp *table+16(%rip)`. -/
def head (a table : Nat) (rest : List Nat) : List Nat := [0xff,0x35] ++ distance (a+6) (table+8) ++ [0xff,0x25] ++ distance (a+12) (table+16) ++ rest

theorem Code.jump {c : Case} {a : Nat} {code : List Nat} (h : Code c a code) (k site : Nat) (fits : k+6 ≤ code.length) (op : (code.drop k).take 2 = [0xff,0x25])
    (is : (code.drop (k+2)).take 4 = distance (a+k+6) site) (reach : Reach (a+k+6) site) : c.jump (a+k) = some site := by
  have bare : c.has (a+k) [0xf2] = false := by
    rw [h.has k _ (by decide) (by simp; omega)]
    have : (code.drop k).take 1 = [0xff] := by
      have := congrArg (List.take 1) op
      simpa [List.take_take] using this
    simp [this]
  have found : c.has (a+k) [0xff,0x25] = true := by
    rw [h.has k _ (by decide) (by simpa using by omega)]
    simp [op]
  unfold Case.jump
  simp only [bare,Bool.false_eq_true,ite_false,found,ite_true]
  exact h.leads (k+2) site (by omega) is reach

theorem Code.skip {c : Case} {a b : Nat} {front l : List Nat} (h : Code c a (front ++ b :: l)) (landing : front = [] ∨ front = Case.endbr) (long : 3 ≤ l.length)
    (other : b ≠ 0xf3) : c.has a Case.endbr = (front == Case.endbr) ∧ c.skip a = a+front.length := by
  have is := h.has 0 Case.endbr (by decide) (by simp [Case.endbr]; omega)
  rw [Nat.add_zero,List.drop_zero] at is
  rcases landing with rfl | rfl
  · have none_ : c.has a Case.endbr = false := by
      rw [is]
      simp [Case.endbr,other]
    unfold Case.skip
    rw [none_]
    exact ⟨rfl,rfl⟩
  · have found : c.has a Case.endbr = true := by
      rw [is]
      simp [Case.endbr]
    unfold Case.skip
    rw [found]
    exact ⟨rfl,rfl⟩

/-- **An entry of the PLT is one in the sense of the claim**, for the word that it jumps through. If the program can see the address and asks for IBT, it has to start with
`endbr64`. If the loader fills the word at the first call, the word has to be ready for that (`lazily_exact`). -/
theorem entry_exact {c : Case} {a site : Nat} {front rest : List Nat} {seen : Bool} (landing : front = [] ∨ front = Case.endbr)
    (code : Code c a (through front a site rest)) (reach : Reach (a+front.length+6) site) (guarded : seen = true → features c.plan &&& 1 = 0 ∨ front = Case.endbr)
    (filled : ((c.view.sites[site]?).any fun e => c.view.machine.request e.code == some .jump) = true → c.view.eager = true ∨ c.lazily site = true) :
    c.entry a seen = some site := by
  have size : front.length+6 ≤ (through front a site rest).length := by simp [through,distance,four]
  have jumps : c.jump (a+front.length) = some site := by
    refine code.jump front.length site size ?_ ?_ reach
    · simp [through]
    · rcases landing with rfl | rfl <;> simp [through,distance,four,Case.endbr]
  have bare : c.has (a+front.length) [0xf2] = false := by
    rw [code.has front.length _ (by decide) (by simp; omega)]
    simp [through]
  have start := Code.skip (l := 0x25 :: (distance (a+front.length+6) site ++ rest)) (by simpa [through] using code) landing (by simp [distance,four]) (by decide)
  have fixed : c.constant a (front.length+6) 5 = true := code.fixed 0 _ (by omega) (by omega)
  unfold Case.entry
  simp only [start.2,bare,Bool.false_eq_true,ite_false,Nat.add_sub_cancel_left,fixed,start.1,Bool.true_and,bind,jumps,Option.bind_some,guard]
  have one : (!seen || features c.plan &&& 1 == 0 || front == Case.endbr) = true := by
    cases seen <;> simp at guarded ⊢; exact guarded
  have two : (!((c.view.sites[site]?).any fun e => c.view.machine.request e.code == some .jump) || c.view.eager || c.lazily site) = true := by
    cases e : (c.view.sites[site]?).any fun e => c.view.machine.request e.code == some .jump
    · rfl
    · simpa using filled e
  simp only [one,pure,ite_true,Option.bind_some,two]

theorem head_first (a table : Nat) (rest : List Nat) : ((head a table rest).drop 2).take 4 = distance (a+6) (table+8) := by
  unfold head distance
  generalize (table+8+2^64-(a+6)) % 2^32 = n
  rfl

theorem head_second (a table : Nat) (rest : List Nat) : ((head a table rest).drop 8).take 4 = distance (a+12) (table+16) := by
  unfold head distance
  generalize (table+16+2^64-(a+12)) % 2^32 = n
  generalize (table+8+2^64-(a+6)) % 2^32 = m
  rfl

/-- **Before the first call the word leads to the loader.** It holds the address of code that pushes the number `i` of its relocation and goes to the start of the PLT. This
pushes the second word of the GOT and jumps through the third, which the loader fills. -/
theorem lazily_exact {c : Case} {site a i resolver table sizes relocations : Nat} {s : Relr.Mapping.Segment} {front rest rest' : List Nat} (landing : front = [] ∨ front = Case.endbr)
    (word : c.number site 8 = some a) (code : Code c a (late front a i resolver rest)) (start : Code c resolver (head resolver table rest'))
    (small : i < 2^32) (near : Reach (a+front.length+10) resolver) (second : Reach (resolver+6) (table+8)) (third : Reach (resolver+12) (table+16))
    (got : c.view.tags.lookup 3 = some table) (empty : c.has (table+8) (List.replicate 16 0) = true)
    (own : s ∈ c.view.segments) (dynamic : s.kind = 2) (first : c.number table 8 = some s.vaddr)
    (size : c.view.tags.lookup 2 = some sizes) (inside : 24*i+24 ≤ sizes) (list : c.view.tags.lookup 23 = some relocations) (names : c.number (relocations+24*i) 8 = some site) :
    c.lazily site = true := by
  have long : front.length+10 ≤ (late front a i resolver rest).length := by simp [late,distance,four]
  have skip := (Code.skip (l := four i ++ [0xe9] ++ distance (a+front.length+10) resolver ++ rest) (by simpa [late] using code) landing (by simp [distance,four]) (by decide)).2
  have drop (l : List Nat) : (front ++ l).drop front.length = l := by simp
  have push : c.has (a+front.length) [0x68] = true := by
    rw [code.has _ _ (by decide) (by simp; omega)]; simp [late]
  have index : c.number (a+front.length+1) 4 = some i := by
    rw [Nat.add_assoc,code.number _ _ (by decide) (by omega)]
    rw [← List.drop_drop]
    simp only [late,List.append_assoc,drop]
    have (l : List Nat) : (([0x68] ++ (four i ++ l)).drop 1).take 4 = four i := rfl
    rw [this,value_four small]
  have bare : c.has (a+front.length+5) [0xf2] = false := by
    rw [Nat.add_assoc,code.has _ _ (by decide) (by simp; omega),← List.drop_drop]
    simp [late,four]
  have goes : c.has (a+front.length+5) [0xe9] = true := by
    rw [Nat.add_assoc,code.has _ _ (by decide) (by simp; omega),← List.drop_drop]
    simp [late,four]
  have to_ : c.leads (a+front.length+6) = some resolver := by
    rw [Nat.add_assoc]
    refine code.leads _ _ (by omega) ?_ near
    rw [← List.drop_drop]
    simp [late,four,distance,Nat.add_assoc]
  have sizeHead : 12 ≤ (head resolver table rest').length := by
    simp only [head,distance,four,List.length_append,List.length_cons,List.length_nil]
    omega
  have opens : c.has resolver [0xff,0x35] = true := by
    have := start.has 0 [0xff,0x35] (by decide) (by simp; omega)
    simpa [head] using this
  have one : c.leads (resolver+2) = some (table+8) := start.leads 2 _ (by omega) (head_first ..) second
  have two : c.jump (resolver+6) = some (table+16) := start.jump 6 _ (by omega) rfl (head_second ..) third
  have fixed := code.fixed front.length 10 (by decide) long
  have fixed' : c.constant resolver 12 5 = true := start.fixed 0 12 (by decide) (by omega)
  have holds : (c.view.segments.any fun s => s.kind == 2 && c.number table 8 == some s.vaddr) = true :=
    List.any_eq_true.mpr ⟨s,own,by simp [dynamic,first]⟩
  have ten : a+front.length+5+5-(a+front.length) = 10 := by omega
  unfold Case.lazily
  simp only [word,skip,push,index,bare,goes,ten,fixed,to_,opens,fixed',got,empty,holds,one,two,size,inside,list,names,bind,Option.bind_some,guard,pure,ite_true,
    Bool.false_eq_true,ite_false,Bool.true_and,beq_self_eq_true,Option.getD_some]

#print axioms Code.has
#print axioms Code.leads
#print axioms entry_exact
#print axioms lazily_exact
end SystemLink.Stages
