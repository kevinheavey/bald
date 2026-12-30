import MachoRelocRead

/-! What a difference assumes about the section that has it (`Source`), from what reading and cutting prove. -/
open Aeneas Aeneas.Std Result
open bald_macho_reloc hiding Site
open MachoLink (Section Symbol Atom ObjectFile Fixup)
open MachoLink.Bald (Held Parts)
namespace MachoRelocSource
open MachoTargets (Object Sect Entry Info type external number)
open MachoRelocRead
open MachoRelocApart (spot)
open MachoAtomStarts (Starts)
open MachoLink.Read (divide recordCuts)

variable {x : Object} {h : Held} {parts : Parts} {allowed : Nat → Nat → Prop} {file : ObjectFile}

/-- The sections of an object file have addresses of their own. -/
def Apart (file : ObjectFile) : Prop := ∀ (i j : Nat) (s t : Section), i ≠ j → file.sections[i]? = some s → file.sections[j]? = some t →
  s.address+s.size ≤ t.address ∨ t.address+t.size ≤ s.address

/-- A row without debuggers' bits is not for debuggers. -/
theorem plain_iff (y : Entry) : y.n_type.val &&& 0xe0 = 0 ↔ y.n_type.val < 32 := by
  have all : ∀ b : BitVec 8, (b.toNat &&& 0xe0 = 0 ↔ b.toNat < 32) := by decide
  exact all y.n_type.bv

/-- **Atoms start at the same places** inside a section. -/
theorem starts_iff (cuts : Cuts x h parts allowed) (means : h.Means file) (well : file.WellFormed) (apart : Apart file) {k : Nat} {sc : Section} (sect : file.sections[k]? = some sc) {z : Nat}
    (low : sc.address < z) (high : z < sc.address+sc.size) : (∃ y ∈ x.symbols.val, Starts y ∧ y.n_value.val = z) ↔
      ∃ (i : Nat) (m : Symbol), file.symbols[i]? = some m ∧ m.location = .inside k ∧ MachoLink.Read.Symbol.divides m = true ∧ m.value = z := by
  have bit (d : Std.U16) : (d.val &&& 0x200 == 0) = true ↔ d.val/2^9 % 2 = 0 := by
    rw [beq_iff_eq,show 0x200 = 2^9 from rfl,Nat.and_two_pow,Nat.testBit_eq_decide_div_mod_eq]
    by_cases b : d.val/2^9 % 2 = 1 <;> simp
  constructor
  · rintro ⟨y,mem,⟨seven,plain,alone⟩,value⟩
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨j,s,_,sym,_,same,desc,location,_⟩ := symbol_read cuts means at_ ((plain_iff y).mpr plain)
    refine ⟨j,s,sym,?_,by unfold MachoLink.Read.Symbol.divides; rw [desc]; exact (bit _).mpr alone,by rw [same]; exact value⟩
    have here := well.symbols s (Array.mem_of_getElem? sym)
    unfold MachoLink.Symbol.WellFormed at here
    cases place : s.location with
    | inside k1 =>
      rw [place] at here
      obtain ⟨lt,from_,to_⟩ := here
      by_contra no
      have ne : k ≠ k1 := fun e => no (by rw [e])
      have := apart k k1 sc _ ne sect (Array.getElem?_eq_getElem lt)
      rw [same,value] at from_ to_
      omega
    | absolute => rw [place] at location; omega
    | undefined => rw [place] at location; omega
    | common => rw [place] at location; omega
    | «alias» => rw [place] at location; omega
  · rintro ⟨i,m,sym,inside,divides,value⟩
    obtain ⟨n,number⟩ := (means.numbered i).mp (Array.getElem?_eq_some_iff.mp sym).1
    have number' : (MachoLink.Read.numbering h.rows 0)[n]? = some (some i) := by
      unfold Held.number at number
      cases e : (MachoLink.Read.numbering h.rows 0)[n]? with
      | none => rw [e] at number; cases number
      | some a => rw [e] at number; exact congrArg some number
    obtain ⟨_,r,hr,stab,_⟩ := MachoLink.Read.numbering_kept number'
    have lt : n < x.symbols.val.length := by
      rw [← cuts.reads.all,cuts.from_.rows]; exact (List.getElem?_eq_some_iff.mp hr).1
    have at_ := List.getElem?_eq_getElem lt
    obtain ⟨r',hr',same⟩ := cuts.reads.rows n _ at_
    rw [cuts.from_.rows,hr] at hr'
    cases hr'
    have plain : (x.symbols.val[n]).n_type.val &&& 0xe0 = 0 := by
      unfold MachoLink.Read.Row.stab at stab
      rw [same.type] at stab
      simpa using stab
    obtain ⟨j,s,number1,sym1,_,value1,desc,location,_⟩ := symbol_read cuts means at_ plain
    rw [number] at number1; cases number1
    rw [sym] at sym1; cases sym1
    rw [inside] at location
    refine ⟨_,List.getElem_mem lt,⟨location,(plain_iff _).mp plain,?_⟩,by rw [← value1]; exact value⟩
    unfold MachoLink.Read.Symbol.divides at divides
    rw [desc] at divides
    exact (bit _).mp divides

/-- How a difference of the claim's names what record `one` takes away. -/
def Less (x : Object) (h : Held) (one : Info) : Option MachoLink.Target → Prop
  | some (.symbol m) => external one ∧ h.number (number one) = some m ∧ ∃ y, x.symbols.val[number one]? = some y ∧ y.n_type.val &&& 0xe0 = 0
  | _ => ¬external one

/-- **What a difference assumes about its section.** Left are where the field is, how the claim divides the section, and that Bald cuts it only at symbols. -/
theorem source_is (cuts : Cuts x h parts allowed) (means : h.Means file) (well : file.WellFormed) (apart : Apart file) {n : Nat} {source : Sect} {one : Info}
    {p : MachoLink.Piece} {q : Fixup} {sc : Section} (at_ : x.sections.val[n]? = some source) (section_ : p.section_ = source.input_section.val)
    (sect : file.sections[source.input_section.val]? = some sc)
    (divided : ∃ (rows : _root_.Array Nat) (atoms : _root_.Array Atom) (n : Nat) (a : Atom), divide file p.section_ sc rows = .ok atoms ∧ atoms[n]? = some a ∧
      p.address = sc.address+a.start ∧ p.size = a.size ∧ ∀ i : Nat, i ∈ rows ↔ ∃ m, file.symbols[i]? = some m ∧ m.location = .inside p.section_)
    (records : recordCuts sc = .ok none) (place : spot source one = p.address+q.offset) (inside : q.offset < p.size) (after : source.addr.val ≤ spot source one)
    (may : ∀ c, c ≠ 0 → allowed source.input_section.val c → c = sc.size ∨ file.atoms = true ∧ ∃ (i : Nat) (m : Symbol), file.symbols[i]? = some m ∧
      m.location = .inside source.input_section.val ∧ MachoLink.Read.Symbol.divides m = true ∧ m.value = sc.address+c)
    (less : Less x h one q.kind.minus) : MachoRelocMinus.Source x source one file p q sc := by
  obtain ⟨sc1,t,ps,a,b,hsc,ht,hps,mem,_,_,_,_,pa,pz,ab,bz⟩ := piece_is cuts means at_
  rw [sect] at hsc; cases hsc
  have end_ : p.address+p.size ≤ sc.address+sc.size := by
    obtain ⟨rows,atoms,n,a,divided,at_,address,size,_⟩ := divided
    have := (MachoLink.Read.tiles_in (MachoLink.Read.divide_tiles divided) (x := (a.start,a.size)) (List.mem_of_getElem? (i := n) (by simp [at_]))).2
    dsimp only at this; omega
  constructor
  · exact section_
  · exact divided
  · exact records
  · exact place
  · exact inside
  · rw [means.atoms,← cuts.from_.atoms]; exact cuts.reads.atoms
  · exact ⟨by omega,after⟩
  · by_cases first : a = 0
    · left; omega
    · rcases may a first (cuts.from_.cuts _ ps hps _ mem first) with last | ⟨yes,i,m,sym,loc,divides,value⟩
      · omega
      · exact .inr ⟨yes,i,m,sym,by rw [section_]; exact loc,divides,by omega⟩
  · intro i m sym loc
    have here := well.symbols m (Array.mem_of_getElem? sym)
    unfold MachoLink.Symbol.WellFormed at here
    rw [loc,section_] at here
    obtain ⟨lt,from_,_⟩ := here
    cases Option.some.inj ((Array.getElem?_eq_getElem lt).symm.trans sect)
    exact from_
  · intro z low high
    rw [section_]
    exact starts_iff cuts means well apart sect low high
  · unfold Less at less
    split at less
    · rename_i m kind
      rw [kind]
      obtain ⟨ext,number_,y,hy,plain⟩ := less
      obtain ⟨j,s,number1,sym,_,value,_,location,own⟩ := symbol_read cuts means hy plain
      rw [number_] at number1; cases number1
      refine ⟨y,s,ext,hy,sym,value,?_⟩
      constructor
      · intro loc
        rw [loc] at location
        obtain ⟨k,p0,hk,hp⟩ := home_is cuts means hy plain location
        obtain ⟨loc',_⟩ := own k p0 hk hp location
        rw [loc,section_] at loc'
        exact ⟨location,k,p0,hk,hp,UScalar.eq_of_val_eq (by simpa using (MachoLink.Location.inside.inj loc').symm)⟩
      · rintro ⟨seven,k,p0,hk,hp,same⟩
        rw [(own k p0 hk hp seven).1,section_,same]
    · split
      · rename_i no _ m kind; exact absurd kind (no m)
      · exact less

#print axioms source_is

end MachoRelocSource
