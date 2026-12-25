import ShortAgree
import ShortVerdictProofs
import LinkReferenceSystemEquivalence

/-! What follows if the Lean linker reads a command as the short rules do: a file that means what the Lean linker says is a correct program for the command. -/
namespace Short.Agree
open Std
open SystemLink (ObjectFile Input Options Choosing)
open SystemLink.Meaning

/-- The files that a command names itself have paths that no other file has. -/
@[instance_reducible] def namedTag (p : Selection) : Tag := ⟨fun o f => o.member = false → ∀ k < p.link.source.files.size, p.link.source.files[k]!.path = f.path → p.named.contains k = true⟩

theorem symbol_sound {s : Symbol} {y : SystemLink.InputSymbol} (ok : symbol s y = true) :
    SystemLink.letters y.name = s.name ∧ y.binding = s.bind ∧ y.kind = s.kind ∧ s.same = none ∧ y.value = s.value ∧ y.size = s.size ∧
      (y.location = .undefined ∧ s.place = 0 ∧ s.common = false ∧ s.absolute = false ∨
       y.location = .common ∧ s.place ≠ 0 ∧ s.common = true ∧ s.absolute = false ∨
       y.location = .absolute ∧ s.place ≠ 0 ∧ s.common = false ∧ s.absolute = true ∨
       y.location = .inside s.place ∧ s.place ≠ 0 ∧ s.common = false ∧ s.absolute = false) := by
  unfold symbol at ok
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩ := ok
  refine ⟨a,b,c,d,e,f,?_⟩
  split at g <;> simp_all

theorem section_sound {b : ByteArray} {i : Nat} {s : Section} {c : SystemLink.Contribution} {rs : List Reloc} (ok : section_ b i s c rs = true) :
    SameSection b i s c ∧ (s.loaded = true → rs = c.relocs.toList.map fun r => ⟨s.source r.offset,r.code,r.symbol,r.addend⟩) := by
  unfold section_ at ok
  simp only [Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b_⟩,c_⟩,d⟩,e⟩,f⟩,g⟩,h⟩,rest⟩ := ok
  refine ⟨⟨a,b_,c_,d,e,f,g,h,fun live => ?_,fun live stored => ?_⟩,fun live => ?_⟩
  · exact ((rest.resolve_left (by simp [live])).1).1
  · have := ((rest.resolve_left (by simp [live])).2).resolve_left stored
    exact ⟨this.1,fun real => of_decide_eq_true (this.2.resolve_left real)⟩
  · exact ((rest.resolve_left (by simp [live])).1).2

theorem object_sound {o : Object} {f : ObjectFile} (ok : object o f = true) : SameObject o f := by
  unfold object at ok
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨count,first⟩,machine⟩,symbols⟩,groups⟩,plain⟩,size⟩,sections⟩ := ok
  have at_ : ∀ {α : Type} [Inhabited α] {xs : Array α} {i : Nat} {s : α}, xs[i]? = some s → i < xs.size ∧ xs[i]! = s := by
    intro α _ xs i s h
    exact ⟨(Array.getElem?_eq_some_iff.mp h).1,by rw [getElem!_def,h]⟩
  have row : ∀ (i : Nat) (s : Symbol), o.symbols[i]? = some s → i ≠ 0 → symbol s f.symbols[i]! = true := by
    intro i s h ne
    obtain ⟨lt,e⟩ := at_ h
    have := symbols i lt
    rw [e] at this
    simpa [ne] using this
  refine ⟨count,fun s h => ?_,machine,fun i s h ne => ?_,groups,fun n lt => (plain n lt).1,fun n lt global k place => ?_,fun i s h ne => ?_,⟨size,fun n s h => ?_⟩,fun n s h live => ?_⟩
  · rw [h] at first
    simpa [and_assoc] using first
  · obtain ⟨a,b,c,d,_,_,e⟩ := symbol_sound (row i s h ne)
    exact ⟨a,b,c,d,e⟩
  · have := (plain n lt).2
    rw [place] at this
    simpa [global] using this
  · obtain ⟨_,_,_,_,a,b,_⟩ := symbol_sound (row i s h ne)
    exact ⟨a,b⟩
  · obtain ⟨lt,e⟩ := at_ h
    have := sections n lt
    rw [e] at this
    exact (section_sound this).1
  · obtain ⟨lt,e⟩ := at_ h
    have := sections n lt
    rw [e] at this
    exact (section_sound this).2 live

section
variable [Tag] {own : ObjectFile → Bool} (tags : ∀ o f, (o.member || own f) = true → Tag.tag o f)
include tags

theorem pool_sound {p : Pool} {fs : List ObjectFile} {whole : Bool} (ok : pool own p fs whole = true) : Choosing.Pairs (fun (m : Candidate) f => m.2 = whole ∧ Labelled m.1 f) p fs := by
  unfold pool at ok
  obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
  clear ok
  induction p generalizing fs with
  | nil => cases fs with
    | nil => exact .nil
    | cons => simp at len
  | cons m p ih => cases fs with
    | nil => simp at len
    | cons f fs =>
      rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
      have one := all.1
      simp only [Bool.and_eq_true,beq_iff_eq] at one
      exact .cons ⟨one.1.1,⟨object_sound one.1.2,tags _ _ one.2⟩⟩ (ih (by simpa using len) all.2)

set_option linter.unusedSectionVars false
mutual
theorem input_sound : ∀ (x : Input) {g rest : Group}, input own x g = some rest → ∃ front, g = front ++ rest ∧ SameInput front x
  | .object f, g, rest, ok => by
    cases g with
    | nil => simp [input] at ok
    | cons p g => cases p with
      | nil => simp [input] at ok
      | cons m ms =>
        obtain ⟨o,always⟩ := m
        cases always with
        | false => simp [input] at ok
        | true => cases ms with
          | cons => simp [input] at ok
          | nil =>
            simp only [input] at ok
            split at ok
            · rename_i yes
              cases ok
              obtain ⟨same,own_⟩ := Bool.and_eq_true_iff.mp yes
              exact ⟨[[(o,true)]],rfl,.object ⟨object_sound same,tags _ _ own_⟩⟩
            · cases ok
  | .archive fs whole, g, rest, ok => by
    cases g with
    | nil => simp [input] at ok
    | cons p g =>
      simp only [input] at ok
      split at ok
      · rename_i yes
        cases ok
        exact ⟨[p],rfl,.archive (pool_sound tags yes)⟩
      · cases ok
  | .group xs, g, rest, ok => by
    unfold input at ok
    obtain ⟨mid,one,last⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨front,e,items⟩ := inputs_sound xs one
    split at last
    · cases last; exact ⟨front ++ [[]],by rw [e]; simp,.group items⟩
    · cases last
  | .shared .., g, rest, ok => by simp [input] at ok
  | .behind .., g, rest, ok => by simp [input] at ok
theorem inputs_sound : ∀ (xs : List Input) {g rest : Group}, inputs own xs g = some rest → ∃ front, g = front ++ rest ∧ Items front xs
  | [], g, rest, ok => by
    unfold inputs at ok
    cases ok
    exact ⟨[],rfl,.nil⟩
  | x :: xs, g, rest, ok => by
    unfold inputs at ok
    obtain ⟨mid,one,last⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a,rfl,first⟩ := input_sound x one
    obtain ⟨b,rfl,more⟩ := inputs_sound xs last
    exact ⟨a++b,by rw [List.append_assoc],.cons first more⟩
end
end

theorem groups_sound [Tag] {own : ObjectFile → Bool} (tags : ∀ o f, (o.member || own f) = true → Tag.tag o f) : ∀ {gs : List Group} {xs : List Input}, gs.length = xs.length →
    ((gs.zip xs).all fun (g,x) => (input own x g).any (·.isEmpty)) = true → Choosing.Pairs SameInput gs xs
  | [], [], _, _ => .nil
  | [], _ :: _, len, _ => by cases len
  | _ :: _, [], len, _ => by cases len
  | g :: gs, x :: xs, len, all => by
    rw [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at all
    obtain ⟨rest,one,empty⟩ := any_some all.1
    obtain ⟨front,rfl,same⟩ := input_sound tags x one
    rw [List.isEmpty_iff.mp empty,List.append_nil]
    exact .cons same (groups_sound tags (by simpa using len) all.2)

/-- **What the Lean linker says about a command leads to the short description.** `p` is the program that a command asks for, as the claim about Bald has it.
If both read the command alike, then a file that means this program is correct for the words. -/
theorem asked_correct {fs : CoreLink.Files} {j : LinkReference.Command.Job} {src : LinkReference.ScriptSource.State} {o own : Options} {inputs_ : List Input} {p : Selection}
    (opened : (LinkReference.System.opened j : CoreLink.Snapshot _).run fs = .ok (src,o,inputs_)) (informed : LinkReference.System.informed j o inputs_ = .ok own)
    (program_ : (LinkReference.System.program j : CoreLink.Snapshot Selection).run fs = .ok p)
    {files : Name → Option ByteArray} {words : List String} {c : Command} (read : Command.of files words = some c) (same : agrees c own inputs_ p = true)
    {b : ByteArray} {extra : List SystemLink.Meaning.Section} {w : Places} {f : File} (found : Passed p b extra w f) : Correct files words b := by
  unfold LinkReference.System.program at program_
  obtain ⟨⟨_,_,_⟩,again,program_⟩ := LinkReference.System.snap_ok.mp program_
  cases opened.symm.trans again
  have program_ := LinkReference.System.lift_ok.mp program_
  obtain ⟨_,again,program_⟩ := CoreLink.bind_ok.mp program_
  cases informed.symm.trans again
  obtain ⟨⟨fate,number⟩,settled_,program_⟩ := CoreLink.bind_ok.mp program_
  obtain ⟨⟨last,atoms⟩,trimmed,program_⟩ := CoreLink.bind_ok.mp program_
  have made := Except.ok.inj program_
  have plan : p.options = last.options ∧ p.link = last.link ∧ p.atoms = atoms.toArray := by rw [← made]; exact ⟨rfl,rfl,rfl⟩
  clear made program_
  letI := namedTag p
  unfold agrees at same
  dsimp only at same
  simp only [Bool.and_eq_true] at same
  obtain ⟨⟨⟨set,libraries⟩,len⟩,all⟩ := same
  have pairs := groups_sound (fun o f is member k lt path => ?_) (beq_iff_eq.mp len) all
  · unfold settings covers at set
    simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,Option.isNone_iff_eq_none,List.isEmpty_iff,Bool.or_eq_true] at set
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨moves,shared⟩,defined_⟩,gnu⟩,machine⟩,script⟩,lazy_⟩,definitions⟩,tolerant⟩,ignored⟩,versions⟩,multiple⟩,stack_⟩,wanted⟩,entry⟩,index⟩ := set
    have whole : Command.inputs files words = some (select #[] c.request.names (groups c),c.request) := by
      unfold Command.inputs
      rw [read]
      dsimp only [Option.bind_some]
      simp only [defined_,gnu]
      rfl
    refine ⟨_,c.request,whole,fun o mo => ?_,?_⟩
    · refine Verdict.select_from (P := fun o => num o.bytes 16 2 ≠ 3) _ (fun g hg q hq m hm => ?_) (by simp) o mo
      simpa using List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp libraries g hg) q hq) m hm
    · refine links ⟨machine,script,lazy_,definitions,⟨tolerant,ignored⟩,versions,by rw [moves]; cases c.request.moves <;> simp⟩ (fun n => ?_) pairs settled_ trimmed
        plan (fun f _ lt tag member => tag member f lt rfl) found ⟨by rw [moves]; cases c.request.moves <;> rfl,fun h => index.resolve_left (by simp [h]),entry,stack_,multiple⟩
      rw [← wanted,List.mem_map]
      constructor
      · rintro ⟨m,hm,e⟩; rw [← SystemLink.letters_injective e]; exact hm
      · intro hn; exact ⟨n,hn,rfl⟩
  · -- A path that some other file has isn't one of the command.
    have fine : _ := (Bool.or_eq_true_iff.mp is).resolve_left (by rw [member]; exact Bool.false_ne_true)
    cases h : p.named.contains k with
    | true => rfl
    | false =>
      rw [Bool.not_eq_true',HashSet.contains_ofList,← Bool.not_eq_true,List.contains_iff_mem] at fine
      exact absurd (List.mem_map.mpr ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr lt,by rw [h]; rfl⟩,path⟩) fine

end Short.Agree
