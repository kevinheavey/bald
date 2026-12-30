import SystemLinkReader

/-! The visibility of a symbol in the Lean linker is the one in the row that the older reader finds. -/
namespace SystemLink.Reader
open Relr.Elf.Objects (readInfoAs FileInfo)
open CoreLink (bind_ok ofLetters)
open Short (array_mapM_ok)

variable {path : String} {b : ByteArray} {o : ObjectFile} {f : FileInfo}

private theorem decoded_seen (ok : ObjectFile.decode b = .ok o) (x86 : o.machine = .x86) :
    ∃ i, Relr.Elf.Format.readInfo {} 1 62 b = .ok i ∧ ∀ (n : Nat) z, i.symbols[n]? = some z → o.symbols[n]!.visibility = z.other % 4 := by
  unfold ObjectFile.decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m machine
  obtain ⟨i,info,ok⟩ := bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨sections,_,ok⟩ := bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := bind_ok.mp ok
  have same : m = .x86 ∧ o.symbols = symbols := by
    split at ok
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨x86,rfl⟩
    · obtain ⟨_,_,ok⟩ := bind_ok.mp ok
      cases ok; exact ⟨x86,rfl⟩
  obtain ⟨rfl,eq⟩ := same
  refine ⟨i,info,fun n z hz => ?_⟩
  obtain ⟨_,rows⟩ := array_mapM_ok ys
  have lt := (Array.getElem?_eq_some_iff.mp hz).1
  obtain ⟨y,hy,read⟩ := rows n n (by simp [lt])
  rw [show i.symbols[n]! = z by rw [getElem!_def,hz]] at read
  rw [eq,getElem!_def,hy]
  change y.visibility = z.other % 4
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  obtain ⟨_,_,read⟩ := bind_ok.mp read
  have final : ∀ {name : String} {place : Location} {binding kind value size low : Nat},
      (pure (⟨name,binding,kind,z.other % 4,place,value,size,low⟩ : InputSymbol) : CoreLink.Result InputSymbol) = .ok y → y.visibility = z.other % 4 :=
    fun h => by cases h; rfl
  dsimp only at read
  repeat' split at read
  all_goals first
    | exact final read
    | (obtain ⟨_,_,read⟩ := bind_ok.mp read
       first
         | exact final read
         | (obtain ⟨_,_,read⟩ := bind_ok.mp read
            exact final read))

/-- The two low bits of `st_other`. -/
theorem seen (read : ObjectFile.read path b = .ok o) (x86 : o.machine = .x86) (old : readInfoAs 8 1 b = .ok f)
    {i : Nat} {z : Relr.Elf.Objects.Symbol} (at_ : f.symbols[i]? = some z) : o.symbols[i]!.visibility = z.other % 4 := by
  have ok := label_ok read
  cases decoded : ObjectFile.decode b with
  | error => rw [decoded] at ok; cases ok
  | ok raw =>
    rw [decoded] at ok
    cases Except.ok.inj ok
    obtain ⟨g,info,rows⟩ := decoded_seen decoded x86
    obtain ⟨rfl,_⟩ := sharedInfo old info
    exact rows i z at_

#print axioms seen
end SystemLink.Reader
