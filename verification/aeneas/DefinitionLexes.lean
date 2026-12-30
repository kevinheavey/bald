import Aeneas
import PeLinkDefinition

/-! What the Lean linker makes of the text of a definition file, one token after another. No translation is used here. -/
open PeLink.Link.Definition (Token lex blank stops)
namespace DefinitionLexes

/-- The text gives these tokens. -/
def Lexes (cs : List Char) (ts : List Token) : Prop := ∃ n, lex n cs = .ok ts

private theorem with_token {t : Token} {r : CoreLink.Result (List Token)} {out : List Token} (h : (do return t :: (← r) : CoreLink.Result _) = .ok out) :
    ∃ ts, r = .ok ts ∧ out = t :: ts := by
  cases r with
  | error e => cases h
  | ok ts => cases h; exact ⟨ts,rfl,rfl⟩

private theorem lexed (n : Nat) (c : Char) (cs : List Char) : lex (n+1) (c::cs) =
    if blank c || c == '\x0c' then lex n cs
    else if c == ';' then lex n (cs.dropWhile (· != '\n'))
    else if c == ',' then do return .comma :: (← lex n cs)
    else if c == '=' then match cs with
      | '='::cs => do return .twice :: (← lex n cs)
      | cs => do return .equal :: (← lex n cs)
    else if c == '"' then match cs.span (· != '"') with
      | (word,_::cs) => do return .word (String.ofList word) true :: (← lex n cs)
      | _ => .error "unterminated quotes"
    else do
      let (word,cs) := (c::cs).span (!stops ·)
      return .word (String.ofList word) false :: (← lex n cs) := by
  conv => lhs; unfold lex
  rfl

private theorem more : ∀ {n : Nat} {cs : List Char} {ts : List Token}, lex n cs = .ok ts → lex (n+1) cs = .ok ts := by
  intro n
  induction n with
  | zero => intro cs ts h; simp [lex] at h
  | succ n ih =>
    intro cs ts h
    cases cs with
    | nil => simpa [lex] using h
    | cons c cs =>
      rw [lexed] at h ⊢
      split at h
      · rename_i b; rw [ite_eq_left b]; exact ih h
      rename_i b; rw [ite_eq_right b]
      split at h
      · rename_i b; rw [ite_eq_left b]; exact ih h
      rename_i b; rw [ite_eq_right b]
      split at h
      · rename_i b; rw [ite_eq_left b]
        obtain ⟨_,a,rfl⟩ := with_token h; rw [ih a]; rfl
      rename_i b; rw [ite_eq_right b]
      split at h
      · rename_i b; rw [ite_eq_left b]
        split at h <;> (obtain ⟨_,a,rfl⟩ := with_token h; simp only [ih a]; rfl)
      rename_i b; rw [ite_eq_right b]
      split at h
      · rename_i b; rw [ite_eq_left b]
        split at h
        · obtain ⟨_,a,rfl⟩ := with_token h; simp only [ih a]; rfl
        · cases h
      · rename_i b; rw [ite_eq_right b]
        generalize (c::cs).span (!stops ·) = p at h ⊢
        obtain ⟨w,cs⟩ := p
        obtain ⟨_,a,rfl⟩ := with_token h; simp only [ih a]; rfl

theorem more_fuel {n m : Nat} (le : n ≤ m) {cs : List Char} {ts : List Token} (h : lex n cs = .ok ts) : lex m cs = .ok ts := by
  induction le with
  | refl => exact h
  | step _ ih => exact more ih

/-- There is only one way to read a text. -/
theorem Lexes.same {cs : List Char} {a b : List Token} : Lexes cs a → Lexes cs b → a = b := by
  rintro ⟨n,x⟩ ⟨m,y⟩
  have x := more_fuel (Nat.le_max_left n m) x
  have y := more_fuel (Nat.le_max_right n m) y
  rw [x] at y; cases y; rfl

theorem Lexes.nil : Lexes [] [] := ⟨1,rfl⟩

theorem Lexes.skip {c : Char} {cs : List Char} {ts : List Token} (b : (blank c || c == '\x0c') = true) : Lexes cs ts → Lexes (c::cs) ts := by
  rintro ⟨n,h⟩
  exact ⟨n+1,by rw [lexed,ite_eq_left b]; exact h⟩

theorem Lexes.comment {cs : List Char} {ts : List Token} : Lexes (cs.dropWhile (· != '\n')) ts → Lexes (';'::cs) ts := by
  rintro ⟨n,h⟩
  exact ⟨n+1,by rw [lexed]; exact h⟩

theorem Lexes.comma {cs : List Char} {ts : List Token} : Lexes cs ts → Lexes (','::cs) (.comma::ts) := by
  rintro ⟨n,h⟩
  refine ⟨n+1,?_⟩
  rw [lexed,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide),h]; rfl

theorem Lexes.twice {cs : List Char} {ts : List Token} : Lexes cs ts → Lexes ('='::'='::cs) (.twice::ts) := by
  rintro ⟨n,h⟩
  refine ⟨n+1,?_⟩
  rw [lexed,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide)]
  simp only [h]; rfl

theorem Lexes.equal {cs : List Char} {ts : List Token} (no : cs.head? ≠ some '=') : Lexes cs ts → Lexes ('='::cs) (.equal::ts) := by
  rintro ⟨n,h⟩
  refine ⟨n+1,?_⟩
  rw [lexed,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide)]
  split
  · exact absurd rfl no
  · simp only [h]; rfl

private theorem span_at {p : Char → Bool} {l r : List Char} (yes : ∀ x ∈ l, p x = true) (no : ∀ c, r.head? = some c → p c = false) : (l ++ r).span p = (l,r) := by
  rw [List.span_eq_takeWhile_dropWhile,List.takeWhile_append_of_pos yes,List.dropWhile_append_of_pos yes]
  cases r with
  | nil => simp
  | cons c r => simp [no c rfl]

theorem Lexes.quoted {w cs : List Char} {ts : List Token} (no : '"' ∉ w) : Lexes cs ts → Lexes ('"'::(w ++ '"'::cs)) (.word (String.ofList w) true::ts) := by
  rintro ⟨n,h⟩
  refine ⟨n+1,?_⟩
  rw [lexed,ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_right (by decide),ite_eq_left (by decide)]
  rw [span_at (p := (· != '"')) (fun x m => by simpa using fun e : x = '"' => no (e ▸ m)) (by intro c e; cases e; rfl)]
  simp only [h]; rfl

/-- Any other word goes to the next byte that ends one. -/
theorem Lexes.plain {c : Char} {w cs : List Char} {ts : List Token} (all : ∀ x ∈ c::w, stops x = false) (f : c ≠ '\x0c') (q : c ≠ '"')
    (last : ∀ x, cs.head? = some x → stops x = true) : Lexes cs ts → Lexes (c::w ++ cs) (.word (String.ofList (c::w)) false::ts) := by
  rintro ⟨n,h⟩
  refine ⟨n+1,?_⟩
  have own := all c List.mem_cons_self
  have parts : blank c = false ∧ c ≠ '=' ∧ c ≠ ',' ∧ c ≠ ';' := by simpa [stops,and_assoc] using own
  obtain ⟨b,e,k,s⟩ := parts
  rw [List.cons_append,lexed,ite_eq_right (by simp [b,f]),ite_eq_right (by simp [s]),ite_eq_right (by simp [k]),ite_eq_right (by simp [e]),ite_eq_right (by simp [q])]
  rw [← List.cons_append,span_at (p := (!stops ·)) (fun x m => by simp [all x m]) (fun x e => by simp [last x e])]
  simp only [h]; rfl

end DefinitionLexes
