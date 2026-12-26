import CacheAnswersObject

/-! File identity on the edges of a parser history. The time of a read is
its position in the recording order, counted from zero. The list itself
is newest first, as in CacheAnswers.History. -/
open Aeneas Aeneas.Std Result
namespace bald_input_parse.CacheAnswers.Chronological
open bald_input_cache_format (Key CachedTables)
open _root_.bald_input_parse.bald_input_cache_store (ParsedFileRecord)
open _root_.bald_input_parse.bald_input_name (NameHashKeys)

structure Read where
  time : Nat
  key : Key
  data : Slice Std.U8

abbrev Policy := Read → Read → Prop

/-- A filesystem contract is used only from an older read to a later
successful lookup. Only the requesting key must be non-racy. -/
def Sound (policy : Policy) : Prop :=
  ∀ {a b}, a.time < b.time → policy a b → b.key.racy = false →
    SameFile a.key b.key a.data b.data → a.data = b.data

def Immutable (snapshot : Str → Slice Std.U8) (a b : Read) : Prop :=
  a.data = snapshot a.key.path ∧ b.data = snapshot b.key.path

theorem immutable_sound (snapshot : Str → Slice Std.U8) : Sound (Immutable snapshot) := by
  intro a b _ reads _ same
  rw [reads.1,reads.2,same.path]

/-- An epoch has fixed contents for each path. A different epoch must
invalidate every older entry still used for this path, even across several
changes. Adjacent stamp changes alone would allow a stamp to be reused. -/
def Epochs (epoch : Nat → Str → Nat) (snapshot : Nat → Str → Slice Std.U8) (a b : Read) : Prop :=
  let i := epoch a.time a.key.path
  let j := epoch b.time b.key.path
  a.data = snapshot i a.key.path ∧ b.data = snapshot j b.key.path ∧ i ≤ j ∧
    (i < j → a.key.mtime_ns ≠ b.key.mtime_ns ∨ a.key.stamp ≠ b.key.stamp ∨
      a.data.val.length ≠ b.data.val.length ∨ b.key.racy = true)

theorem epochs_sound (epoch snapshot) : Sound (Epochs epoch snapshot) := by
  intro a b _ reads calm same
  obtain ⟨left,right,le,changed⟩ := reads
  rcases le.eq_or_lt with eq | lt
  · rw [left,right,eq,same.path]
  rcases changed lt with time | stamp | size | race
  · exact absurd same.mtime time
  · exact absurd same.stamp stamp
  · exact absurd same.size size
  · simp [calm] at race

/-- A source occurrence for the three returned tables. Its suffix fixes
the read position even if identical records occur more than once. -/
structure Source (past : List ParsedFileRecord) (key : Key) (d : Slice Std.U8) (c : CachedTables) where
  old : ParsedFileRecord
  newer : List ParsedFileRecord
  older : List ParsedFileRecord
  split : past = newer ++ old :: older
  rows : tablesOf old = c
  same : SameFile old.key key old.data d

variable {past : List ParsedFileRecord} {key : Key} {d : Slice Std.U8} {c : CachedTables}
  {policy : Policy}

def Source.previous (s : Source past key d c) : Read := ⟨s.older.length,s.old.key,s.old.data⟩

theorem Source.earlier (s : Source past key d c) : s.previous.time < past.length := by
  simp [Source.previous,s.split]
  omega

theorem Source.member (s : Source past key d c) : s.old ∈ past := by
  simp [s.split]

variable {σ : Type} [Foreign σ] [Calls σ] {keys : NameHashKeys}
  {opened : Key → Slice Std.U8 → Prop}

/-- The shipped lookup already supplies a source occurrence and rejects
racy requests. No filesystem condition is needed to get this far. -/
theorem source {options : ParseOptions (σ := σ)} {hs t lookup}
    (keyed : options.cache_key = some key) (request : Request past options hs t lookup)
    (there : lookup.tables = some c) :
    key.racy = false ∧ Nonempty (Source past key hs.data c) := by
  obtain ⟨k,eq,calm,old,mem,rows,same⟩ := hit request there
  cases Option.some.inj (eq.symm.trans keyed)
  obtain ⟨newer,older,split⟩ := List.append_of_mem mem
  exact ⟨calm,⟨old,newer,older,split,rows,same⟩⟩

/-- The caller can identify one source of these very tables with a
protected read. No condition on other index entries, paths or misses.
The lookup may leave the choice among duplicate sources ambiguous. -/
def Observed (policy : Policy) (past : List ParsedFileRecord) (key : Key)
    (d : Slice Std.U8) (served : Option CachedTables) : Prop :=
  ∀ c, served = some c → ∃ s : Source past key d c, policy s.previous ⟨past.length,key,d⟩

/-- A way to discharge Observed without supplying any indexing facts:
if the filesystem guarantee covers every possible source of this hit,
take the witness from the actual lookup. Observed itself only needs one. -/
theorem observed_of_request {options : ParseOptions (σ := σ)} {hs t lookup}
    (keyed : options.cache_key = some key) (request : Request past options hs t lookup)
    (files : ∀ c, lookup.tables = some c → ∀ s : Source past key hs.data c,
      policy s.previous ⟨past.length,key,hs.data⟩) :
    Observed policy past key hs.data lookup.tables := by
  intro c there
  obtain ⟨_,⟨s⟩⟩ := source keyed request there
  exact ⟨s,files c there s⟩

/-- Retain the actual lookup at each History.add, before the existential
witnesses are forgotten. In particular a miss cannot be used to justify a hit. -/
inductive Trace (σ : Type) [Foreign σ] [Calls σ] (opened : Key → Slice Std.U8 → Prop)
    (keys : NameHashKeys) (policy : Policy) : List ParsedFileRecord → Prop
  | empty : Trace σ opened keys policy []
  | add {past options hs t lookup r id}
      (before : Trace σ opened keys policy past)
      (read : opened r.key r.data)
      (key : options.cache_key = some r.key) (data : hs.data = r.data)
      (gave : Gave σ keys lookup.tables r)
      (request : Request (σ := σ) past options hs t lookup)
      (stored : bald_input_cache_store.record (σ := σ) options.cache r = ok id)
      (files : Observed policy past r.key r.data lookup.tables) : Trace σ opened keys policy (r :: past)

theorem Trace.history (log : Trace σ opened keys policy past) : History σ opened keys past := by
  induction log with
  | empty => exact .empty
  | add _ read key data gave request stored _ ih => exact .add ih read key data gave request stored

theorem provenance (sound : Sound policy) (log : Trace σ opened keys policy past) :
    ∀ r ∈ past, Entered σ keys r ∧ opened r.key r.data := by
  induction log with
  | empty => simp
  | @add past options hs t lookup r id _ read key data gave request _ files ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · refine ⟨?_,read⟩
      cases h : lookup.tables with
      | none =>
        rw [h] at gave
        exact .link gave (fun _ => r) (by simp) (by simp)
      | some c =>
        obtain ⟨s,safe⟩ := files c h
        have calm := (source key request h).1
        have bytes : s.old.data = r.data := sound s.earlier safe calm s.same
        rw [h] at gave
        refine .link gave (fun _ => s.old) (fun _ _ => (ih _ s.member).1) ?_
        intro y eq
        cases Option.some.inj eq
        exact ⟨s.rows,by rw [bytes]; exact fun _ fit => fit⟩
    · exact ih r earlier

theorem fit (ids : Ids σ) (sound : Sound policy) (log : Trace σ opened keys policy past)
    {options : ParseOptions (σ := σ)} {hs t lookup}
    (keyed : options.cache_key = some key) (request : Request past options hs t lookup)
    (there : lookup.tables = some c) (files : Observed policy past key hs.data lookup.tables) :
    Fit σ keys hs.data c := by
  obtain ⟨s,safe⟩ := files c there
  have calm := (source keyed request there).1
  have bytes : s.old.data = hs.data := sound s.earlier safe calm s.same
  have right := kept_fit ids (provenance sound log _ s.member).1
  rwa [bytes,s.rows] at right

#print axioms immutable_sound
#print axioms epochs_sound
#print axioms source
#print axioms observed_of_request
#print axioms Trace.history
#print axioms provenance
#print axioms fit
end bald_input_parse.CacheAnswers.Chronological
