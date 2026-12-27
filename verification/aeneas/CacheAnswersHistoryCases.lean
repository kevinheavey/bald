import CacheAnswersHistoryObject
import CacheAnswersCases

/-! Replay the identity side of the parser history with the 744-byte object
and the translated lookup from CacheAnswersCases. The test rows distinguish
hits from misses. They make no claim about the parser's foreign functions. -/
open Aeneas Aeneas.Std
namespace bald_input_parse.CacheAnswers.Chronological.Cases
open _root_.bald_input_parse.bald_input_cache_store (ParsedFileRecord)
open CacheAnswersCases (record item result)
set_option maxRecDepth 16384

private def changed : Slice Std.U8 :=
  .from (record.data.val.set 65 1#u8) (by rw [List.length_set]; exact record.data.property)

private def racy : ParsedFileRecord :=
  { record with key := { record.key with racy := true }, data := changed }

private def updated : ParsedFileRecord :=
  { record with key := { record.key with stamp := 4#u32 }, data := changed }

private def epoch (time : Nat) (_ : Str) := if time < 3 then 0 else 1
private def snapshot (n : Nat) (_ : Str) := if n = 0 then record.data else changed
private def policy := Epochs epoch snapshot

private theorem different : record.data ≠ changed := by
  intro eq
  have zero : record.data.val[65]? = some (0#u8) := by
    unfold record
    rw [Slice.from_val]
    decide +kernel
  have size : 65 < record.data.val.length := by
    unfold record
    rw [Slice.from_val,CacheAnswersCases.size]
    decide
  have conflict := congrArg (fun d => d.val[65]?) eq
  dsimp only [changed] at conflict
  rw [zero,Slice.from_val,List.getElem?_set_self size] at conflict
  exact absurd (Option.some.inj conflict) (by decide)

private theorem reuse (r : ParsedFileRecord) (past : List ParsedFileRecord)
    (stable : policy ⟨past.length,r.key,r.data⟩ ⟨past.length+1,r.key,r.data⟩) :
    Observed policy (r :: past) r.key r.data (some (tablesOf r)) := by
  intro c eq
  cases Option.some.inj eq
  exact ⟨⟨r,[],past,rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩,stable⟩

/-- An immutable read may use the older of two identical entries. The
intervening occurrence need not be the one supplied by the index. -/
theorem earlier_snapshot :
    Observed (Immutable (fun _ => record.data)) [record,record] record.key record.data
      (some (tablesOf record)) := by
  intro c eq
  cases Option.some.inj eq
  exact ⟨⟨record,[record],[],rfl,rfl,⟨rfl,rfl,rfl,rfl⟩⟩,rfl,rfl⟩

/-- Cold load, two hits, a racy rewrite and a new stamp. The new
publication is usable again at time five. Neither miss needs a source. -/
theorem repeated :
    Observed policy [] record.key record.data none ∧
    Observed policy [record] record.key record.data (some (tablesOf record)) ∧
    Observed policy [record,record] record.key record.data (some (tablesOf record)) ∧
    Observed policy [record,record,record] racy.key racy.data none ∧
    Observed policy [racy,record,record,record] updated.key updated.data none ∧
    Observed policy [updated,racy,record,record,record] updated.key updated.data (some (tablesOf updated)) := by
  refine ⟨by simp [Observed],reuse _ _ ?_,reuse _ _ ?_,by simp [Observed],by simp [Observed],reuse _ _ ?_⟩
  all_goals exact ⟨rfl,rfl,le_refl _,fun h => (Nat.lt_irrefl _ h).elim⟩

/-- Either invalidation works across the change. In the racy case the
global OneFile test would compare the later read to the earlier non-racy
one in reverse, even though neither lookup reuses the other's rows. -/
theorem invalidated :
    policy ⟨2,record.key,record.data⟩ ⟨3,racy.key,racy.data⟩ ∧
    policy ⟨2,record.key,record.data⟩ ⟨4,updated.key,updated.data⟩ ∧
    ¬ OneFile (fun k d => (k = record.key ∧ d = record.data) ∨ (k = racy.key ∧ d = racy.data)) := by
  refine ⟨⟨rfl,rfl,by decide,fun _ => .inr (.inr (.inr rfl))⟩,
    ⟨rfl,rfl,by decide,fun _ => .inr (.inl (by decide))⟩,?_⟩
  intro global
  have oldSize : changed.val.length = record.data.val.length := by simp [changed]
  exact different (global (k := racy.key) (k' := record.key) (d := changed) (d' := record.data)
    (.inr ⟨rfl,rfl⟩) (.inl ⟨rfl,rfl⟩) rfl ⟨rfl,rfl,rfl,oldSize⟩).symm

/-- Same path, size, times and stamp with a silent rewrite. The store can
hit, but none of the three earlier occurrences can certify that answer. -/
theorem silent :
    SameFile record.key record.key record.data changed ∧
    ¬ Observed policy [record,record,record] record.key changed (some (tablesOf record)) := by
  refine ⟨⟨rfl,rfl,rfl,by simp [changed]⟩,?_⟩
  intro files
  obtain ⟨s,safe⟩ := files _ rfl
  have bytes : s.old.data = changed := epochs_sound epoch snapshot s.earlier safe rfl s.same
  have old : s.old = record := by simpa using s.member
  rw [old] at bytes
  exact different bytes

attribute [local instance] CacheAnswersCases.instForeignBool_cacheAnswersCases

-- Keep the test probe and symbol offsets fixed, including on the silent
-- rewrite. No property of the probe distinguishes the two reads here.
private def answer (r old : ParsedFileRecord) :=
  result (CacheAnswersCases.view.key r) (UScalar.cast .U64 r.data.len) 3#u32 7#u64
    { item with
      stamp := old.key.stamp
      mtime_ns := old.key.mtime_ns
      size := UScalar.cast .U64 old.data.len
      tables := CacheAnswersCases.view.tables old }

private def hitRows := some (some [(1,17,19),(1,23,29)])
#guard [answer record record, answer record record, answer racy record, answer updated racy,
    answer updated updated] == [hitRows,hitRows,some none,some none,hitRows]
#guard answer { record with data := changed } record == hitRows

#print axioms earlier_snapshot
#print axioms repeated
#print axioms invalidated
#print axioms silent
end bald_input_parse.CacheAnswers.Chronological.Cases
