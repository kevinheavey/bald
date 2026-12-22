import LinkPatchSettlement
import LinkPatchQueue

/-! Check the native effects between validation and the final command
result. The forecast and predecessor have already been fixed. The
observations may neither choose the program nor supply its result. -/
namespace LinkPatch.Receipt
open Completion Settlement LinkObjects Relr.Elf

inductive Trial where
  | accepted | removed | denied | busy
  deriving BEq, DecidableEq, Repr

def Trial.stop (t : Trial) : Stop := if t == .accepted then .success else .dependency

def Trial.loc (t : Trial) : Location := if t == .denied then .direct else .working

def Trial.endState {α : Type} (t : Trial) (old new : α) :=
  if t == .busy then retained old new
  else settle t.loc new t.stop (if t == .denied then .removeError else .quiet)

def Trial.run (t : Trial) := calls (t != .busy) t.stop

def Trial.reuse (t : Trial) := t.run.reuse

theorem states (old new : α) :
    Trial.accepted.endState old new = ⟨⟨some new,none⟩,false⟩ ∧
    Trial.removed.endState old new = ⟨⟨none,none⟩,false⟩ ∧
    Trial.denied.endState old new = ⟨⟨some new,none⟩,true⟩ ∧
    Trial.busy.endState old new = ⟨⟨some old,none⟩,false⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

def status (b : Bool) := if b then "ok" else "err"

structure Details where
  copies : Nat
  operations : Nat
  uniform : Bool
  parallel : Bool
  intervals : List (Nat × Nat)

def windows (threads : Nat) (xs : List Copy) : Details :=
  ⟨xs.length,xs.length,true,Partition.eligible true threads true xs,dirty xs⟩

def eventsFor (t : Trial) (id : String) (d : Details) : List String :=
  let c := t.run
  let fast := c.reuse
  let loc := if t.loc == .working then "working" else "direct"
  let backend := if fast then
      [s!"MUTATION {loc}",s!"WINDOWS {d.parallel} {d.uniform} {d.operations}",
       "MUTATION mapped","MUTATION stamped",s!"MUTATION installed {id}",
       "OBS mode ok","OBS fast ok","OBS link ok","OBS cached"]
    else ["MUTATION refused","OBS mode none","OBS fast none",
          "OBS prepare ok","OBS finish ok","OBS link ok"]
  let report := ["OBS reports ok",s!"OBS dependency {status (c.complete.contains .dependencyOk)}"]
  let finish := if c.runtime.contains .accepted then
      ["OBS publish ok","OBS complete ok","OBS commit ok"]
    else
      let error := (t.endState () ()).failed
      ["OBS complete err",s!"OBS rollback {status (!error)}",
       if fast then "OBS abandon fast" else "OBS abandon cold"]
  ["OBS plan patch",s!"PATCH {d.copies}"] ++ backend ++ report ++ finish

def events (t : Trial) (id : String) (threads : Nat) (xs : List Copy) :=
  eventsFor t id (windows threads xs)

structure Record where
  rows : List String
  mapped : Option ByteArray
  ranges : Option (List (Nat × Nat))
  published : Option ByteArray
  opened : Option ByteArray
  visible : Option (String × ByteArray)
  finalCache : ByteArray

def read (b : ByteArray) : LinkPartial.Bytes :=
  fun i => if h : i < b.size then b.get i h else 0

def Trial.disown (t : Trial) := t.reuse && !t.stop.ok

def cache (t : Trial) (start : ByteArray) :=
  if t.disown then LinkPartial.withdraw (read start) 8 8 else read start

def checkCache (t : Trial) (start final : ByteArray) : Bool :=
  200 ≤ start.size && number start 32 8 != 0 && number start 112 8 != 0 &&
    start.size == final.size &&
    (List.range start.size).all fun i => read final i == cache t start i

theorem cache_exact {t start final} (ok : checkCache t start final) :
    200 ≤ start.size ∧ start.size = final.size ∧ read final = cache t start := by
  simp only [checkCache,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at ok
  obtain ⟨⟨⟨⟨lo, _⟩,_⟩,size⟩,all⟩ := ok
  refine ⟨lo,size,?_⟩
  funext i
  by_cases lt : i < start.size
  · exact all i lt
  have out : ¬i < final.size := by omega
  have high := (withdrawn (read start)).2.2 i (by omega) (by omega)
  unfold cache
  split
  · rw [high]; simp [read,lt,out]
  · simp [read,lt,out]

def checkFor (t : Trial) (id : String) (old new prior : ByteArray)
    (d : Details) (r : Record) : Except String Unit := do
  need (r.rows == eventsFor t id d) "wrong patch completion path"
  need (r.mapped == guardValue t.reuse new) "wrong mapped bytes"
  need (r.ranges == guardValue t.reuse d.intervals) "wrong dirty intervals"
  need (r.published == guardValue t.reuse new) "wrong early publication"
  need (r.visible == (t.endState (id,old) (id,new)).visible) "wrong surviving executable"
  need (r.opened.isSome == t.reuse) "missing or unexpected cache publication"
  need (checkCache t (r.opened.getD prior) r.finalCache) "wrong cache settlement"
where
  guardValue {α : Type} (b : Bool) (x : α) := if b then some x else none

structure Agrees (t : Trial) (id : String) (old new prior : ByteArray)
    (d : Details) (r : Record) : Prop where
  path : r.rows = eventsFor t id d
  mapped : r.mapped = if t.reuse then some new else none
  recorded : r.ranges = if t.reuse then some d.intervals else none
  published : r.published = if t.reuse then some new else none
  visible : r.visible = (t.endState (id,old) (id,new)).visible
  opened : r.opened.isSome = t.reuse
  size : (r.opened.getD prior).size = r.finalCache.size
  keys : read r.finalCache = cache t (r.opened.getD prior)

theorem agreed {t id old new prior details r}
    (ok : checkFor t id old new prior details r = .ok ()) :
    Agrees t id old new prior details r := by
  obtain ⟨_,a,ok⟩ := bind_read ok
  obtain ⟨_,b,ok⟩ := bind_read ok
  obtain ⟨_,c,ok⟩ := bind_read ok
  obtain ⟨_,d,ok⟩ := bind_read ok
  obtain ⟨_,e,ok⟩ := bind_read ok
  obtain ⟨_,f,ok⟩ := bind_read ok
  obtain ⟨_,size,keys⟩ := cache_exact (checked ok)
  exact ⟨eq_of_beq (checked a),eq_of_beq (checked b),eq_of_beq (checked c),
    eq_of_beq (checked d),eq_of_beq (checked e),eq_of_beq (checked f),size,keys⟩

def check (t : Trial) (id : String) (threads : Nat) (old new prior : ByteArray)
    (xs : List Copy) (r : Record) :=
  checkFor t id old new prior (windows threads xs) r

abbrev Exact (t : Trial) (id : String) (threads : Nat) (old new prior : ByteArray)
    (xs : List Copy) (r : Record) :=
  Agrees t id old new prior (windows threads xs) r

theorem exact {t id threads old new prior xs r}
    (ok : check t id threads old new prior xs r = .ok ()) :
    Exact t id threads old new prior xs r := agreed ok

def replay (t : Trial) (id : String) (threads : Nat) (old new prior forecast data : ByteArray)
    (r : Record) : Except String Unit := do
  let xs ← readPlan data old.size
  check t id threads old new prior xs r
  Queue.compare old.size forecast data
  let result ← Parallel.run old data
  need (new == result) "wrong patch forecast"

variable {old prior new forecast data : ByteArray} {before now : List ByteArray}
    {p : Predict.Prediction} {hashed : Bool} {t : Trial} {id : String} {threads : Nat} {r : Record}

theorem replayed (made : Predict.predict old before now hashed = .ok p)
    (pure : Launch.onlyWindows (bytes old) p.edits)
    (issued : Queue.verify old.size (Launch.windows (bytes old) p.edits) forecast = .ok ())
    (ok : replay t id threads old new prior forecast data r = .ok ()) :
    let ops := Launch.windows (bytes old) p.edits
    new = p.out ∧ Queue.verify old.size ops data = .ok () ∧
    ∃ xs, readPlan data old.size = .ok xs ∧ xs.Perm ops ∧
      Exact t id threads old p.out prior xs r := by
  obtain ⟨xs,read,ok⟩ := bind_read ok
  obtain ⟨_,check,ok⟩ := bind_read ok
  obtain ⟨_,same,ok⟩ := bind_read ok
  obtain ⟨_,run,ok⟩ := bind_read ok
  have valid := Queue.transfer issued same
  have eq := (eq_of_beq (checked ok)).trans (Except.ok.inj (run.symm.trans
    (Queue.applied made pure valid).1))
  subst new
  obtain ⟨_,read',perm⟩ := Queue.checked valid
  cases Except.ok.inj (read'.symm.trans read)
  exact ⟨rfl,valid,_,read,perm,exact check⟩

end LinkPatch.Receipt
