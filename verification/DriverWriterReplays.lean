import DriverFreshZeros
import DriverJobJoin
import DriverWriters

/-! One fresh prefix and one barrier log. The plan comes from the events
that modified that prefix. Only the comparison with stage order needs
separation. No assumption about how the runtime chose the log. -/
namespace DriverWriterReplays
open LinkRoutes DriverFreshZeros DriverJobJoin

def dispatch (es : List Event) : DriverThreads.Plan := (indices es).map (·, 1)

/-- Local evidence for the exact queue passed to identify. -/
structure Execution (n : Nat) (ws : List Stores) (es : List Event) (initial : ByteArray) : Prop where
  fresh : initial = zeros n
  trace : DriverThreads.trace (dispatch es) ws = stores es
  mixed : Mixed ws (stores es)
  bytes : visible initial es = write (zeros n) (stores es)
  scheduled : DriverThreads.chunks (dispatch es) n ws = visible initial es

variable {capacity n : Nat} {touches : List Nat} {initial : ByteArray}
  {ws : List Stores} {es : List Event}

theorem execute (map : mapped capacity n touches = some initial)
    (join : joined (jobs ws) es = true) : Execution n ws es initial := by
  have ok : n ≤ capacity ∧ ∀ i ∈ touches, i < capacity := by
    simpa [mapped] using congrArg Option.isSome map
  have fresh := Option.some.inj (map.symm.trans (mapped_eq ok.1 ok.2))
  have bytes := (visible_eq initial es).trans (congrArg (fun b => write b (stores es)) fresh)
  refine ⟨fresh,replay_indices join,DriverJobJoin.mixed join,bytes,?_⟩
  rw [DriverThreads.chunks,DriverThreads.run_eq,dispatch,replay_indices join,bytes]

variable {one : Content} {two three four five : Stores} {plan : DriverWriters.Plan}

/-- The checked layout separates six stage results. The actual queue
has five jobs, with notes following inputs in job zero. Before refers
to prefixes of the serial stages, not arbitrary event prefixes. -/
theorem stages (map : mapped capacity plan.size touches = some initial)
    (join : joined (jobs [one.inputs ++ one.notes,two,three,four,five]) es = true)
    (facts : plan.Facts (DriverWriters.groups one two three four five)) :
    Replay plan.size [one.inputs,two,three,one.notes,four,five] initial (visible initial es) := by
  have free : Apart [one.inputs,two,three,one.notes,four,five] := facts.apart
  have fits : Bounded plan.size (DriverWriters.order.map (DriverWriters.groups one two three four five)) := by
    intro w m
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
    exact facts.fits g
  have same : visible initial es = [one.inputs,two,three,one.notes,four,five].foldl write initial := by
    rw [visible_eq,threads (execute map join).mixed (together free)]
    simp only [List.foldl_cons,List.foldl_nil,write_append]
    simp only [Apart,List.pairwise_cons] at free
    rw [write_comm (xs := two) (ys := one.notes) (free.2.1 _ (by simp)),
      write_comm (xs := three) (ys := one.notes) (free.2.2.1 _ (by simp))]
  rw [same]
  exact DriverFreshZeros.replay map fits free

/-- Run the same calls as the write field of driven. Both uses of
contents come from the single result that supplied job zero. -/
theorem written {T : Types} {c : Calls T} {p : Program T} {o : T.Sections} {a : T.Addresses}
    (extent : Stage.extent c p o a = some plan.size)
    (map : mapped capacity plan.size touches = some initial)
    (content : c.contents p.settings p.files p.binding o a = some one)
    (dynamic : c.dynamic p.settings p.files p.binding o a = some two)
    (frames : c.unwind p.settings p.files p.binding o a = some three)
    (tail : c.tables p.settings p.files p.binding o a = some four)
    (front : c.headers p.settings p.files p.binding o a = some five)
    (join : joined (jobs [one.inputs ++ one.notes,two,three,four,five]) es = true)
    (facts : plan.Facts (DriverWriters.groups one two three four five)) :
    (Stage.extent c p o a >>= fun size =>
      Stage.apply c p o a (zeros size) >>= Stage.rewrite c p o a >>= Stage.headers c p o a) =
      some (visible initial es) := by
  have result := stages map join facts
  rw [result.written,result.fresh]
  simp [extent,Stage.apply,Stage.rewrite,Stage.headers,content,dynamic,frames,tail,front]

/-- Even failure of identify is preserved. The fixed plan witnesses
Threads globally, but the log is certified only for this invocation. -/
theorem identify {T : Types} (c : Calls T) (files : T.Files) (args : T.Args)
    {s : State T} {x : T.Settings} {xs : T.Inputs}
    (command : s.command = some (x,xs)) (size : s.size = some n)
    (content : s.contents = some one) (dynamic : s.dynamic = some two)
    (frames : s.unwind = some three) (tail : s.tables = some four) (front : s.headers = some five)
    (map : mapped capacity n touches = some initial)
    (join : joined (jobs [one.inputs ++ one.notes,two,three,four,five]) es = true) :
    Threads (DriverThreads.chunks (dispatch es)) ∧
    act c (DriverThreads.chunks (dispatch es)) files args s .identify =
      some ((c.identify x (visible initial es)).map fun b => { s with out := some b }) := by
  refine ⟨DriverThreads.chunk_threads _,?_⟩
  simp [act,command,size,content,dynamic,frames,tail,front,(execute map join).scheduled]
  cases c.identify x (visible initial es) <;> rfl

#print axioms execute
#print axioms stages
#print axioms written
#print axioms identify
end DriverWriterReplays
