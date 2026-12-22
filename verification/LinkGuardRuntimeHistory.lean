import LinkGuardRuntimeAgreement

namespace LinkGuardRuntime
open LinkObjects LinkHistoryNative
open LinkHistoryReference (fresh)
open Relr.Elf Relr.Store

/-- The visible file and both pieces of native metadata come from the
same success. A sparse recovery clears the native metadata even when
its patch contains no stores. -/
theorem last (s : State) (es : List Edit) :
    (run s es).2 = (run s es).1.foldl advance s := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih => exact ih _

theorem rollback (s : State) (es : List Edit)
    (failed : ∀ e ∈ es, ∃ msg, fresh e.input.invocation = .error msg) :
    (run s es).2 = s := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨msg,err⟩ := failed e (by simp)
    rw [run,(refusal (s := s)).mpr err]
    exact ih fun x m => failed x (List.mem_cons_of_mem _ m)

/-- This statement does not require a successful replay of the prefix,
a valid starting cache, or even a proposal from the driver. -/
theorem at_edit (s : State) (xs : List Edit) (e : Edit) (ys : List Edit) :
    let before := (run s xs).2
    let a := repair before e
    (run s (xs ++ e :: ys)).1[xs.length]? = some a ∧
    Step before e a (fresh e.input.invocation) ∧
    (run s (xs ++ e :: ys)).2 = (run (advance before a) ys).2 := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,correct s e,rfl⟩
  | cons x xs ih =>
    simp only [List.cons_append,run,List.length_cons,List.getElem?_cons_succ]
    exact ih _

variable {s : State} {e : Edit} {b : ByteArray}

theorem retry {why : String} (prev : prior s = some b)
    (same : fresh e.input.invocation = .ok b) (miss : candidate s e = .error why) :
    ∃ p, repair s e = .ok ⟨⟨b,none⟩,.sparse why p⟩ ∧ p.writes = [] := by
  obtain ⟨_,u,ok,eq,empty⟩ := LinkHistoryReference.retry (s := base s)
    (e := e.input) (failed := []) prev (by simp) same
  change LinkHistoryReference.repair (base s) e.input = .ok u at ok
  refine ⟨u.patch,?_,empty⟩
  rw [repair,miss]
  simp only [ok,Except.map,recovered,eq]

/-- In particular the physical field evidence covers the retained
entry jump when the checked proposal uses a forwarding stub. -/
theorem fast {data k} (hit : repair s e = .ok ⟨⟨b,data⟩,.native k⟩) (warm : k.warm) :
    ∃ q, e.proposal = some q ∧ data = some (q.cache,q.side) ∧
      ∃ c : Certificate s e q k b, ∃ old ws fields,
        prior s = some old ∧ c.Fields fields ∧
        ((k = .nullHit ∧ ws = [] ∧ b = old) ∨
         (∃ raw, q.plan = .patch old raw ∧ LinkPatch.program raw old.size = .ok ws) ∨
         (∃ raw, q.plan = .replace (LinkDelta.resize old b.size) raw ∧
           LinkStores.decode raw b.size = .ok ws)) ∧
        bytes b = queue (bytes (LinkDelta.resize old b.size)) ws ∧
        ∀ f ∈ fields, Supplies (bytes (LinkDelta.resize old b.size)) ws f := by
  obtain ⟨q,supplied,installed,⟨c⟩⟩ := native hit
  obtain ⟨old,ws,fs,prev,sites,which,written,source⟩ := c.stores warm
  exact ⟨q,supplied,installed,c,old,ws,fs,prev,sites,which,written,source⟩

end LinkGuardRuntime
