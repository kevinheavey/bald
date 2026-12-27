import DriverBindNumberingCalls
import Batteries.Tactic.OpenPrivate

/-! Keep the very same write trace when using the unrestricted identity
method required by DriverBindOrigins.Numbering. On a successful scan
the extra guard could never have failed. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
open DriverBindNumbering bald_resolve_names
open bald_resolve_shards (ShardSymbols)
open private DriverBindNumbering.preserve from DriverBindNumberingCalls
namespace DriverNumberedOrigins

def full (seed : ShardSymbols) : number.Symbols Walk :=
  {callbacks seed with identity := fun w => methods.identity (view seed w)}

variable {N : Type} {num : number.Numbers N} {seed : ShardSymbols}
  {w w' : Walk} {t t' : N} {k n n' : Std.U32}

private theorem step {a}
    (h : number.number_name (callbacks seed) num w t a k n = ok (w',t',n')) :
    number.number_name (full seed) num w t a k n = ok (w',t',n') := by
  unfold number.number_name at *
  obtain ⟨o,read,rest⟩ := bound h
  simp only [callbacks] at read
  split at read
  · simp only [full,methods,read,bind_ok]
    exact rest
  · simp at read

private theorem inner {it}
    (h : number.number_names_loop0_loop0 (callbacks seed) num it w t k n = ok (w',t',n')) :
    number.number_names_loop0_loop0 (full seed) num it w t k n = ok (w',t',n') := by
  unfold number.number_names_loop0_loop0 at *
  refine DriverBindNumbering.preserve id id ?_ h
  rintro ⟨i,u,v,m⟩ r run
  simp only [id,number.number_names_loop0_loop0.body] at run ⊢
  obtain ⟨⟨o,j⟩,next,run⟩ := bound run
  simp only [next,bind_ok,uncurry]
  cases o with
  | none => cases ok_injective run; rfl
  | some a =>
    obtain ⟨⟨_,_,_⟩,call,last⟩ := bound run
    cases ok_injective last
    simp only [step call,bind_ok,uncurry]

theorem unguard {files}
    (h : number.number_names (callbacks seed) num w t files k = ok (n',w',t')) :
    number.number_names (full seed) num w t files k = ok (n',w',t') := by
  unfold number.number_names number.number_names_loop0 at *
  refine DriverBindNumbering.preserve id id ?_ h
  rintro ⟨i,u,v,m⟩ r run
  simp only [id,number.number_names_loop0.body] at run ⊢
  obtain ⟨⟨o,j⟩,next,run⟩ := bound run
  simp only [next,bind_ok,uncurry]
  cases o with
  | none => cases ok_injective run; rfl
  | some f =>
    obtain ⟨⟨⟨_,_⟩,_⟩,visit,run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨_,_,_⟩,call,last⟩ := bound run
    cases ok_injective last
    have same : (full seed).enter u f = _ := visit
    simp only [same,inner call,bind_ok,uncurry]

#print axioms unguard
end DriverNumberedOrigins
