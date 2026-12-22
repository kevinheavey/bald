import MachoLinkRuntimeFrames

/-! LC_FUNCTION_STARTS, which debuggers and crash reports use to find
functions without symbols. Each number is the distance from the start before it. -/
namespace MachoLink.Runtime
open CoreLink

namespace Starts

/-- Read up to the zero that ends the list. The result ends with its position. -/
def decode (b : ByteArray) (stop : Nat) : Nat → Nat → Nat → List Nat → Result (List Nat × Nat)
  | 0, _, _, _ => .error "unterminated function starts"
  | fuel+1, p, from_, out =>
    -- The end of the data also ends the list.
    if stop ≤ p then .ok (out.reverse,p) else
    match (getUnsigned 64).within stop b p with
    | .error _ => .error "truncated function starts"
    | .ok (0,q) => .ok (out.reverse,q)
    | .ok (n+1,q) => decode b stop fuel q (from_+n+1) ((from_+n+1) :: out)

def read (b : ByteArray) (h : Header) : Result (List Nat) :=
  match h.starts with
  | none => .ok []
  | some blob => do
    let stop := blob.offset+blob.size
    let (out,p) ← decode b stop (blob.size+1) blob.offset h.base []
    require ((List.range (stop-p)).all fun i => b.get! (p+i) == 0) "data after the function starts"
    return out

def increasing : List Nat → Bool
  | a :: b :: rest => a < b && increasing (b :: rest)
  | _ => true

theorem increasing_pairwise : ∀ xs, increasing xs = true → xs.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
    have tail := increasing_pairwise (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun c mem => ?_,tail⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact h.1
    · exact Nat.lt_trans h.1 ((List.pairwise_cons.mp tail).1 c mem)

structure Valid (b : ByteArray) (h : Header) (starts : List Nat) : Prop where
  read : read b h = .ok starts
  order : starts.Pairwise (· < ·)
  /-- Each is an instruction. -/
  code : ∀ a ∈ starts, h.code a = true ∧ (h.arch = .x64 ∨ a%4 = 0)

def check (b : ByteArray) (h : Header) : Result {starts : List Nat // Valid b h starts} :=
  match read : read b h with
  | .error e => .error e
  | .ok starts => do
    let ⟨order⟩ ← need (increasing starts = true) "function starts are out of order"
    let ⟨code⟩ ← needAll starts (fun a => h.code a = true ∧ (h.arch = .x64 ∨ a%4 = 0))
      fun a => s!"the function start at {a} is not an instruction"
    return ⟨starts,read,increasing_pairwise _ order,code⟩

end Starts
end MachoLink.Runtime
