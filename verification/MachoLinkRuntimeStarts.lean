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

/-- An instruction, or the end of a section, where a name without contents
makes a function of no length. -/
def place (h : Header) (a : Nat) : Bool :=
  h.sections.any fun s => isCode s && s.address ≤ a && a ≤ s.address+s.size

structure Valid (b : ByteArray) (h : Header) (starts : List Nat) : Prop where
  read : read b h = .ok starts
  order : starts.Pairwise (· < ·)
  code : ∀ a ∈ starts, place h a = true ∧ (h.arch = .x64 ∨ a%4 = 0)

def check (b : ByteArray) (h : Header) : Result {starts : List Nat // Valid b h starts} :=
  match read : read b h with
  | .error e => .error e
  | .ok starts => do
    let ⟨order⟩ ← need (increasing starts = true) "function starts are out of order"
    let ⟨code⟩ ← needAll starts (fun a => place h a = true ∧ (h.arch = .x64 ∨ a%4 = 0))
      fun a => s!"the function start at {a} is not an instruction"
    return ⟨starts,read,increasing_pairwise _ order,code⟩

end Starts
end MachoLink.Runtime
