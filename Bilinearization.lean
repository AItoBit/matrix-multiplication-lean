module
public import Lean

/-!
# Mixed coefficients of division-free straight-line programs

This file proves the shared-generator counting invariant in the bilinearization
argument of Lemma 2.4 of OpenAI's matrix multiplication preprint.
-/

@[expose] public section

namespace Bilinearization

abbrev Coeff (F X Y : Type) := X → Y → F
abbrev Factor (F X Y : Type) := (X → F) × (Y → F)

def outer [Mul F] (p : Factor F X Y) : Coeff F X Y :=
  fun x y => p.1 x * p.2 y

inductive Span [Zero F] [Add F] [Sub F] [Mul F]
    (s : List (Factor F X Y)) : Coeff F X Y → Prop where
  | zero : Span s (fun _ _ => 0)
  | outer {p} : p ∈ s → Span s (Bilinearization.outer p)
  | add {a b} : Span s a → Span s b → Span s (fun x y => a x y + b x y)
  | sub {a b} : Span s a → Span s b → Span s (fun x y => a x y - b x y)
  | scale {a} (c : F) : Span s a → Span s (fun x y => c * a x y)

variable [Zero F] [One F] [Add F] [Sub F] [Mul F]

omit [One F] in
theorem Span.mono {s t : List (Factor F X Y)}
    (h : ∀ {p}, p ∈ s → p ∈ t) {a} (ha : Span s a) : Span t a := by
  induction ha with
  | zero => exact .zero
  | outer hp => exact .outer (h hp)
  | add _ _ ha hb => exact .add ha hb
  | sub _ _ ha hb => exact .sub ha hb
  | scale c _ ha => exact .scale c ha

structure Jet (F X Y : Type) where
  constant : F
  xCoeff : X → F
  yCoeff : Y → F
  mixed : Coeff F X Y

namespace Jet

def scalar (c : F) : Jet F X Y := ⟨c, fun _ => 0, fun _ => 0, fun _ _ => 0⟩

def xVar [DecidableEq X] (i : X) : Jet F X Y :=
  ⟨0, fun j => if i = j then 1 else 0, fun _ => 0, fun _ _ => 0⟩

def yVar [DecidableEq Y] (i : Y) : Jet F X Y :=
  ⟨0, fun _ => 0, fun j => if i = j then 1 else 0, fun _ _ => 0⟩

def add (a b : Jet F X Y) : Jet F X Y :=
  ⟨a.constant + b.constant, fun x => a.xCoeff x + b.xCoeff x,
    fun y => a.yCoeff y + b.yCoeff y, fun x y => a.mixed x y + b.mixed x y⟩

def sub (a b : Jet F X Y) : Jet F X Y :=
  ⟨a.constant - b.constant, fun x => a.xCoeff x - b.xCoeff x,
    fun y => a.yCoeff y - b.yCoeff y, fun x y => a.mixed x y - b.mixed x y⟩

def scale (c : F) (a : Jet F X Y) : Jet F X Y :=
  ⟨c * a.constant, fun x => c * a.xCoeff x, fun y => c * a.yCoeff y,
    fun x y => c * a.mixed x y⟩

/-- Multiplication in the bidegrees retained by truncation. Over a commutative
ring, the second linear contribution to the mixed part is reordered. -/
def mul (a b : Jet F X Y) : Jet F X Y :=
  ⟨a.constant * b.constant,
    fun x => a.constant * b.xCoeff x + b.constant * a.xCoeff x,
    fun y => a.constant * b.yCoeff y + b.constant * a.yCoeff y,
    fun x y => ((a.constant * b.mixed x y + b.constant * a.mixed x y) +
      a.xCoeff x * b.yCoeff y) + b.xCoeff x * a.yCoeff y⟩

omit [One F] in
theorem mul_mixed_mem {s : List (Factor F X Y)} {a b : Jet F X Y}
    (ha : Span s a.mixed) (hb : Span s b.mixed) :
    Span ((a.xCoeff, b.yCoeff) :: (b.xCoeff, a.yCoeff) :: s) (a.mul b).mixed := by
  have extend : ∀ {p}, p ∈ s →
      p ∈ (a.xCoeff, b.yCoeff) :: (b.xCoeff, a.yCoeff) :: s :=
    fun hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
  exact .add (.add (.add (.scale a.constant (hb.mono extend))
    (.scale b.constant (ha.mono extend))) (.outer List.mem_cons_self))
    (.outer (List.mem_cons_of_mem _ List.mem_cons_self))

end Jet

/-- Index of a register in an environment extended one slot at a time. -/
def Register : Nat → Type
  | 0 => Empty
  | n + 1 => Option (Register n)

/-- Each register index refers to a previously computed value. Scalar
multiplication is an explicit instruction with a field literal. -/
inductive Gate (F X Y : Type) (n : Nat) where
  | const (c : F)
  | x (i : X)
  | y (i : Y)
  | add (a b : Register n)
  | sub (a b : Register n)
  | scale (c : F) (a : Register n)
  | mul (a b : Register n)

namespace Gate

def cost : Gate F X Y n → Nat
  | .const _ => 0
  | .x _ => 0
  | .y _ => 0
  | .add .. => 0
  | .sub .. => 0
  | .scale .. => 0
  | .mul .. => 1

variable [DecidableEq X] [DecidableEq Y]

def eval (env : Register n → Jet F X Y) : Gate F X Y n → Jet F X Y
  | .const c => .scalar c
  | .x i => .xVar i
  | .y i => .yVar i
  | .add a b => (env a).add (env b)
  | .sub a b => (env a).sub (env b)
  | .scale c a => (env a).scale c
  | .mul a b => (env a).mul (env b)

theorem extend_span (g : Gate F X Y n) {env : Register n → Jet F X Y}
    {s : List (Factor F X Y)} (hs : ∀ i, Span s (env i).mixed) :
    ∃ t : List (Factor F X Y), t.length ≤ 2 * g.cost + s.length ∧
      (∀ i, Span t (env i).mixed) ∧ Span t (g.eval env).mixed := by
  cases g with
  | const _ => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs, .zero⟩
  | x _ => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs, .zero⟩
  | y _ => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs, .zero⟩
  | add a b => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs, .add (hs a) (hs b)⟩
  | sub a b => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs, .sub (hs a) (hs b)⟩
  | scale c a => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs, .scale c (hs a)⟩
  | mul a b =>
    refine ⟨( (env a).xCoeff, (env b).yCoeff) ::
      ((env b).xCoeff, (env a).yCoeff) :: s, ?_, ?_, Jet.mul_mixed_mem (hs a) (hs b)⟩
    · change s.length + 2 ≤ 2 + s.length
      exact Nat.le_of_eq (Nat.add_comm _ _)
    · intro i
      exact (hs i).mono fun hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)

end Gate

inductive Program (F X Y : Type) : Nat → Nat → Type where
  | done : Program F X Y n n
  | step : Gate F X Y n → Program F X Y (n + 1) m → Program F X Y n m

namespace Program

def cost : Program F X Y n m → Nat
  | .done => 0
  | .step gate rest => gate.cost + rest.cost

variable [DecidableEq X] [DecidableEq Y]

def push (new : Jet F X Y) (env : Register n → Jet F X Y) :
    Register (n + 1) → Jet F X Y := fun
  | none => new
  | some i => env i

def eval : Program F X Y n m → (Register n → Jet F X Y) → Register m → Jet F X Y
  | .done, env => env
  | .step gate rest, env => rest.eval (push (gate.eval env) env)

theorem span_from (program : Program F X Y n m)
    (env : Register n → Jet F X Y) (s : List (Factor F X Y))
    (hs : ∀ i, Span s (env i).mixed) :
    ∃ t : List (Factor F X Y), t.length ≤ 2 * program.cost + s.length ∧
      ∀ i, Span t (program.eval env i).mixed := by
  induction program generalizing s with
  | done => exact ⟨s, by rw [cost, Nat.mul_zero, Nat.zero_add]; exact Nat.le_refl _, hs⟩
  | step gate rest ih =>
    obtain ⟨next, hlen, hold, hnew⟩ := gate.extend_span hs
    have henv : ∀ i, Span next (push (gate.eval env) env i).mixed := by
      intro i
      change Option (Register _) at i
      cases i with
      | none => exact hnew
      | some j => exact hold j
    obtain ⟨t, ht, hout⟩ := ih _ next henv
    refine ⟨t, ?_, hout⟩
    exact Nat.le_trans ht (calc
      2 * rest.cost + next.length
          ≤ 2 * rest.cost + (2 * gate.cost + s.length) := Nat.add_le_add_left hlen _
      _ = (2 * rest.cost + 2 * gate.cost) + s.length := (Nat.add_assoc ..).symm
      _ = (2 * gate.cost + 2 * rest.cost) + s.length :=
        congrArg (· + s.length) (Nat.add_comm _ _)
      _ = 2 * (gate.cost + rest.cost) + s.length :=
        congrArg (· + s.length) (Nat.mul_add ..).symm)

def empty (i : Register 0) : Jet F X Y := Empty.elim i

/-- A single list of at most twice the multiplication count spans the mixed
coefficients of every final register, including any chosen output registers. -/
theorem bilinearization (program : Program F X Y 0 m) :
    ∃ t : List (Factor F X Y), t.length ≤ 2 * program.cost ∧
      ∀ i, Span t (program.eval empty i).mixed := by
  obtain ⟨t, ht, hall⟩ := program.span_from empty [] (fun i => Empty.elim i)
  exact ⟨t, ht, hall⟩

end Program

end Bilinearization

#print axioms Bilinearization.Jet.mul_mixed_mem
#print axioms Bilinearization.Program.bilinearization
