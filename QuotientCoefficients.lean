module
public import Bilinearization

/-! # Quotient gates at regular points

The mixed coefficient of a quotient requires at most two new outer
products. A scalar denominator requires none.
-/

@[expose] public section

namespace Bilinearization.Jet
open Lean.Grind

variable {F X Y : Type} [Field F]

/-- Solve the coefficient equations for `denominator * quotient = numerator`
at a point where the denominator has a nonzero constant coefficient. -/
def div (numerator denominator : Jet F X Y) : Jet F X Y :=
  let inverse := denominator.constant⁻¹
  let constant := inverse * numerator.constant
  let xCoeff := fun x => inverse * (numerator.xCoeff x - constant * denominator.xCoeff x)
  let yCoeff := fun y => inverse * (numerator.yCoeff y - constant * denominator.yCoeff y)
  ⟨constant, xCoeff, yCoeff, fun x y =>
    inverse * (((numerator.mixed x y - xCoeff x * denominator.yCoeff y) -
      denominator.xCoeff x * yCoeff y) - constant * denominator.mixed x y)⟩

theorem div_mixed_mem {s : List (Factor F X Y)} {a b : Jet F X Y}
    (ha : Span s a.mixed) (hb : Span s b.mixed) :
    Span ((b.xCoeff, (a.div b).yCoeff) :: ((a.div b).xCoeff, b.yCoeff) :: s)
      (a.div b).mixed := by
  have extend : ∀ {p}, p ∈ s →
      p ∈ (b.xCoeff, (a.div b).yCoeff) :: ((a.div b).xCoeff, b.yCoeff) :: s :=
    fun hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)
  exact .scale b.constant⁻¹ (.sub (.sub (.sub (ha.mono extend)
    (.outer (List.mem_cons_of_mem _ List.mem_cons_self))) (.outer List.mem_cons_self))
    (.scale (a.div b).constant (hb.mono extend)))

theorem scalar_div_mixed_mem {s : List (Factor F X Y)} {a : Jet F X Y} (c : F)
    (ha : Span s a.mixed) :
    Span s (a.div (scalar c)).mixed := by
  have h : (a.div (scalar c)).mixed = fun x y => c⁻¹ * a.mixed x y := by
    funext x y
    change c⁻¹ * (((a.mixed x y - _ * 0) - 0 * _) - _ * 0) = _
    rw [Semiring.mul_zero, Semiring.zero_mul, Semiring.mul_zero]
    simp only [AddCommGroup.sub_eq_add_neg, AddCommGroup.neg_zero, AddCommMonoid.add_zero]
  rw [h]
  exact .scale _ ha

theorem mul_div (a b : Jet F X Y) (hb : b.constant ≠ 0) :
    b.mul (a.div b) = a := by
  have hinv := Field.mul_inv_cancel hb
  cases a with
  | mk a00 a10 a01 a11 =>
    change Jet.mk _ _ _ _ = Jet.mk a00 a10 a01 a11
    congr 1
    · change b.constant * (b.constant⁻¹ * a00) = a00
      rw [← Semiring.mul_assoc, hinv, Semiring.one_mul]
    · funext x
      change b.constant * (b.constant⁻¹ * (a10 x - (b.constant⁻¹ * a00) * b.xCoeff x)) +
        (b.constant⁻¹ * a00) * b.xCoeff x = a10 x
      rw [← Semiring.mul_assoc b.constant, hinv, Semiring.one_mul]
      simp only [AddCommGroup.sub_add_cancel]
    · funext y
      change b.constant * (b.constant⁻¹ * (a01 y - (b.constant⁻¹ * a00) * b.yCoeff y)) +
        (b.constant⁻¹ * a00) * b.yCoeff y = a01 y
      rw [← Semiring.mul_assoc b.constant, hinv, Semiring.one_mul]
      simp only [AddCommGroup.sub_add_cancel]
    · funext x y
      let q := (Jet.mk a00 a10 a01 a11 : Jet F X Y).div b
      change ((b.constant * (b.constant⁻¹ * (((a11 x y - q.xCoeff x * b.yCoeff y) -
        b.xCoeff x * q.yCoeff y) - q.constant * b.mixed x y)) +
        q.constant * b.mixed x y) + b.xCoeff x * q.yCoeff y) + q.xCoeff x * b.yCoeff y =
        a11 x y
      rw [← Semiring.mul_assoc b.constant, hinv, Semiring.one_mul]
      simp only [AddCommGroup.sub_add_cancel]

/-- An arithmetic step whose operands already occur in the trace.
The index records whether a general multiplication or division was used. -/
inductive Step (env : List (Jet F X Y)) : Nat → Jet F X Y → Prop where
  | input {a} : a.mixed = (fun _ _ => 0) → Step env 0 a
  | add {a b} : a ∈ env → b ∈ env → Step env 0 (a.add b)
  | sub {a b} : a ∈ env → b ∈ env → Step env 0 (a.sub b)
  | scale {a} (c : F) : a ∈ env → Step env 0 (a.scale c)
  | mul {a b} : a ∈ env → b ∈ env → Step env 1 (a.mul b)
  | div {a b} : a ∈ env → b ∈ env → b.constant ≠ 0 → Step env 1 (a.div b)
  | divScalar {a} (c : F) : a ∈ env → c ≠ 0 → Step env 0 (a.div (scalar c))

theorem Step.extend {env : List (Jet F X Y)} {q : Nat} {a : Jet F X Y}
    (step : Step env q a) {s : List (Factor F X Y)}
    (hs : ∀ b ∈ env, Span s b.mixed) :
    ∃ t : List (Factor F X Y), t.length ≤ s.length + 2 * q ∧
      (∀ b ∈ env, Span t b.mixed) ∧ Span t a.mixed := by
  cases step with
  | input h =>
    exact ⟨s, Nat.le_refl _, hs, h.symm ▸ Span.zero⟩
  | add ha hb => exact ⟨s, Nat.le_refl _, hs, .add (hs _ ha) (hs _ hb)⟩
  | sub ha hb => exact ⟨s, Nat.le_refl _, hs, .sub (hs _ ha) (hs _ hb)⟩
  | scale c ha => exact ⟨s, Nat.le_refl _, hs, .scale c (hs _ ha)⟩
  | @mul a b ha hb =>
    exact ⟨(a.xCoeff, b.yCoeff) :: (b.xCoeff, a.yCoeff) :: s, Nat.le_refl _,
      fun _ hk => (hs _ hk).mono (fun hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
      mul_mixed_mem (hs _ ha) (hs _ hb)⟩
  | @div a b ha hb _ =>
    exact ⟨(b.xCoeff, (a.div b).yCoeff) :: ((a.div b).xCoeff, b.yCoeff) :: s, Nat.le_refl _,
      fun _ hk => (hs _ hk).mono (fun hp => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)),
      div_mixed_mem (hs _ ha) (hs _ hb)⟩
  | divScalar c ha _ => exact ⟨s, Nat.le_refl _, hs, scalar_div_mixed_mem c (hs _ ha)⟩

/-- A trace from the empty environment, with the cumulative nonlinear cost.
A quotient step can only be added when the denominator is regular. -/
inductive RegularTrace : Nat → List (Jet F X Y) → Prop where
  | empty : RegularTrace 0 []
  | append {n q env a} : RegularTrace n env → Step env q a → RegularTrace (n + q) (a :: env)

theorem RegularTrace.bilinearization {q : Nat} {env : List (Jet F X Y)}
    (trace : RegularTrace q env) :
    ∃ s : List (Factor F X Y), s.length ≤ 2 * q ∧ ∀ a ∈ env, Span s a.mixed := by
  induction trace with
  | empty => exact ⟨[], Nat.le_refl _, fun _ h => False.elim (List.not_mem_nil h)⟩
  | append _ step ih =>
    obtain ⟨s, hslen, hs⟩ := ih
    obtain ⟨t, htlen, ht, ha⟩ := step.extend hs
    refine ⟨t, ?_, ?_⟩
    · exact Nat.le_trans htlen (Nat.mul_add .. ▸ Nat.add_le_add_right hslen _)
    · intro b hb
      cases List.mem_cons.mp hb with
      | inl h => exact h.symm ▸ ha
      | inr h => exact ht b h

end Bilinearization.Jet

#print axioms Bilinearization.Jet.div_mixed_mem
#print axioms Bilinearization.Jet.scalar_div_mixed_mem
#print axioms Bilinearization.Jet.mul_div

#print axioms Bilinearization.Jet.RegularTrace.bilinearization
