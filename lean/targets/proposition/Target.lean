import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (targets : Finset (Fin n → Bool)) (β : ℝ)
      (α : (Fin n → Bool) → ℂ),
    let distance := fun (t l : Fin n → Bool) =>
      (Finset.univ.filter (fun i : Fin n => t i ≠ l i)).card
    2 < targets.card →
      targets.card < 2 ^ n →
      Real.cos β ≠ 0 →
      (∀ t ∈ targets, α t ≠ 0) →
      targets.sum (fun t => ‖α t‖ ^ 2) = 1 →
      (∀ l : Fin n → Bool,
        Real.cos β ^ n *
          ‖targets.sum (fun t =>
            (-Complex.I * Complex.ofReal (Real.tan β)) ^ distance t l * α t)‖ =
          (Real.sqrt ((2 : ℝ) ^ n))⁻¹) →
      ∃ k : ℤ,
        let angle := β - 2 * Real.pi * (k : ℝ)
        angle = Real.pi / 4 ∨
          angle = 3 * Real.pi / 4 ∨
          angle = 5 * Real.pi / 4 ∨
          angle = 7 * Real.pi / 4
