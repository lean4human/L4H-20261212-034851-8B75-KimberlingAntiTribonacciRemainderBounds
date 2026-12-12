import Mathlib

def wishpool_target_prop : Prop :=
  ∀ A B C D : ℕ → ℕ,
    (∀ n : ℕ, 0 < n →
      let used : Set ℕ :=
        {x | ∃ i : ℕ, 0 < i ∧ i < n ∧ (x = A i ∨ x = B i ∨ x = C i ∨ x = D i)}
      IsLeast {x : ℕ | 0 < x ∧ x ∉ used} (A n) ∧
        IsLeast {x : ℕ | 0 < x ∧ x ∉ used ∧ x ≠ A n} (B n) ∧
        IsLeast {x : ℕ | 0 < x ∧ x ∉ used ∧ x ≠ A n ∧ x ≠ B n} (C n) ∧
        D n = A n + B n + C n) →
    ∀ n : ℕ, 0 < n →
      let index : ℤ := (n : ℤ)
      let remainderA : ℤ := 10 * index - 6 - 3 * (A n : ℤ)
      let remainderB : ℤ := 10 * index - 2 - 3 * (B n : ℤ)
      let remainderC : ℤ := 10 * index + 1 - 3 * (C n : ℤ)
      let remainderD : ℤ := 10 * index - 3 - (D n : ℤ)
      (0 ≤ remainderA ∧ remainderA ≤ 2) ∧
        (0 ≤ remainderB ∧ remainderB ≤ 3) ∧
        (0 ≤ remainderC ∧ remainderC ≤ 3) ∧
        (0 ≤ remainderD ∧ remainderD ≤ 2)
