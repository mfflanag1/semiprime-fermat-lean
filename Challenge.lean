module

public import Mathlib

open scoped Classical

/-- For any integer base from 2 to X, count each positive semiprime at most X
that passes the Fermat congruence once. The two primes may coincide. -/
public theorem semiprime_fermat_uniform {B X : ℕ} (hB : 2 ≤ B) (hX : 4 ≤ X) (hBX : B ≤ X) :
    (((Finset.Icc 1 X).filter fun n =>
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) ∧ B ^ (n - 1) ≡ 1 [MOD n]).card : ℝ) ≤
      10 * ((X : ℝ) ^ (3 / 4 : ℝ) * (1 + (Real.log X) ^ 2)) := by
  sorry
