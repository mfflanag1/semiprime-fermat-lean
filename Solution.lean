module

public import Mathlib

/-!
Proof adapted from Maxwell Flanagan's semiprime-fermat project at
https://github.com/mfflanag1/bitsandpieces/tree/661e2e8d7907523e34cc82d6293f2f97163f1ffd/semiprime-fermat/lean
The five proof files up to the uniform estimate are combined here.
The final congruence conversion adapts the membership proof in Audit.lean.
-/

section
/-! # Counting semiprime Fermat pseudoprimes by the common divisor of the prime predecessors

We group the two prime divisors in the *same* factor set at each small gcd.
At a large gcd the map (g,u,v) ↦ (gu+1)(gv+1) gives a cover. -/

open Finset
namespace SemiprimeFermat

/-- Semiprime Fermat pseudoprimes up to X, including prime squares. -/
noncomputable def exceptional (B X : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n =>
    n.FermatPsp B ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p*q

private theorem common_divisor {p q B : ℕ} (hp : p.Prime) (hq : q.Prime) (hB : 2 ≤ B)
    (hpass : (p*q).FermatPsp B) : p ∣ B ^ (p-1).gcd (q-1) - 1 := by
  have hcop := Nat.coprime_of_fermatPsp hpass (by omega)
  have hflt := Nat.ModEq.pow_card_sub_one_eq_one hp
    (hcop.coprime_dvd_left (dvd_mul_right p q)).symm
  have h₁ : p ∣ B^(p-1)-1 :=
    (Nat.probablePrime_iff_modEq _ (by omega)).2 hflt
  have h₂ : p ∣ B^(p*q-1)-1 := dvd_trans (dvd_mul_right p q) hpass.1
  have hp1 := hp.one_le
  have hq1 := hq.one_le
  have he : p*q-1 = (q-1)+q*(p-1) := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    simp [Nat.succ_mul, Nat.mul_succ, Nat.mul_comm]; omega
  have h := Nat.dvd_gcd h₁ h₂
  rw [Nat.pow_sub_one_gcd_pow_sub_one, he, Nat.gcd_add_mul_right_right] at h
  exact h

private theorem factor_count {B g : ℕ} (hB : 2 ≤ B) (hg : 0 < g) :
    (B^g-1).primeFactors.card ≤ g * Nat.clog 2 B := by
  let n := B^g-1
  have hn : 0 < n := by
    dsimp [n]
    have := Nat.one_lt_pow (Nat.ne_of_gt hg) (by omega : B > 1)
    omega
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p := by
      exact Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ B^g := Nat.sub_le _ _
    _ ≤ (2 ^ Nat.clog 2 B)^g := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) B) _
    _ = 2 ^ (g * Nat.clog 2 B) := by rw [← pow_mul, Nat.mul_comm]

private def smallProducts (B g : ℕ) : Finset ℕ :=
  ((B^g-1).primeFactors.powersetCard 2).image fun s => ∏ p ∈ s, p

private def largeProducts (X g : ℕ) : Finset ℕ :=
  (Icc 1 X).biUnion fun u => (Icc 1 (X/(g^2*u))).image fun v => (g*u+1)*(g*v+1)

private def squares (X : ℕ) : Finset ℕ :=
  (Icc 1 (Nat.sqrt X)).image fun p => p*p

private theorem small_card {B g : ℕ} (hB : 2 ≤ B) (hg : 0 < g) :
    (smallProducts B g).card ≤ (g * Nat.clog 2 B).choose 2 := by
  apply Finset.card_image_le.trans
  rw [Finset.card_powersetCard]
  exact Nat.choose_le_choose 2 (factor_count hB hg)

private theorem large_card (X g : ℕ) :
    (largeProducts X g).card ≤ ∑ u ∈ Icc 1 X, X/(g^2*u) := by
  apply Finset.card_biUnion_le.trans
  apply Finset.sum_le_sum
  intro u hu
  apply Finset.card_image_le.trans
  simp


private theorem exceptional_subset (B X G : ℕ) (hB : 2 ≤ B) :
    exceptional B X ⊆ squares X ∪
      ((Icc 1 G).biUnion (smallProducts B) ∪ (Ioc G X).biUnion (largeProducts X)) := by
  classical
  intro n hn
  obtain ⟨hX, hpass, p, q, hp, hq, rfl⟩ := Finset.mem_filter.mp hn
  have hpX := (Finset.mem_Icc.mp hX).2
  have hpq : p ≤ p*q := Nat.le_mul_of_pos_right p hq.pos
  by_cases heq : p = q
  · subst q
    apply Finset.mem_union_left
    exact Finset.mem_image.mpr ⟨p, Finset.mem_Icc.mpr ⟨hp.pos, Nat.le_sqrt.mpr hpX⟩, rfl⟩
  apply Finset.mem_union_right
  let g := (p-1).gcd (q-1)
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  by_cases hc : g ≤ G
  · apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨g, Finset.mem_Icc.mpr ⟨hg, hc⟩, ?_⟩
    have hm : B^g-1 ≠ 0 := by
      have h := Nat.one_lt_pow (Nat.ne_of_gt hg) (by omega : 1 < B)
      omega
    have hp' : p ∈ (B^g-1).primeFactors := Nat.mem_primeFactors.mpr
      ⟨hp, common_divisor hp hq hB hpass, hm⟩
    have hq' : q ∈ (B^g-1).primeFactors := by
      apply Nat.mem_primeFactors.mpr
      refine ⟨hq, ?_, hm⟩
      simpa [g, Nat.gcd_comm] using common_divisor hq hp hB (mul_comm p q ▸ hpass)
    apply Finset.mem_image.mpr
    refine ⟨{p,q}, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hp'
      · exact hq'
    · simp [heq]
    · simp [heq]
  · obtain ⟨u, hu⟩ : g ∣ p-1 := Nat.gcd_dvd_left _ _
    obtain ⟨v, hv⟩ : g ∣ q-1 := Nat.gcd_dvd_right _ _
    have hp' : g*u+1 = p := by omega
    have hq' : g*v+1 = q := by omega
    have hu' : 0 < u := by
      by_contra! h
      have hzero : u = 0 := by omega
      rw [hzero, Nat.mul_zero] at hp'
      omega
    have hv' : 0 < v := by
      by_contra! h
      have hzero : v = 0 := by omega
      rw [hzero, Nat.mul_zero] at hq'
      omega
    have hgX : g ≤ X := by have := Nat.le_mul_of_pos_right g hu'; omega
    have huX : u ≤ X := by have := Nat.le_mul_of_pos_left u hg; omega
    have hvX : v ≤ X/(g^2*u) := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      calc
        v * (g^2*u) = (g*u)*(g*v) := by ring
        _ ≤ p*q := Nat.mul_le_mul (by omega) (by omega)
        _ ≤ _ := hpX
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨g, Finset.mem_Ioc.mpr ⟨by omega, hgX⟩,
      Finset.mem_biUnion.mpr ⟨u, Finset.mem_Icc.mpr ⟨hu', huX⟩,
      Finset.mem_image.mpr ⟨v, Finset.mem_Icc.mpr ⟨hv', hvX⟩, by rw [hp', hq']⟩⟩⟩

/-- Integer count preceding the harmonic tail estimate. -/
theorem exceptional_card_le_grid (X B G : ℕ) (hB : 2 ≤ B) :
    (exceptional B X).card ≤ Nat.sqrt X + (∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2) +
      ∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, X/(g^2*u) := by
  have hs : (squares X).card ≤ Nat.sqrt X := by
    exact Finset.card_image_le.trans (by simp)
  have hlo : ((Icc 1 G).biUnion (smallProducts B)).card ≤
      ∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g hg => small_card hB (mem_Icc.mp hg).1))
  have hhi : ((Ioc G X).biUnion (largeProducts X)).card ≤
      ∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, X/(g^2*u) :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun g _ => large_card X g))
  have h := Finset.card_le_card (exceptional_subset B X G hB)
  have h₁ := @Finset.card_union_le ℕ _ (squares X)
    ((Icc 1 G).biUnion (smallProducts B) ∪ (Ioc G X).biUnion (largeProducts X))
  have h₂ := @Finset.card_union_le ℕ _ ((Icc 1 G).biUnion (smallProducts B))
    ((Ioc G X).biUnion (largeProducts X))
  omega

end SemiprimeFermat
end

section
open Finset

namespace SemiprimeFermat

/-- The large-gcd lattice count, including both orientations and omitting primality. -/
theorem large_grid_bound (X G : ℕ) (hG : 1 ≤ G) (hGX : G ≤ X) :
    (∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, (↑(X / (g ^ 2 * u)) : ℝ)) ≤
      (X : ℝ) * (1 + Real.log X) / G := by
  have hsum : (∑ u ∈ Icc 1 X, (u : ℝ)⁻¹) ≤ 1 + Real.log X := by
    simpa [harmonic_eq_sum_Icc, Rat.cast_sum] using harmonic_le_one_add_log X
  have htail : (∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹) ≤ (G : ℝ)⁻¹ := by
    exact (sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega) hGX).trans
      (sub_le_self _ (by positivity))
  have hfac : 0 ≤ (X : ℝ) * (1 + Real.log X) := by
    have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hG.trans hGX
    positivity [Real.log_nonneg hx]
  calc
    _ ≤ ∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹ * ((X : ℝ) * (1 + Real.log X)) := by
      apply sum_le_sum
      intro g _
      calc
        _ ≤ ∑ u ∈ Icc 1 X, (((g : ℝ) ^ 2)⁻¹ * X) * (u : ℝ)⁻¹ := by
          apply sum_le_sum
          intro u _
          calc
            _ ≤ (X : ℝ) / (↑(g ^ 2 * u) : ℝ) := Nat.cast_div_le
            _ = _ := by push_cast; rw [div_eq_mul_inv, mul_inv_rev]; ring
        _ = (((g : ℝ) ^ 2)⁻¹ * X) * ∑ u ∈ Icc 1 X, (u : ℝ)⁻¹ := by rw [mul_sum]
        _ ≤ (((g : ℝ) ^ 2)⁻¹ * X) * (1 + Real.log X) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = _ := mul_assoc _ _ _
    _ = (∑ g ∈ Ioc G X, ((g : ℝ) ^ 2)⁻¹) * ((X : ℝ) * (1 + Real.log X)) := by
      rw [sum_mul]
    _ ≤ (G : ℝ)⁻¹ * ((X : ℝ) * (1 + Real.log X)) := mul_le_mul_of_nonneg_right htail hfac
    _ = _ := by rw [div_eq_mul_inv, mul_comm]

/-- For a cut above the search limit the outer interval is empty. -/
theorem large_grid_bound_all (X G : ℕ) (hG : 1 ≤ G) :
    (∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, (↑(X / (g ^ 2 * u)) : ℝ)) ≤
      (X : ℝ) * (1 + Real.log X) / G := by
  by_cases hGX : G ≤ X
  · exact large_grid_bound X G hG hGX
  · rw [Finset.Ioc_eq_empty_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hGX)), Finset.sum_empty]
    rcases X with _ | x
    · simp
    · have hx : 1 ≤ (↑(x + 1) : ℝ) := by exact_mod_cast Nat.succ_pos x
      positivity [Real.log_nonneg hx]

end SemiprimeFermat
end

section
/-! # A uniform finite upper bound for semiprime Fermat pseudoprimes -/

open Finset
namespace SemiprimeFermat

/-- The square term counts possible prime squares. For each small common divisor
the binomial counts unordered distinct prime divisors of a single integer.
The final term covers all larger common divisors. -/
theorem exceptional_card_le (X B G : ℕ) (hB : 2 ≤ B) (hG : 0 < G) :
    ((exceptional B X).card : ℝ) ≤ (Nat.sqrt X : ℝ) +
      ((∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2 : ℕ) : ℝ) +
      (X : ℝ) * (1 + Real.log X) / G := by
  have h := exceptional_card_le_grid X B G hB
  have hcast : ((exceptional B X).card : ℝ) ≤ (Nat.sqrt X : ℝ) +
      ((∑ g ∈ Icc 1 G, (g * Nat.clog 2 B).choose 2 : ℕ) : ℝ) +
      ∑ g ∈ Ioc G X, ∑ u ∈ Icc 1 X, (↑(X / (g^2*u)) : ℝ) := by
    exact_mod_cast h
  exact hcast.trans (add_le_add_right (large_grid_bound_all X G hG) _)

end SemiprimeFermat
end

section
namespace SemiprimeFermat

open Finset

private theorem small_gcd_sum_le (G L : ℕ) :
    (∑ g ∈ Icc 1 G, (g * L).choose 2) ≤ G ^ 3 * L ^ 2 := by
  calc
    _ ≤ ∑ _g ∈ Icc 1 G, (G * L) ^ 2 := by
      apply sum_le_sum
      intro g hg
      exact (Nat.choose_le_pow _ _).trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (mem_Icc.mp hg).2) _)
    _ = _ := by simp [mul_pow]; ring

/-- Optimize the finite common-gcd estimate at the integral part of the fourth root. -/
theorem optimize_gcd_cut {E : ℝ} {X L : ℕ} (hX : 4 ≤ X)
    (finite_bound : ∀ G : ℕ, 0 < G → G ≤ X →
      E ≤ (Nat.sqrt X : ℝ) + ((∑ g ∈ Icc 1 G, (g * L).choose 2 : ℕ) : ℝ) +
        (X : ℝ) * (1 + Real.log X) / G) :
    E ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (3 + (L : ℝ)^2 + 2 * Real.log X) := by
  let t := (X : ℝ) ^ (1 / 4 : ℝ)
  let G := ⌊t⌋₊
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have ht : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have ht0 : 0 ≤ t := by linarith
  have ht4 : t ^ 4 = X := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ht3 : t ^ 3 = (X : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [t]
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hg : 0 < G := Nat.floor_pos.mpr ht
  have hg_le : (G : ℝ) ≤ t := Nat.floor_le ht0
  have hg_one : (1 : ℝ) ≤ G := by exact_mod_cast hg
  have h2g : t ≤ 2 * (G : ℝ) := by linarith [Nat.lt_floor_add_one t]
  have ht2 : 1 ≤ t ^ 2 := one_le_pow₀ ht
  have ht3ge : 1 ≤ t ^ 3 := one_le_pow₀ ht
  have htx : t ≤ X := by nlinarith [mul_le_mul_of_nonneg_left ht3ge ht0]
  have hgX : G ≤ X := by exact_mod_cast hg_le.trans htx
  have hsqr : (Nat.sqrt X : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast Nat.sqrt_le' X
  have hsqrt_le : (Nat.sqrt X : ℝ) ≤ t ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hsqr, ht4]
  have hsqrt3 : (Nat.sqrt X : ℝ) ≤ t ^ 3 :=
    hsqrt_le.trans (by nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg t)])
  have hsum : ((∑ g ∈ Icc 1 G, (g * L).choose 2 : ℕ) : ℝ) ≤ t ^ 3 * (L : ℝ) ^ 2 := by
    have hc : ((∑ g ∈ Icc 1 G, (g * L).choose 2 : ℕ) : ℝ) ≤ (G : ℝ)^3 * (L : ℝ)^2 := by
      exact_mod_cast small_gcd_sum_le G L
    exact hc.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hg_le _) (by positivity))
  have hlog := Real.log_nonneg hx
  have hterm : (X : ℝ) * (1 + Real.log X) / G ≤ 2 * t ^ 3 * (1 + Real.log X) := by
    apply (div_le_iff₀ (by positivity : 0 < (G : ℝ))).mpr
    calc
      _ = t ^ 3 * (1 + Real.log X) * t := by rw [← ht4]; ring
      _ ≤ t ^ 3 * (1 + Real.log X) * (2 * G) := by gcongr
      _ = _ := by ring
  rw [← ht3]
  linarith only [finite_bound G hg hgX, hsum, hsqrt3, hterm]

/-- A single absolute constant works for all bases between 2 and the counting limit. -/
theorem optimize_uniform_log {X B : ℕ} (hX : 4 ≤ X) (hB : 2 ≤ B) (hBX : B ≤ X) :
    3 + (Nat.clog 2 B : ℝ)^2 + 2 * Real.log X ≤ 10 * (1 + (Real.log X)^2) := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have hbpos : (0 : ℝ) < B := by linarith
  have hbx : (B : ℝ) ≤ X := by exact_mod_cast hBX
  have hlog := Real.log_nonneg hx
  have hlog2 : 1/2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb2 : 0 ≤ Real.logb 2 B := Real.logb_nonneg (by norm_num) hb
  have hceil := Nat.ceil_lt_add_one hb2
  have hclogEq : ⌈Real.logb 2 B⌉₊ = Nat.clog 2 B := by
    simpa only [Nat.cast_ofNat] using Real.natCeil_logb_natCast 2 B
  rw [hclogEq] at hceil
  have hquot : Real.logb 2 B ≤ 2 * Real.log X := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [Real.log_le_log hbpos hbx, mul_nonneg hlog (le_of_lt hlog2 |> sub_nonneg.mpr)]
  have hclog : (Nat.clog 2 B : ℝ) ≤ 1 + 2 * Real.log X := by linarith
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (Nat.clog 2 B) : (0:ℝ) ≤ _) hclog 2
  nlinarith [sq_nonneg (Real.log X - 1)]

end SemiprimeFermat
end

section
/-! # A uniform three-quarter exponent for semiprime Fermat pseudoprimes

The counting function includes prime squares. The quantitative theorems have
explicit constants and start at X = 4. -/

open Filter Asymptotics
namespace SemiprimeFermat

/-- Finite estimate at the optimized cutoff, retaining the dependence on the base. -/
theorem exceptional_card_fixed {B X : ℕ} (hB : 2 ≤ B) (hX : 4 ≤ X) :
    ((exceptional B X).card : ℝ) ≤
      (X : ℝ) ^ (3 / 4 : ℝ) * (3 + (Nat.clog 2 B : ℝ)^2 + 2 * Real.log X) :=
  optimize_gcd_cut hX (fun G hG _ => exceptional_card_le X B G hB hG)

/-- Uniform in the integer base from 2 through X, with absolute constant 10. -/
theorem exceptional_card_uniform {B X : ℕ} (hB : 2 ≤ B) (hX : 4 ≤ X) (hBX : B ≤ X) :
    ((exceptional B X).card : ℝ) ≤
      10 * ((X : ℝ) ^ (3 / 4 : ℝ) * (1 + (Real.log X)^2)) := by
  apply (exceptional_card_fixed hB hX).trans
  calc
    _ ≤ (X : ℝ) ^ (3 / 4 : ℝ) * (10 * (1 + (Real.log X)^2)) :=
      mul_le_mul_of_nonneg_left (optimize_uniform_log hX hB hBX) (by positivity)
    _ = _ := by ring

end SemiprimeFermat
end

open scoped Classical

/-- For any integer base from 2 to X, count each positive semiprime at most X
that passes the Fermat congruence once. The two primes may coincide. -/
public theorem semiprime_fermat_uniform {B X : ℕ} (hB : 2 ≤ B) (hX : 4 ≤ X) (hBX : B ≤ X) :
    (((Finset.Icc 1 X).filter fun n =>
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) ∧ B ^ (n - 1) ≡ 1 [MOD n]).card : ℝ) ≤
      10 * ((X : ℝ) ^ (3 / 4 : ℝ) * (1 + (Real.log X) ^ 2)) := by
  have equal : ((Finset.Icc 1 X).filter fun n =>
      (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n = p * q) ∧ B ^ (n - 1) ≡ 1 [MOD n]) =
      SemiprimeFermat.exceptional B X := by
    ext n
    simp only [SemiprimeFermat.exceptional, Finset.mem_filter]
    constructor
    · rintro ⟨hr, ⟨p, q, hp, hq, rfl⟩, hmod⟩
      have hp2 := hp.two_le
      have hq2 := hq.two_le
      have h1 : 1 < p * q := by nlinarith
      exact ⟨hr, ⟨(Nat.probablePrime_iff_modEq _ (by omega)).2 hmod,
        Nat.not_prime_mul (by omega) (by omega), h1⟩, p, q, hp, hq, rfl⟩
    · rintro ⟨hr, hpsp, hpq⟩
      exact ⟨hr, hpq, (Nat.probablePrime_iff_modEq n (by omega)).1 hpsp.1⟩
  rw [equal]
  exact SemiprimeFermat.exceptional_card_uniform hB hX hBX

#print axioms semiprime_fermat_uniform
