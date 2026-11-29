import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Fermat

/-! Exact successor closures for the small dyadic exponents. -/
namespace FiveClosure
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one two_mul_le)

theorem value_balance {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 5) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2) ∧ 3 ∉ P ∧
      (2 ^ padicValNat 2 n + 1) * (1 + 3^5) * ∏ p ∈ P, (p+1) =
        2^(padicValNat 2 n+1)*3^5*∏ p ∈ P, p := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  exact ⟨_, hP, (fun h3 => (Finset.mem_filter.mp h3).2 (Finset.mem_singleton_self 3)), E⟩

theorem closed_kill {m : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p)
    (L : Finset ℕ) (k : ℕ) (hL : ∀ p ∈ L, Nat.Prime p)
    (closed : (2^m+1)*(1+3^5)*∏ p ∈ L, (p+1) ∣ (6*∏ p ∈ L, p)^k)
    (bad : ∀ T ∈ L.powerset,
      (2^m+1)*(1+3^5)*∏ p ∈ T, (p+1) ≠ 2^(m+1)*3^5*∏ p ∈ T, p) : False := by
  classical
  apply bad P _ E
  apply Finset.mem_powerset.mpr
  by_contra! h
  obtain ⟨v,hv,hvL⟩ := Finset.not_subset.mp h
  have nonempty : (P \ L).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hv,hvL⟩⟩
  let q := (P \ L).max' nonempty
  have hq := Finset.mem_sdiff.mp (Finset.max'_mem (P \ L) nonempty)
  have hpq := (hP q hq.1).1
  have hn2 := (hP q hq.1).2
  have hn3 : q ≠ 3 := fun h => h3 (h ▸ hq.1)
  have outside : ¬ q ∣ (2^m+1)*(1+3^5)*∏ p ∈ L, (p+1) := by
    intro hd
    have hprod := hpq.dvd_of_dvd_pow (hd.trans closed)
    rcases hpq.dvd_mul.mp hprod with hs | hs
    · have h23 : q ∣ 2*3 := hs
      rcases hpq.dvd_mul.mp h23 with h2 | h3'
      · exact hn2 ((Nat.prime_dvd_prime_iff_eq hpq Nat.prime_two).mp h2)
      · exact hn3 ((Nat.prime_dvd_prime_iff_eq hpq Nat.prime_three).mp h3')
    · obtain ⟨p,hp,hqp⟩ := (hpq.prime.dvd_finsetProd_iff _).mp hs
      have eq : q = p := (Nat.prime_dvd_prime_iff_eq hpq (hL p hp)).mp hqp
      have mem : q ∈ L := eq ▸ hp
      exact hq.2 mem
  have qprod : q ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem _ hq.1
  have left := qprod.mul_left (2^(m+1)*3^5)
  rw [← E] at left
  rcases hpq.dvd_mul.mp left with seed | tail
  · exact outside (seed.mul_right _)
  · obtain ⟨p,hp,hqp⟩ := (hpq.prime.dvd_finsetProd_iff _).mp tail
    by_cases hpL : p ∈ L
    · exact outside ((hqp.trans (Finset.dvd_prod_of_mem (fun x : ℕ => x+1) hpL)).mul_left _)
    · have hle : p ≤ q := Finset.le_max' _ p (Finset.mem_sdiff.mpr ⟨hp,hpL⟩)
      have htw := two_mul_le hpq hn2 (hP p hp).1 (hP p hp).2 hqp
      have := hpq.two_le
      omega
end FiveClosure
