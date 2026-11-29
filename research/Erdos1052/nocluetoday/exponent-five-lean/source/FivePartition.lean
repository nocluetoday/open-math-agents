import FiveSmall

/-! Partition of the dyadic exponents using the merged Fermat factor sieve. -/
namespace FiveClosure

set_option maxHeartbeats 3500000 in
theorem partition {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3 : 3 ∉ P)
    (E : (2^m+1)*(1+3^5)*∏ p ∈ P, (p+1) = 2^(m+1)*3^5*∏ p ∈ P, p) :
    m%2 = 1 ∨ m%4 = 2 ∨ m%8 = 4 ∨ m%16 = 8 ∨ 512 ∣ m := by
  by_cases h1 : m%2 = 1
  · exact Or.inl h1
  apply Or.inr
  by_cases h2 : m%4 = 2
  · exact Or.inl h2
  apply Or.inr
  by_cases h3' : m%8 = 4
  · exact Or.inl h3'
  apply Or.inr
  by_cases h4 : m%16 = 8
  · exact Or.inl h4
  apply Or.inr
  have h16 : 16 ∣ m := by omega
  have w4 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 16 (by decide) (by decide) (by decide)
  have h32 : 32 ∣ m := by clear * - h16 w4; omega
  have w5 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 32 (by decide) (by decide) (by decide)
  have h64 : 64 ∣ m := by clear * - h32 w5; omega
  have w6 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 64 (by decide) (by decide) (by decide)
  have h128 : 128 ∣ m := by clear * - h64 w6; omega
  have w7 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 128 (by decide) (by decide) (by decide)
  have h256 : 256 ∣ m := by clear * - h128 w7; omega
  have w8 := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1.sieve_e5 hP h3 E 256 (by decide) (by decide) (by decide)
  have h512 : 512 ∣ m := by clear * - h256 w8; omega
  exact h512
#print axioms partition
end FiveClosure
